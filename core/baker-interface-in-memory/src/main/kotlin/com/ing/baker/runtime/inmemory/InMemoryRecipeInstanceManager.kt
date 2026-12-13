package com.ing.baker.runtime.inmemory

import com.ing.baker.runtime.catseffect.AsyncSupport
import com.ing.baker.runtime.model.BakerComponents
import com.ing.baker.runtime.model.RecipeInstanceManager
import com.ing.baker.runtime.model.RecipeInstanceStatus
import com.ing.baker.runtime.model.RecipeInstanceStatus.Active
import com.ing.baker.runtime.model.RecipeInstanceStatus.Deleted
import com.ing.baker.runtime.model.recipeinstance.RecipeInstance
import com.ing.baker.runtime.model.recipeinstance.RecipeInstanceState
import com.ing.baker.runtime.scaladsl.RecipeInstanceMetadata
import org.slf4j.LoggerFactory
import scala.Option
import scala.jdk.CollectionConverters.MapHasAsScala
import scala.jdk.javaapi.DurationConverters.toScala
import scala.runtime.BoxedUnit
import java.time.Duration
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.ScheduledExecutorService
import java.util.concurrent.TimeUnit
import scala.collection.immutable.Map as ScalaMap
import scala.collection.immutable.`Map$`.`MODULE$` as ScalaMapObject
import scala.collection.immutable.Set as ScalaSet

/**
 * Kotlin implementation of InMemoryRecipeInstanceManager.
 *
 * This class manages recipe instances in memory using a ConcurrentHashMap for thread-safe storage.
 * It periodically cleans up idle recipe instances based on the configured idle timeout.
 */
class InMemoryRecipeInstanceManager(
    retentionPeriodCheckInterval: Duration,
    private val idleTimeOut: Duration
) : RecipeInstanceManager<InMemoryEffect<*>>, AutoCloseable {

    private val logger = LoggerFactory.getLogger(javaClass.name)

    private val store = ConcurrentHashMap<String, RecipeInstanceStatus<InMemoryEffect<*>>>()
    private val scheduler: ScheduledExecutorService = Executors.newSingleThreadScheduledExecutor()

    init {
        // Start periodic cleanup task
        scheduler.scheduleAtFixedRate(
            {
                try {
                    @Suppress("UNCHECKED_CAST")
                    cleanupRecipeInstances(
                        toScala(idleTimeOut),
                        InMemoryEffects.asyncSupportAny() as AsyncSupport<InMemoryEffect<*>>
                    ).let { InMemoryEffects.runSync(it) }
                } catch (e: Exception) {
                    // Log error but don't stop the scheduler
                    // Errors are expected and handled silently to avoid stopping the cleanup task
                    logger.warn("Error during cleanup of idle recipe instances: $e")
                }
            },
            retentionPeriodCheckInterval.toMillis(),
            retentionPeriodCheckInterval.toMillis(),
            TimeUnit.MILLISECONDS
        )
    }

    @Suppress("UNCHECKED_CAST")
    override fun fetch(recipeInstanceId: String): InMemoryEffect<Option<RecipeInstanceStatus<InMemoryEffect<*>>>> =
        InMemoryEffects.delay {
            Option.apply(
                store.compute(recipeInstanceId) { _, status ->
                    when (status) {
                        is Active<*> -> {
                            Active(
                                status.recipeInstance() as RecipeInstance<InMemoryEffect<*>>,
                                System.currentTimeMillis()
                            )
                        }

                        else -> status
                    }
                }
            )
        } as InMemoryEffect<Option<RecipeInstanceStatus<InMemoryEffect<*>>>>

    override fun store(
        recipeInstance: RecipeInstance<InMemoryEffect<*>>,
        components: BakerComponents<InMemoryEffect<*>>
    ): InMemoryEffect<BoxedUnit> =
        InMemoryEffects.delay {
            val status = Active(
                recipeInstance,
                System.currentTimeMillis()
            ) as RecipeInstanceStatus<InMemoryEffect<*>>
            store[recipeInstance.recipeInstanceId()] = status
        }.map { BoxedUnit.UNIT }

    override fun idleStop(recipeInstanceId: String): InMemoryEffect<BoxedUnit> =
        InMemoryEffects.unit().map { BoxedUnit.UNIT }

    @Suppress("UNCHECKED_CAST")
    override fun getAllRecipeInstancesMetadata(): InMemoryEffect<ScalaSet<RecipeInstanceMetadata>> =
        InMemoryEffects.defer {
            // Deleted instances are kept in the index as tombstones but, like the actor based
            // runtimes, they are not part of the active index returned here.
            store.entries.filter { it.value is Active<*> }.map { (recipeInstanceId, status) ->
                when (status) {
                    is Active<*> -> {
                        val recipeInstance = status.recipeInstance() as RecipeInstance<InMemoryEffect<*>>
                        recipeInstance.state().get().map { currentState ->
                            RecipeInstanceMetadata(
                                (currentState as RecipeInstanceState<*>).recipe().recipeId(),
                                recipeInstanceId,
                                currentState.createdOn()
                            )
                        }
                    }

                    is Deleted<*> -> {
                        InMemoryEffects.pure(
                            RecipeInstanceMetadata(
                                status.recipeId(),
                                recipeInstanceId,
                                status.createdOn()
                            )
                        )
                    }
                }
            }.fold(InMemoryEffects.pure(emptyList<RecipeInstanceMetadata>())) { acc, io ->
                // Sequence all IO operations and convert to Set
                acc.flatMap { list ->
                    (io as InMemoryEffect<RecipeInstanceMetadata>).map { metadata: RecipeInstanceMetadata -> list + metadata }
                }
            }.map { list: List<RecipeInstanceMetadata> ->
                scala.collection.immutable.`Set$`.`MODULE$`.from(
                    scala.jdk.CollectionConverters.IterableHasAsScala(list).asScala()
                ) as ScalaSet<RecipeInstanceMetadata>
            }
        } as InMemoryEffect<ScalaSet<RecipeInstanceMetadata>>

    override fun fetchAll(): InMemoryEffect<ScalaMap<String, RecipeInstanceStatus<InMemoryEffect<*>>>> =
        InMemoryEffects.delay {
            ScalaMapObject.from(MapHasAsScala(store).asScala())
                    as ScalaMap<String, RecipeInstanceStatus<InMemoryEffect<*>>>
        }

    override fun touch(recipeInstanceId: String): InMemoryEffect<BoxedUnit> =
        fetch(recipeInstanceId).map { BoxedUnit.UNIT }

    override fun remove(recipeInstanceId: String): InMemoryEffect<BoxedUnit> =
        idleStop(recipeInstanceId).flatMap {
            InMemoryEffects.delay {
                store.remove(recipeInstanceId)
            }
        }.map { BoxedUnit.UNIT }

    override fun markDeleted(
        recipeInstanceId: String,
        recipeId: String,
        createdOn: Long,
        deletedOn: Long
    ): InMemoryEffect<BoxedUnit> =
        idleStop(recipeInstanceId).flatMap {
            InMemoryEffects.delay {
                val status = Deleted<InMemoryEffect<*>>(recipeId, createdOn, deletedOn) as RecipeInstanceStatus<InMemoryEffect<*>>
                store[recipeInstanceId] = status
            }
        }.map { BoxedUnit.UNIT }

    /**
     * Gracefully shutdown the cleanup scheduler.
     * Call this method when the instance manager is no longer needed to release resources.
     */
    override fun close() {
        scheduler.shutdown()
        try {
            if (!scheduler.awaitTermination(5, TimeUnit.SECONDS)) {
                scheduler.shutdownNow()
            }
        } catch (_: InterruptedException) {
            scheduler.shutdownNow()
        }
    }
}
