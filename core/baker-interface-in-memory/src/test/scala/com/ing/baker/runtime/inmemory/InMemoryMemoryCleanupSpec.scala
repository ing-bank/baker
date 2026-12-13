package com.ing.baker.runtime.inmemory

import com.ing.baker.compiler.RecipeCompiler
import com.ing.baker.recipe.TestRecipe
import com.ing.baker.recipe.TestRecipe.{InitialEvent, InteractionOneSuccessful, initialEvent, interactionOne}
import com.ing.baker.recipe.common.InteractionFailureStrategy
import com.ing.baker.recipe.scaladsl.Recipe
import com.ing.baker.runtime.catseffect.EffectSupport
import com.ing.baker.runtime.catseffect.EffectSupport.fromCompletableFuture
import com.ing.baker.runtime.common.BakerException.{NoSuchProcessException, ProcessDeletedException}
import com.ing.baker.runtime.model.{BakerConfig, BakerF, InteractionInstance}
import com.ing.baker.runtime.scaladsl.{EventInstance, RecipeInstanceState}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import org.scalatest.{Outcome, Retries, Tag}

import java.util.UUID
import java.util.concurrent.CompletableFuture
import scala.concurrent.duration._
import scala.jdk.DurationConverters._
import scala.reflect.ClassTag

object Retryable extends Tag("Retryable")

class InMemoryMemoryCleanupSpec extends AnyFlatSpec with Matchers with Retries {

  // Implicit ExecutionContext for Future operations
  implicit val executionContext: scala.concurrent.ExecutionContext = scala.concurrent.ExecutionContext.global

  // Implicit EffectSupport for Future
  implicit val effectSupportForFuture: EffectSupport[CompletableFuture] = fromCompletableFuture

  implicit val classTagFuture: ClassTag[CompletableFuture[Any]] = ClassTag(classOf[CompletableFuture[Any]])

  trait InteractionOne {
    def name: String = "InteractionOne"

    def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful]
  }

  private def assertThrowsCause[T <: Throwable](f: => Unit)(implicit manifest: scala.reflect.Manifest[T]): Unit = {
    try {
      f
      fail(s"Expected ${manifest.runtimeClass.getSimpleName} but no exception was thrown")
    } catch {
      case e: java.util.concurrent.CompletionException =>
        val cause = e.getCause
        if (!manifest.runtimeClass.isInstance(cause)) {
          fail(s"Expected ${manifest.runtimeClass.getSimpleName} but got ${cause.getClass.getSimpleName}: ${cause.getMessage}")
        }
      case e: Throwable =>
        if (!manifest.runtimeClass.isInstance(e)) {
          fail(s"Expected ${manifest.runtimeClass.getSimpleName} but got ${e.getClass.getSimpleName}: ${e.getMessage}")
        }
    }
  }

  override def withFixture(test: NoArgTest): Outcome = {
    if (isRetryable(test))
      withRetry {
        super.withFixture(test)
      }
    else
      super.withFixture(test)
  }

  private def buildBaker(config: BakerConfig, interactions: List[InteractionInstance[CompletableFuture]]): CompletableFuture[BakerF[CompletableFuture]] =
    InMemoryBaker.build(config, interactions).asInstanceOf[CompletableFuture[BakerF[CompletableFuture]]]

  behavior of "InMemoryRecipeInstanceManager"

  it should "find a process in the timeout" in {
    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
      .withIdleTimeout(100.milliseconds.toJava)
      .withAllowAddingRecipeWithoutRequiringInstances(true), List.empty)
      .join()

    val recipe = RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemory"))

    val recipeId: String = recipe.recipeId
    baker.addRecipe(recipe, validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.getRecipeInstanceState(recipeInstanceId).join()
  }

  it should "delete a process after the RetentionPeriod if RetentionPeriod is defined" in {
    val recipe = Recipe("tempRecipe1")
      .withInteractions(
        interactionOne
      )
      .withSensoryEvents(initialEvent)
      .withRetentionPeriod(100.milliseconds)

    class InteractionOneInterfaceImplementation extends InteractionOne {
      override def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful] = {
        CompletableFuture.completedFuture(InteractionOneSuccessful("output"))
      }
    }

    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
        .withIdleTimeout(10.milliseconds.toJava)
        .withRetentionPeriodCheckInterval(10.milliseconds.toJava)
        .withAllowAddingRecipeWithoutRequiringInstances(true),
      List(InteractionInstance.unsafeFrom[CompletableFuture](new InteractionOneInterfaceImplementation())))
      .join()

    val recipeId: String = RecipeCompiler.compileRecipe(recipe).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(recipe), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient"))).join()
    Thread.sleep(120)

    assertThrowsCause[NoSuchProcessException](baker.getRecipeInstanceState(recipeInstanceId).join())
  }

  it should "delete a process after the idleTimeOut if the process is inactive" taggedAs Retryable in {
    val recipe = Recipe("tempRecipe2")
      .withInteractions(
        interactionOne
      )
      .withSensoryEvents(initialEvent)

    class InteractionOneInterfaceImplementation extends InteractionOne {
      override def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful] = {
        CompletableFuture.completedFuture(InteractionOneSuccessful("output"))
      }
    }

    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
        .withIdleTimeout(100.milliseconds.toJava)
        .withRetentionPeriodCheckInterval(10.milliseconds.toJava)
        .withAllowAddingRecipeWithoutRequiringInstances(true),
      List(InteractionInstance.unsafeFrom[CompletableFuture](new InteractionOneInterfaceImplementation())))
      .join()

    val recipeId: String = RecipeCompiler.compileRecipe(recipe).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(recipe), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient"))).join()
    Thread.sleep(200)

    assertThrowsCause[NoSuchProcessException](baker.getRecipeInstanceState(recipeInstanceId).join())
  }

  it should "not delete a process after the Idle Timeout if it is still executing" in {
    val recipe = Recipe("tempRecipe3")
      .withInteractions(
        interactionOne
          .withFailureStrategy(InteractionFailureStrategy.RetryWithIncrementalBackoff(
            initialDelay = 5.milliseconds, maximumRetries = 100, maxTimeBetweenRetries = Some(5.milliseconds))),
      )
      .withSensoryEvents(initialEvent)

    class InteractionOneInterfaceImplementation extends InteractionOne {
      override def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful] = {
        CompletableFuture.failedFuture(new RuntimeException("Failing interaction"))
      }
    }

    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
        .withIdleTimeout(100.milliseconds.toJava)
        .withRetentionPeriodCheckInterval(10.milliseconds.toJava)
        .withAllowAddingRecipeWithoutRequiringInstances(true),
      List(InteractionInstance.unsafeFrom[CompletableFuture](new InteractionOneInterfaceImplementation())))
      .join()

    val recipeId: String = RecipeCompiler.compileRecipe(recipe).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(recipe), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()

    // Running in the background, the interaction will fail and retry for a while, but the process should not be deleted due to the idle timeout
    val completion = baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient")))
    Thread.sleep(120)

    val result: RecipeInstanceState = baker.getRecipeInstanceState(recipeInstanceId).join()
    result should not be null

    completion.join()
  }

  it should "not delete a process if the idle timeout is reset due to activity" taggedAs Retryable in {
    val recipe = Recipe("tempRecipe3")
      .withInteractions(
        interactionOne
      )
      .withSensoryEvents(initialEvent)

    class InteractionOneInterfaceImplementation extends InteractionOne {
      override def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful] = {
        CompletableFuture.failedFuture(new RuntimeException("Failing interaction"))
      }
    }

    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
        .withIdleTimeout(100.milliseconds.toJava)
        .withRetentionPeriodCheckInterval(10.milliseconds.toJava)
        .withAllowAddingRecipeWithoutRequiringInstances(true),
      List(InteractionInstance.unsafeFrom[CompletableFuture](new InteractionOneInterfaceImplementation())))
      .join()

    val recipeId: String = RecipeCompiler.compileRecipe(recipe).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(recipe), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient"))).join()
    Thread.sleep(80)
    baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient"))).join()
    Thread.sleep(80)

    val result: RecipeInstanceState = baker.getRecipeInstanceState(recipeInstanceId).join()
    result should not be null
  }

  it should "delete a process after the RetentionPeriod if it is still executing" in {
    val recipe = Recipe("tempRecipe4")
      .withInteractions(
        interactionOne
          .withFailureStrategy(InteractionFailureStrategy.RetryWithIncrementalBackoff(
            initialDelay = 5.milliseconds, maximumRetries = 100, maxTimeBetweenRetries = Some(5.milliseconds))),
      )
      .withSensoryEvents(initialEvent)
      .withRetentionPeriod(100.milliseconds)

    class InteractionOneInterfaceImplementation() extends InteractionOne {
      override def apply(recipeInstanceId: String, initialIngredient: String): CompletableFuture[InteractionOneSuccessful] = {
        CompletableFuture.failedFuture(new RuntimeException("Failing interaction"))
      }
    }

    val recipeInstanceId = UUID.randomUUID().toString

    val baker = buildBaker(
      BakerConfig.default()
        .withIdleTimeout(100.milliseconds.toJava)
        .withRetentionPeriodCheckInterval(10.milliseconds.toJava)
        .withAllowAddingRecipeWithoutRequiringInstances(true),
      List(InteractionInstance.unsafeFrom[CompletableFuture](new InteractionOneInterfaceImplementation())))
      .join()

    val recipeId: String = RecipeCompiler.compileRecipe(recipe).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(recipe), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.fireEventAndResolveWhenCompleted(recipeInstanceId, EventInstance.unsafeFrom(InitialEvent("initialIngredient"))).join()
    Thread.sleep(120)

    assertThrowsCause[NoSuchProcessException](baker.getRecipeInstanceState(recipeInstanceId).join())
  }

  it should "delete a process manually keeping it in the index when removeFromIndex is false" in {
    val recipeInstanceId = UUID.randomUUID().toString
    val baker = buildBaker(
      BakerConfig.default().withAllowAddingRecipeWithoutRequiringInstances(true), List.empty).join()
    val recipeId = RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteFalse")).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteFalse")), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()
    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe true

    baker.deleteRecipeInstance(recipeInstanceId, removeFromIndex = false).join()

    // Tombstone stays in the index: the id is known, but no longer active and cannot be reused
    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe true
    baker.getAllRecipeInstancesMetadata.join().map(_.recipeInstanceId) should not contain recipeInstanceId
    assertThrowsCause[ProcessDeletedException](baker.bake(recipeId, recipeInstanceId).join())
    assertThrowsCause[ProcessDeletedException](baker.getRecipeInstanceState(recipeInstanceId).join())

    // Deleting again with removeFromIndex = true removes the tombstone as well
    baker.deleteRecipeInstance(recipeInstanceId, removeFromIndex = true).join()
    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe false
    baker.bake(recipeId, recipeInstanceId).join()
  }

  it should "delete a process manually removing it from the index when removeFromIndex is true" in {
    val recipeInstanceId = UUID.randomUUID().toString
    val baker = buildBaker(
      BakerConfig.default().withAllowAddingRecipeWithoutRequiringInstances(true), List.empty).join()
    val recipeId = RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteTrue")).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteTrue")), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()

    baker.deleteRecipeInstance(recipeInstanceId, removeFromIndex = true).join()

    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe false
    // The id can be baked again immediately
    baker.bake(recipeId, recipeInstanceId).join()
    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe true
  }

  it should "delete a process manually with the single argument overload" in {
    val recipeInstanceId = UUID.randomUUID().toString
    val baker = buildBaker(
      BakerConfig.default().withAllowAddingRecipeWithoutRequiringInstances(true), List.empty).join()
    val recipeId = RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteSingleArg")).recipeId
    baker.addRecipe(RecipeCompiler.compileRecipe(TestRecipe.getRecipe("InMemoryDeleteSingleArg")), validate = false).join()
    baker.bake(recipeId, recipeInstanceId).join()

    baker.deleteRecipeInstance(recipeInstanceId).join()

    baker.hasRecipeInstance(recipeInstanceId).join() shouldBe true
    assertThrowsCause[ProcessDeletedException](baker.bake(recipeId, recipeInstanceId).join())
  }

  it should "fail deleting a process that does not exist" in {
    val baker = buildBaker(
      BakerConfig.default().withAllowAddingRecipeWithoutRequiringInstances(true), List.empty).join()

    assertThrowsCause[NoSuchProcessException](
      baker.deleteRecipeInstance(UUID.randomUUID().toString, removeFromIndex = false).join())
    assertThrowsCause[NoSuchProcessException](
      baker.deleteRecipeInstance(UUID.randomUUID().toString, removeFromIndex = true).join())
  }
}
