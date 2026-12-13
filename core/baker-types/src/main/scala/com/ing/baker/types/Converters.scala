package com.ing.baker.types

import com.typesafe.config.{Config, ConfigFactory, ConfigValue}
import com.typesafe.scalalogging.LazyLogging

import scala.annotation.nowarn
import scala.jdk.CollectionConverters._
import scala.reflect.runtime.universe
import scala.reflect.runtime.universe.TypeTag
import scala.util.Try

object Converters extends LazyLogging {


  private val configPathPrefix: String = "baker.types"
  private val defaultTypeConverter: TypeAdapter = new TypeAdapter(loadDefaultModulesFromConfig())

  // Bundled defaults, mirroring baker-types.conf (kept in sync with reference.conf).
  // Used only when the merged configuration contains no baker.types entry at all.
  // That happens when this library is packaged into a fat/uber jar: every dependency
  // ships a root reference.conf, but unpacking them into a single jar keeps only one
  // of those files, so the baker.types entry can be lost (issue #1855). Failing to
  // initialise here used to surface as an ExceptionInInitializerError on first use.
  // A def (not a val) so it is safe to use from loadDefaultModulesFromConfig() while
  // this object is still initialising defaultTypeConverter above.
  private def bundledDefaultTypes: String =
    """
      |baker.types {
      |  "java.util.List" = "com.ing.baker.types.modules.JavaModules$ListModule"
      |  "java.util.Set" = "com.ing.baker.types.modules.JavaModules$SetModule"
      |  "java.util.Map" = "com.ing.baker.types.modules.JavaModules$MapModule"
      |  "java.util.Optional" = "com.ing.baker.types.modules.JavaModules$OptionalModule"
      |  "java.util.UUID" = "com.ing.baker.types.modules.UUIDModule"
      |  "java.lang.Enum" = "com.ing.baker.types.modules.EnumModule"
      |  "scala.collection.immutable.List" = "com.ing.baker.types.modules.ScalaModules$ListModule"
      |  "scala.collection.immutable.Set" = "com.ing.baker.types.modules.ScalaModules$SetModule"
      |  "scala.collection.immutable.Map" = "com.ing.baker.types.modules.ScalaModules$MapModule"
      |  "scala.Option" = "com.ing.baker.types.modules.ScalaModules$OptionModule"
      |  "java.lang.Record" = "com.ing.baker.types.modules.RecordModule"
      |  "java.lang.Object" = "com.ing.baker.types.modules.PojoModule"
      |  "java.util.Currency" = "com.ing.baker.types.modules.CurrencyModule"
      |  "java.util.Date" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.LocalDate" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.LocalDateTime" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.OffsetDateTime" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.ZonedDateTime" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.Instant" = "com.ing.baker.types.modules.JavaTimeModule"
      |  "java.time.Duration" = "com.ing.baker.types.modules.DurationModule"
      |  "org.joda.time.DateTime" = "com.ing.baker.types.modules.JodaTimeModule"
      |  "org.joda.time.LocalDateTime" = "com.ing.baker.types.modules.JodaTimeModule"
      |  "org.joda.time.LocalDate" = "com.ing.baker.types.modules.JodaTimeModule"
      |}
      |""".stripMargin

  @nowarn
  def loadDefaultModulesFromConfig(): Map[Class[_], TypeModule] =
    loadDefaultModulesFromConfig(ConfigFactory.load())

  @nowarn
  private[types] def loadDefaultModulesFromConfig(config: Config): Map[Class[_], TypeModule] = {
    val typesConfig =
      if (config.hasPath(configPathPrefix)) {
        config.getConfig(configPathPrefix)
      } else {
        bundledTypesConfig()
      }

    typesConfig
      .entrySet()
      .asScala
      .flatMap(tryExtractPair)
      .toMap
  }

  private def bundledTypesConfig(): Config = {
    // baker-types.conf has a library-unique name, so (unlike reference.conf) it
    // survives being unpacked into a fat jar alongside other libraries.
    val fromResource = Try {
      ConfigFactory.parseResourcesAnySyntax(classOf[Value].getClassLoader, "baker-types")
    }.toOption.filter(_.hasPath(configPathPrefix))

    val bundled = fromResource match {
      case Some(resourceConfig) =>
        logger.warn(s"No '$configPathPrefix' found in loaded configuration, falling back to bundled baker-types.conf defaults")
        resourceConfig
      case None =>
        logger.warn(s"No '$configPathPrefix' found in loaded configuration, falling back to bundled default type modules")
        ConfigFactory.parseString(bundledDefaultTypes)
    }

    bundled.getConfig(configPathPrefix)
  }

  private def tryExtractPair(entry: java.util.Map.Entry[String, ConfigValue]): Option[(Class[_], TypeModule)] = {
    def stripQuotes(str: String) = str.stripPrefix("\"").stripSuffix("\"")

    val tried = Try {
      val moduleClassName = stripQuotes(entry.getValue.unwrapped.asInstanceOf[String])
      val className = stripQuotes(entry.getKey)

      val clazz = classOf[Value].getClassLoader.loadClass(className)
      val moduleClass = classOf[Value].getClassLoader.loadClass(moduleClassName)
      val module = moduleClass.getDeclaredConstructor().newInstance().asInstanceOf[TypeModule]

      (clazz, module)
    }

    if (tried.isFailure) logger.error(s"Failed to load type module ${entry.getKey}")

    tried.toOption
  }

  def readJavaType[T : TypeTag]: Type = readJavaType(createJavaType(mirror.typeOf[T]))

  def readJavaType(javaType: java.lang.reflect.Type): Type = defaultTypeConverter.readType(javaType)

  /**
    * Attempts to convert a java object to a value.
    *
    * @param obj The java object
    * @return a Value
    */
  def toValue(obj: Any): Value = defaultTypeConverter.fromJava(obj)

  /**
    * Attempts to convert a value to a desired java type.
    *
    * @param value    The value
    * @param javaType The desired java type.
    *
    * @return An instance of the java type.
    */
  @throws[IllegalArgumentException]("If failing to convert to the desired java type")
  def toJava(value: Value, javaType: java.lang.reflect.Type): Any = defaultTypeConverter.toJava(value, javaType)

  /**
    * Attempts to convert a value to a desired java type.
    *
    * @param value    The value
    * @return An instance of the java type.
    */
  @throws[IllegalArgumentException]("If failing to convert to the desired java type")
  def toJava[T : universe.TypeTag](value: Value): T = toJava(value, createJavaType(universe.typeOf[T])).asInstanceOf[T]
}
