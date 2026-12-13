package com.ing.baker.types

import com.typesafe.config.ConfigFactory
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpecLike

class ConvertersSpec extends AnyWordSpecLike with Matchers {

  "Converters.loadDefaultModulesFromConfig" should {

    "load the default modules from the merged configuration" in {
      val modules = Converters.loadDefaultModulesFromConfig(ConfigFactory.load())

      modules.keySet should contain(classOf[java.util.List[_]])
      modules.keySet should contain(classOf[java.util.Map[_, _]])
      modules.keySet should contain(classOf[scala.Option[_]])
      modules.keySet should contain(classOf[java.lang.Object])
    }

    "fall back to the bundled defaults when baker.types is missing from the configuration" in {
      // Regression test for issue #1855: in a fat jar only one root reference.conf
      // survives unpacking, so baker.types can be absent from ConfigFactory.load().
      // Loading must not throw (which previously surfaced as ExceptionInInitializerError).
      val modules = Converters.loadDefaultModulesFromConfig(ConfigFactory.empty())

      modules.keySet should contain(classOf[java.util.List[_]])
      modules.keySet should contain(classOf[java.util.Map[_, _]])
      modules.keySet should contain(classOf[scala.Option[_]])
      modules.keySet should contain(classOf[java.lang.Object])
      modules.keySet should contain(classOf[java.util.UUID])
    }

    "load modules supplied by a configuration that defines baker.types" in {
      val config = ConfigFactory.parseString(
        """baker.types { "java.util.UUID" = "com.ing.baker.types.modules.UUIDModule" }""")

      val modules = Converters.loadDefaultModulesFromConfig(config)

      modules.keySet shouldBe Set(classOf[java.util.UUID])
    }
  }
}
