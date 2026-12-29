val stainlessVersion = "0.11.6"

val pocketplusSource = sys.props.getOrElse("pocketplus.source",
  sys.error("pass the pocketplus checkout as -Dpocketplus.source=<dir>"))

val adapter = taskKey[File]("Writes build/adapter, a launcher for the compiled adapter")

lazy val root = (project in file("."))
  .settings(
    scalaOrganization := "ch.epfl.lara",
    scalaVersion := "3.11.0-RC1-bin-20261213-84c455a-NIGHTLY",
    libraryDependencies += "ch.epfl.lara" %% "stainless-library" % stainlessVersion,
    addCompilerPlugin(("ch.epfl.lara" % "stainless-dotty-plugin" % stainlessVersion).cross(CrossVersion.full)),
    scalacOptions ++= Seq("-P:stainless:verify:false", "-P:stainless:ghost-elim:true"),
    Compile / unmanagedSourceDirectories := Seq(
      baseDirectory.value / "src",
      baseDirectory.value / ".." / "common" / "scala",
      file(pocketplusSource) / "scala" / "src" / "main" / "scala" / "pocket" / "format",
      file(pocketplusSource) / "scala" / "src" / "main" / "scala" / "pocket" / "specification",
    ),
    Compile / unmanagedResourceDirectories := Seq.empty,
    Test / unmanagedSourceDirectories := Seq.empty,
    adapter := {
      val classpath = (Compile / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
      val launcher = baseDirectory.value / "build" / "adapter"
      // Conformance runs one JVM per CPU. By default, each could grow to a quarter of the memory.
      IO.write(launcher, s"""#!/bin/sh
        |exec java -Xss1g -Xmx512m -XX:+UseSerialGC -cp '$classpath' pocketplusscala.Adapter "$$@"
        |""".stripMargin)
      launcher.setExecutable(true)
      launcher
    },
  )
