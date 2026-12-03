val adapter = taskKey[File]("Writes build/adapter, a launcher for the compiled adapter")

lazy val root = (project in file("."))
  .settings(
    scalaVersion := "3.3.6",
    Compile / unmanagedSourceDirectories := Seq(
      baseDirectory.value / "src",
      baseDirectory.value / ".." / ".." / ".." / ".." / "adapters" / "common" / "scala",
    ),
    Compile / unmanagedResourceDirectories := Seq.empty,
    Test / unmanagedSourceDirectories := Seq.empty,
    adapter := {
      val classpath = (Compile / fullClasspath).value.files.mkString(java.io.File.pathSeparator)
      val launcher = baseDirectory.value / "build" / "adapter"
      IO.write(launcher, s"""#!/bin/sh
        |exec java -cp '$classpath' scalaidentity.Adapter "$$@"
        |""".stripMargin)
      launcher.setExecutable(true)
      launcher
    },
  )
