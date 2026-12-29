// Stainless comes from Maven Central: its library as a dependency, and Stainless itself as a plugin
// of the Scala 3 compiler (https://epfl-lara.github.io/stainless/installation.html#maven-central).
// Nothing else is installed for Stainless; install_solvers.sh downloads the z3 and cvc5 binaries the
// verification uses (its plugin bundles a native Z3, which does not prove every VC).
val stainlessVersion = "0.11.6"

// The files Stainless verifies (the `verify` project) and translates to C (the `genc` task). Their
// paths are relative to src/main/scala/pocket.
val verifiedSources = Seq(
  "specification/RunLengthEncDec.scala",
  "specification/EncoderState.scala",
  "specification/DecoderState.scala",
  "specification/EncDecUtils.scala",
  "specification/BitVectors.scala",
  "specification/ListUtils.scala",
  "specification/Encoder.scala",
  "refinement1/R1EncoderState.scala",
  "refinement1/R1Encoder.scala",
  "refinement1/R1EncoderProof.scala",
  "refinement1/R1DecoderState.scala",
  "refinement1/R1Decoder.scala",
  "refinement1/R1DecoderProof.scala",
  "refinement1/R1RoundTripProof.scala",
  "specification/Decoder.scala",
  "specification/RoundTripProof.scala",
  "specification/RobustnessProof.scala",
  "specification/SynchronizationProof.scala",
  "specification/EntryPoints.scala",
  "PocketImperative.scala",
  "imperative/RunLengthEncDecMut.scala",
  "imperative/CountReader.scala",
  "imperative/RunLengthReader.scala",
  "refinement2/ChangeHistory.scala",
  "refinement2/EncoderVectors.scala",
  "refinement2/Extraction.scala",
  "refinement2/Insertion.scala",
  "refinement2/DecoderVectors.scala",
  "refinement2/PacketHeader.scala",
  "refinement2/PacketWriter.scala",
  "refinement2/PacketReader.scala",
  "refinement2/FlagHistory.scala",
  "refinement2/Clock.scala",
  "refinement2/R2EncoderState.scala",
  "refinement2/R2DecoderState.scala",
  "refinement2/R2Encoder.scala",
  "refinement2/R2DecoderProof.scala",
  "refinement2/R2Decoder.scala",
  "refinement2/R2RoundTripProof.scala",
  "PocketExecSpecLemmas.scala",
  "ListLemmas.scala",
  "datastructure/arrays/BitArray.scala",
  "datastructure/arrays/ByteArray.scala",
  "datastructure/arrays/IntArray.scala",
  "datastructure/Utils.scala",
)
// What GenC reads: the codec, the bit array it stores its vectors in, and the functional specification and
// the lemmas, which the codec refers to in its contracts and ghost code (none of them ends up in the C)
val gencSources = Seq(
  "PocketImperative.scala",
  "imperative/RunLengthEncDecMut.scala",
  "imperative/CountReader.scala",
  "imperative/RunLengthReader.scala",
  "refinement2/ChangeHistory.scala",
  "refinement2/EncoderVectors.scala",
  "refinement2/Extraction.scala",
  "refinement2/Insertion.scala",
  "refinement2/DecoderVectors.scala",
  "refinement2/PacketHeader.scala",
  "refinement2/PacketWriter.scala",
  "refinement2/PacketReader.scala",
  "refinement2/FlagHistory.scala",
  "refinement2/Clock.scala",
  "refinement2/R2EncoderState.scala",
  "refinement2/R2DecoderState.scala",
  "refinement2/R2Encoder.scala",
  "refinement2/R2DecoderProof.scala",
  "refinement2/R2Decoder.scala",
  "refinement1/R1EncoderState.scala",
  "refinement1/R1Encoder.scala",
  "refinement1/R1EncoderProof.scala",
  "refinement1/R1DecoderState.scala",
  "refinement1/R1Decoder.scala",
  "datastructure/arrays/BitArray.scala",
  "datastructure/Utils.scala",
  "specification/RunLengthEncDec.scala",
  "specification/EncoderState.scala",
  "specification/DecoderState.scala",
  "specification/EncDecUtils.scala",
  "specification/BitVectors.scala",
  "specification/ListUtils.scala",
  "specification/Encoder.scala",
  "specification/Decoder.scala",
  "specification/RoundTripProof.scala",
  "PocketExecSpecLemmas.scala",
  "ListLemmas.scala",
)

lazy val stainlessSettings = Seq(
  version := "0.1.0-SNAPSHOT",
  // The Scala 3 compiler of the lab, with which Stainless is built
  scalaOrganization := "ch.epfl.lara",
  scalaVersion := "3.11.0-RC1-bin-20261213-84c455a-NIGHTLY",
  libraryDependencies += "ch.epfl.lara" %% "stainless-library" % stainlessVersion,
  addCompilerPlugin(("ch.epfl.lara" % "stainless-dotty-plugin" % stainlessVersion).cross(CrossVersion.full)),
)

val pocketDir = settingKey[File]("Directory of the Scala sources of POCKET+")
val genc = taskKey[Unit]("Translates the imperative codec to C with Stainless GenC, into ../native/generated")

// The program, its tests and demos. The plugin only removes the ghost code here: the verification
// is done by the `verify` project, on the verified sources only.
lazy val root = (project in file("."))
  .settings(stainlessSettings)
  .settings(
    name := "PocketPlus",
    pocketDir := (Compile / scalaSource).value / "pocket",
    scalacOptions += "-P:stainless:verify:false",
    run / fork := true,
    javaOptions += "-Xss256m",

    // GenC runs the main class of Stainless, which is in the plugin JAR with its dependencies, except
    // the Scala compiler. The JAR of the Stainless library has to come before it: GenC reads the
    // definitions of the library from TASTy files, which the plugin JAR does not have.
    genc := {
      val output = (baseDirectory.value / ".." / "native" / "generated" / "pocketplus.c").getCanonicalFile
      val pluginJars = (StainlessGenC / update).value.select(configurationFilter(StainlessGenC.name))
      val stainlessJars = (Compile / managedClasspath).value.files ++ scalaInstance.value.allJars ++ pluginJars
      val sources = gencSources.map(f => (pocketDir.value / f).getAbsolutePath)
      val args = Seq("--config-file=false", "--genc", "--skip-verification", s"--genc-output=$output") ++ sources
      val options = ForkOptions()
        .withRunJVMOptions(Vector("-Xss512m", "--sun-misc-unsafe-memory-access=allow"))
        .withWorkingDirectory(baseDirectory.value)
      val exit = Fork.java(options, Seq("-cp", stainlessJars.mkString(java.io.File.pathSeparator), "stainless.Main") ++ args)
      if (exit != 0) sys.error(s"GenC failed with exit code $exit")
    },
    ivyConfigurations += StainlessGenC,
    libraryDependencies += ("ch.epfl.lara" % "stainless-dotty-plugin" % stainlessVersion % StainlessGenC).cross(CrossVersion.full),
  )

lazy val StainlessGenC = config("stainless-genc").hide

// Verifies the verified sources: `sbt verify/clean verify/compile` (`clean` so that all the files
// are extracted again; the VC cache in .stainless-cache keeps the checks of the unchanged VCs).
// Stainless reads its options from stainless.conf, which it finds in the working directory of sbt.
// sbt needs a base directory per project, but this one has no files of its own: its sources are
// those of `root`, and its build output goes to target/verify.
lazy val verify = (project in file("target/verify"))
  .settings(stainlessSettings)
  .settings(
    name := "PocketPlus-verify",
    target := baseDirectory.value,
    Compile / unmanagedSourceDirectories := Seq.empty,
    Compile / unmanagedSources := verifiedSources.map(f => (root / pocketDir).value / f),
    Compile / unmanagedResourceDirectories := Seq.empty,
    Test / unmanagedSourceDirectories := Seq.empty,
  )
