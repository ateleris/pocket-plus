# Usage: ./verify.sh [--parallel N] [stainless option]
# N is the number of VCs checked at a time.
PARALLEL=8
if [ "$1" = "--parallel" ]; then
  PARALLEL="$2"
  shift 2
fi


# -Dparallel is a JVM system property read by Stainless, not a Stainless option: the launcher
# forwards $JAVA_OPTS to java and everything else to stainless.Main, which drops -D arguments.
# Passing it as an argument (as this script used to) ran the VCs one at a time. Override the
# worker count with --parallel N.
# The decoder proofs need a larger stack. Put caller options last so JAVA_OPTS can override it.
JAVA_OPTS="-Xss512m -Dparallel=${PARALLEL:-2} ${JAVA_OPTS:-}" stainless\
  ./src/main/scala/pocket/specification/RunLengthEncDec.scala\
  ./src/main/scala/pocket/specification/EncoderState.scala\
  ./src/main/scala/pocket/specification/DecoderState.scala\
  ./src/main/scala/pocket/specification/EncDecUtils.scala\
  ./src/main/scala/pocket/specification/BitVectors.scala\
  ./src/main/scala/pocket/specification/ListUtils.scala\
  ./src/main/scala/pocket/refinement1/R1EncoderState.scala\
  ./src/main/scala/pocket/refinement1/R1Encoder.scala\
  ./src/main/scala/pocket/refinement1/R1EncoderProof.scala\
  ./src/main/scala/pocket/refinement1/R1DecoderState.scala\
  ./src/main/scala/pocket/refinement1/R1Decoder.scala\
  ./src/main/scala/pocket/refinement1/R1DecoderProof.scala\
  ./src/main/scala/pocket/refinement1/R1RoundTripProof.scala\
  ./src/main/scala/pocket/specification/Encoder.scala\
  ./src/main/scala/pocket/specification/Decoder.scala\
  ./src/main/scala/pocket/specification/RoundTripProof.scala\
  ./src/main/scala/pocket/specification/RobustnessProof.scala\
  ./src/main/scala/pocket/specification/SynchronizationProof.scala\
  ./src/main/scala/pocket/specification/EntryPoints.scala\
  ./src/main/scala/pocket/PocketImperative.scala\
  ./src/main/scala/pocket/imperative/RunLengthEncDecMut.scala\
  ./src/main/scala/pocket/imperative/CountReader.scala\
  ./src/main/scala/pocket/imperative/RunLengthReader.scala\
  ./src/main/scala/pocket/refinement2/ChangeHistory.scala\
  ./src/main/scala/pocket/refinement2/EncoderVectors.scala\
  ./src/main/scala/pocket/refinement2/Extraction.scala\
  ./src/main/scala/pocket/refinement2/Insertion.scala\
  ./src/main/scala/pocket/refinement2/DecoderVectors.scala\
  ./src/main/scala/pocket/refinement2/PacketHeader.scala\
  ./src/main/scala/pocket/refinement2/PacketWriter.scala\
  ./src/main/scala/pocket/refinement2/PacketReader.scala\
  ./src/main/scala/pocket/refinement2/FlagHistory.scala\
  ./src/main/scala/pocket/refinement2/Clock.scala\
  ./src/main/scala/pocket/refinement2/R2EncoderState.scala\
  ./src/main/scala/pocket/refinement2/R2DecoderState.scala\
  ./src/main/scala/pocket/refinement2/R2Encoder.scala\
  ./src/main/scala/pocket/refinement2/R2DecoderProof.scala\
  ./src/main/scala/pocket/refinement2/R2Decoder.scala\
  ./src/main/scala/pocket/refinement2/R2RoundTripProof.scala\
  ./src/main/scala/pocket/PocketExecSpecLemmas.scala\
  ./src/main/scala/pocket/ListLemmas.scala\
  ./src/main/scala/pocket/datastructure/arrays/BitArray.scala\
  ./src/main/scala/pocket/datastructure/arrays/ByteArray.scala\
  ./src/main/scala/pocket/datastructure/arrays/IntArray.scala\
  ./src/main/scala/pocket/datastructure/Utils.scala\
  --config-file=stainless.conf -Dparallel=${PARALLEL:-2} $1
