package pocket.test

import stainless.collection.{List as SList, Nil as SNil}
import stainless.lang.{Some as SSome, None as SNone}
import stainless.math.Unsigned.*
import datastructure.arrays.BitArray
import pocket.PocketImperative
import pocket.PocketImperative.{Layout, Errors, EncoderMut, DecoderMut}
import pocket.specification.{Encoder, Decoder, EncDecUtils}
import pocket.specification.{EncoderState as SpecEncoderState, DecoderState as SpecDecoderState}

/** Cross-checks the imperative codec (PocketImperative.scala), run on the JVM, against the functional specification,
  * on randomized packet sequences. This is the refinement that is to be proven, checked on examples:
  *
  *  - encodeStep writes the bits of Encoder.step, and leaves a state that represents the state of the specification,
  *    by the relation of docs/verification_plan.md;
  *  - when the output buffer is too small, encodeStep returns ErrCapacity and leaves its state unchanged;
  *  - decodeStep, on a packet followed by other bits, consumes the packet only, and gives the vector and the state
  *    of Decoder.step;
  *  - on arbitrary bits, decodeStep consumes n bits exactly when Decoder.step accepts the first n bits, with the
  *    same result, and otherwise returns ErrMalformed and leaves its state and its output buffer unchanged.
  *
  * It also runs the imperative encoder on the differential test vectors, against the output of the reference C
  * implementation.
  *
  * The preconditions that PocketImperative.scala writes with `require` are checked when the JVM runs it, so a run
  * also checks that they hold on every call it makes. The bit arrays are allocated with random bits past their size
  * and the buffers with random content, to catch a read of a bit that was not written.
  */
object ImperativeCrossCheckTest {
  import SpecTest.{toSList, toArray, bits}

  type Bits = IndexedSeq[Boolean]

  final class Failed(msg: String) extends RuntimeException(msg)
  def check(cond: Boolean, msg: => String): Unit = if (!cond) throw new Failed(msg)

  /** How often each case of the output vector was met, to see that the random sequences reach them all. */
  val coverage = scala.collection.mutable.LinkedHashMap[String, Int]()
  def cover(name: String, hit: Boolean = true): Unit = coverage(name) = coverage.getOrElse(name, 0) + (if hit then 1 else 0)

  // ---- bit arrays ----

  /** A bit array of n bits, all random, as are the unused bits of its last word. */
  def garbage(n: Int, rnd: scala.util.Random): BitArray =
    BitArray(Array.fill(math.max(1, (n + 31) >>> 5))(rnd.nextInt().toUInt), n)

  def fromBits(b: Bits, rnd: scala.util.Random): BitArray = {
    val a = garbage(b.length, rnd)
    for (i <- b.indices) a(i) = b(i)
    a
  }

  def toBits(a: BitArray, from: Int, n: Int): Bits = IndexedSeq.tabulate(n)(i => a(from + i))
  def toBits(a: BitArray): Bits = toBits(a, 0, a.size)
  def str(b: Bits): String = bits(b.toArray)

  // ---- imperative states ----

  def newEncoder(f: Int, m0: Bits, rnd: scala.util.Random): PocketImperative.EncoderState = {
    // Every field starts with a value that encoderInit must overwrite, within the invariant of the state.
    val st = PocketImperative.EncoderState(f, rnd.nextInt(17), garbage(f, rnd), garbage(f, rnd), garbage(f, rnd),
      garbage(Layout.HistoryVectors * Layout.bitsPerSlot(f), rnd), rnd.nextInt(128).toUByte, rnd.nextInt(7), rnd.nextInt(9),
      rnd.nextInt(65536).toUShort, garbage(f, rnd), garbage(f, rnd))
    EncoderMut.encoderInit(st, fromBits(m0, rnd))
    st
  }

  def newDecoder(f: Int, rnd: scala.util.Random): PocketImperative.DecoderState = {
    val st = PocketImperative.DecoderState(f, rnd.nextInt(17), garbage(f, rnd), garbage(f, rnd), rnd.nextInt(17), rnd.nextInt(17),
      garbage(f, rnd), garbage(f, rnd))
    DecoderMut.decoderInit(st)
    st
  }

  /** The fields of an encoder state that are not scratch. */
  def snapshot(st: PocketImperative.EncoderState): Seq[Any] =
    Seq(st.f, st.t, toBits(st.lastInput), toBits(st.mask), toBits(st.build), toBits(st.changeHistory),
      st.changeHistoryZero.toInt, st.historyHead, st.zeroRunBeyond, st.newMaskHistory.toInt)

  /** The fields of a decoder state that are not scratch. */
  def snapshot(st: PocketImperative.DecoderState): Seq[Any] =
    Seq(st.f, st.t, toBits(st.lastInput), toBits(st.mask), st.unknownMasks, st.unknownInputs)

  /** A decoder state with the same non-scratch fields, and its own arrays. */
  def copyOf(st: PocketImperative.DecoderState, rnd: scala.util.Random): PocketImperative.DecoderState =
    PocketImperative.DecoderState(st.f, st.t, fromBits(toBits(st.lastInput), rnd), fromBits(toBits(st.mask), rnd),
      st.unknownMasks, st.unknownInputs, garbage(st.f, rnd), garbage(st.f, rnd))

  // ---- the relation between the states (docs/verification_plan.md, "Correspondence with the functional states") ----

  def checkRelation(st: PocketImperative.EncoderState, spec: SpecEncoderState): Unit = {
    val f = st.f
    check(BigInt(f) == spec.f, "f")
    check(BigInt(st.t) == spec.t.min(BigInt(Layout.TSaturation)), s"t: ${st.t} for ${spec.t}")
    check(toBits(st.lastInput) == toArray(spec.itMinusOne).toIndexedSeq, "lastInput is not I_{t-1}")
    check(toBits(st.mask) == toArray(spec.mtMinusOne).toIndexedSeq, "mask is not M_{t-1}")
    check(toBits(st.build) == toArray(spec.btMinusOne).toIndexedSeq, "build is not B_{t-1}")
    val dts = spec.dts.toScala.map(d => toArray(d).toIndexedSeq)
    val flags = st.changeHistoryZero.toInt
    check(0 <= flags && flags <= 127, "bit 7 of changeHistoryZero is set")
    check(0 <= st.historyHead && st.historyHead < Layout.HistoryVectors, "historyHead")
    for (k <- 0 until math.min(Layout.HistoryVectors, dts.length)) {
      val slot = (st.historyHead - k + Layout.HistoryVectors) % Layout.HistoryVectors
      check(toBits(st.changeHistory, slot * Layout.bitsPerSlot(f), f) == dts(k), s"slot $slot is not D_{t-${k + 1}}")
      check(((flags >> slot) & 1) == (if dts(k).contains(true) then 0 else 1), s"zero flag of slot $slot")
    }
    val beyond = dts.drop(Layout.HistoryVectors).takeWhile(d => !d.contains(true)).length
    check(st.zeroRunBeyond == math.min(Layout.ZeroRunSaturation, beyond), s"zeroRunBeyond: ${st.zeroRunBeyond} for $beyond")
    val pts = toArray(spec.pts)
    val history = st.newMaskHistory.toInt
    for (k <- pts.indices) check(((history >> k) & 1) == (if pts(k) then 1 else 0), s"p_{t-${k + 1}}")
  }

  def checkRelation(st: PocketImperative.DecoderState, spec: SpecDecoderState): Unit = {
    check(BigInt(st.f) == spec.f, "decoder f")
    check(BigInt(st.t) == spec.t.min(BigInt(Layout.TSaturation)), s"decoder t: ${st.t} for ${spec.t}")
    check(toBits(st.lastInput) == toArray(spec.itMinusOne).toIndexedSeq, "decoder lastInput is not I_{t-1}")
    check(toBits(st.mask) == toArray(spec.mtMinusOne).toIndexedSeq, "decoder mask is not M_{t-1}")
    check(st.unknownMasks == 0 && st.unknownInputs == 0, "loss counters")
  }

  // ---- decoding ----

  /** Checks decodeStep on `received` against the specification, from a copy of the decoder state `st`, which
    * represents `spec`: it must consume n bits if Decoder.step accepts the first n bits of `received`, for the
    * same vector and state, and reject it if there is no such n. Returns the number of bits consumed, if any. */
  def checkDecode(st: PocketImperative.DecoderState, spec: SpecDecoderState, received: Bits, rnd: scala.util.Random): Option[Int] = {
    val f = st.f
    val accepted = (0 to received.length).filter(n => Decoder.decodeOutputVector(spec, toSList(received.take(n))).isDefined)
    check(accepted.length <= 1, s"the specification accepts prefixes of several lengths: $accepted")
    val copy = copyOf(st, rnd)
    val before = snapshot(copy)
    val out = garbage(f, rnd)
    val outBefore = toBits(out)
    val packet = fromBits(received, rnd)
    val res = DecoderMut.decodeStep(copy, packet, out)
    check(toBits(packet) == received, "decodeStep wrote into the packet")
    accepted.headOption match {
      case None =>
        check(res == Errors.ErrMalformed, s"decodeStep returns $res for a packet that the specification rejects: ${str(received)}")
        check(snapshot(copy) == before, "decodeStep changed the state for a malformed packet")
        check(toBits(out) == outBefore, "decodeStep wrote the output for a malformed packet")
        None
      case Some(n) =>
        check(res == n, s"decodeStep returns $res, the specification accepts $n bits of ${str(received)}")
        val (decoded, nextSpec) = Decoder.step(spec, toSList(received.take(n)))
        check(decoded == SSome(toSList(toBits(out))), s"decodeStep gives ${str(toBits(out))}, the specification $decoded")
        checkRelation(copy, nextSpec)
        Some(n)
    }
  }

  /** A packet damaged at random: bits flipped, cut short, or replaced by random bits; then followed by random bits. */
  def damaged(packet: Bits, rnd: scala.util.Random): Bits = {
    val base: Bits = rnd.nextInt(4) match {
      case 0 => packet.take(rnd.nextInt(packet.length + 1))
      case 1 => IndexedSeq.fill(rnd.nextInt(packet.length + 8))(rnd.nextBoolean())
      case _ =>
        val flips = Set.fill(1 + rnd.nextInt(3))(rnd.nextInt(packet.length))
        packet.zipWithIndex.map((b, i) => if flips(i) then !b else b)
    }
    base ++ IndexedSeq.fill(rnd.nextInt(3) * rnd.nextInt(12))(rnd.nextBoolean())
  }

  // ---- sequences ----

  /** Parameters of a random sequence.
    *
    * @param changeEvery an input bit flips once every `changeEvery` on average between two steps
    * @param quietEvery a step leaves the input unchanged for a while once every `quietEvery` on average
    * @param ptEvery p_t is set once every `ptEvery` steps on average; likewise for f_t and r_t
    * @param fixedR R_t of every step, or -1 for a random one at every step
    * @param fuzz damaged packets decoded at every step
    */
  case class Profile(f: Int, steps: Int, changeEvery: Int, quietEvery: Int, ptEvery: Int, ftEvery: Int, rtEvery: Int, fixedR: Int, fuzz: Int)

  def runSequence(p: Profile, seed: Long): Unit = {
    import SpecEncoderState.build0
    val rnd = new scala.util.Random(seed)
    val f = p.f
    val F = BigInt(f)
    val cap = Layout.maxOutputBits(f)

    val m0: Bits = IndexedSeq.fill(f)(rnd.nextInt(3) == 0)
    var spec = SpecEncoderState(t = 0, f = F, m0 = toSList(m0), pts = SNil(),
      itMinusOne = build0(F), btMinusOne = build0(F), mtMinusOne = toSList(m0), dts = SNil())
    val enc = newEncoder(f, m0, rnd)
    checkRelation(enc, spec)

    var specDec = SpecDecoderState(0, F, build0(F), build0(F))
    val dec = newDecoder(f, rnd)
    checkRelation(dec, specDec)

    var it: Bits = IndexedSeq.fill(f)(rnd.nextBoolean())
    var quiet = 0
    for (step <- 0 until p.steps) {
      val robustnessT = if p.fixedR >= 0 then p.fixedR else rnd.nextInt(Layout.MaxR + 1)
      val forced = spec.t <= robustnessT // blue book 3.3.2 c) and d)
      val pt = rnd.nextInt(p.ptEvery) == 0
      val ft = forced || rnd.nextInt(p.ftEvery) == 0
      val rt = forced || rnd.nextInt(p.rtEvery) == 0
      def where = s"F=$f seed=$seed step=$step (R_t=$robustnessT p_t=$pt f_t=$ft r_t=$rt)"

      try {
        val (specPacket, nextSpec) = Encoder.step(spec, toSList(it), pt, ft, rt, robustnessT)
        val expected = toArray(specPacket).toIndexedSeq
        check(expected.length <= cap, s"the packet has ${expected.length} bits, more than the bound $cap")

        // A buffer that is too small: an error, and no change of state
        val before = snapshot(enc)
        for (_ <- 0 until 2) {
          val small = garbage(rnd.nextInt(expected.length), rnd)
          val res = EncoderMut.encodeStep(enc, fromBits(it, rnd), pt, ft, rt, robustnessT, small)
          check(res == Errors.ErrCapacity, s"encodeStep returns $res for ${small.size} bits of capacity, the packet has ${expected.length}")
          check(snapshot(enc) == before, "encodeStep changed the state when the buffer was too small")
        }

        // A buffer of the exact size, or the largest one
        val out = garbage(if rnd.nextBoolean() then expected.length else cap, rnd)
        val input = fromBits(it, rnd)
        val res = EncoderMut.encodeStep(enc, input, pt, ft, rt, robustnessT, out)
        check(res == expected.length, s"encodeStep returns $res, the specification writes ${expected.length} bits")
        check(toBits(out, 0, res) == expected, s"encodeStep writes\n  ${str(toBits(out, 0, res))}\nthe specification\n  ${str(expected)}")
        check(toBits(input) == it, "encodeStep wrote into its input")
        checkRelation(enc, nextSpec)

        // The cases of the output vector that this step went through, read off the specification
        val vt = Encoder.compVt(spec, robustnessT).toInt
        val changes = (nextSpec.dts.head :: spec.dts.take(robustnessT).toScala).map(d => toArray(d).toIndexedSeq)
        val mt = toArray(nextSpec.mtMinusOne)
        val hasE = vt != 0 && changes.exists(_.contains(true))
        val hasK = hasE && (0 until f).exists(i => changes.exists(_(i)) && !mt(i))
        val ct = hasK && (pt :: toArray(spec.pts).toList).take(vt + 1).count(identity) > 1
        cover("e_t = 0", hasE && !hasK)
        cover("e_t = 1, c_t = 0", hasK && !ct)
        cover("c_t = 1, d_t = 1", ct && !ft && !rt)
        cover("c_t = 1, f_t = 1, r_t = 0", ct && ft && !rt)
        cover("c_t = 1, r_t = 1", ct && rt)
        cover("t <= R_t", forced)
        cover("V_t = 0", vt == 0)
        cover("V_t > R_t", vt > robustnessT)
        cover("V_t > 7 (zeroRunBeyond)", vt > 7)
        cover("V_t = 15", vt == 15)
        cover("d_t = 1", !ft && !rt)
        cover("f_t = 1, r_t = 0", ft && !rt)
        cover("f_t = 0, r_t = 1", !ft && rt)
        cover("f_t = 1, r_t = 1", ft && rt)
        cover("p_t = 1", pt)
        cover("D_t != 0", toArray(nextSpec.dts.head).contains(true))

        // Decoding the packet, followed by other bits
        val suffix = IndexedSeq.fill(rnd.nextInt(3) * rnd.nextInt(20))(rnd.nextBoolean())
        val consumed = checkDecode(dec, specDec, expected ++ suffix, rnd)
        check(consumed == Some(expected.length), s"the packet is not decoded: $consumed")

        // Damaged packets
        for (_ <- 0 until p.fuzz) {
          val accepted = checkDecode(dec, specDec, damaged(expected, rnd), rnd)
          cover("damaged packet rejected", accepted.isEmpty)
          cover("damaged packet accepted", accepted.isDefined)
        }

        // The decoder itself moves on with the packet
        val decodedOut = garbage(f, rnd)
        val used = DecoderMut.decodeStep(dec, fromBits(expected ++ suffix, rnd), decodedOut)
        check(used == expected.length, s"decodeStep returns $used for a packet of ${expected.length} bits")
        check(toBits(decodedOut) == it, s"decodeStep gives ${str(toBits(decodedOut))} for ${str(it)}")
        val (_, nextSpecDec) = Decoder.step(specDec, specPacket)
        checkRelation(dec, nextSpecDec)
        check(EncDecUtils.inSync(nextSpec, nextSpecDec), "the specification is out of sync")

        spec = nextSpec
        specDec = nextSpecDec
      } catch {
        case e: Failed => throw new Failed(s"$where: ${e.getMessage}")
        case e: Exception => throw new RuntimeException(s"$where: $e", e)
      }

      // The next input: a few bits flipped, or none for a while, so that the change vectors are zero for long enough
      if (quiet > 0) quiet -= 1
      else if (rnd.nextInt(p.quietEvery) == 0) quiet = rnd.nextInt(30)
      else it = it.map(b => if rnd.nextInt(p.changeEvery) == 0 then !b else b)
    }
  }

  // ---- differential vectors ----

  /** The imperative encoder on a sequence of the differential test vectors, against the reference C implementation. */
  def runDifferential(c: SpecTest.SeqCase): Unit = {
    val rnd = new scala.util.Random(0L)
    val enc = newEncoder(c.f, c.m0.toIndexedSeq, rnd)
    val got = new scala.collection.mutable.ArrayBuffer[Byte]()
    for (i <- c.packets.indices) {
      val (pt, ft, rt) = c.flags(i)
      val out = garbage(Layout.maxOutputBits(c.f), rnd)
      val res = EncoderMut.encodeStep(enc, fromBits(c.packets(i).toIndexedSeq, rnd), pt, ft, rt, c.robustnessT, out)
      check(res >= 0, s"${c.name}: encodeStep returns $res at packet $i")
      got ++= SpecTest.packBitsPadded(toBits(out, 0, res).toArray)
    }
    check(SpecTest.bytesToHex(got.toArray) == SpecTest.bytesToHex(c.expected), s"${c.name}: the output differs from the reference")
  }

  def main(args: Array[String]): Unit = {
    val sizes = Seq(1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 34, 35, 63, 64, 65, 100, 129, 257)
    val seedRnd = new scala.util.Random(0L)
    var ok = true
    var run = 0

    def attempt(name: String)(body: => Unit): Unit =
      try { body; println(s"PASS  $name") }
      catch {
        case e: Failed => ok = false; println(s"FAIL  $name\n  ${e.getMessage}")
        case e: Exception => ok = false; println(s"FAIL  $name\n  $e"); e.printStackTrace()
      }

    for (f <- sizes; variant <- 0 until 6) {
      val rnd = new scala.util.Random(seedRnd.nextLong())
      val p = Profile(
        f = f,
        steps = if f <= 64 then 120 else 60,
        changeEvery = Seq(3, 12, 40, 200, 1000, 12)(variant),
        quietEvery = Seq(40, 10, 5, 3, 2, 8)(variant),
        ptEvery = Seq(3, 2, 6, 10, 4, 1)(variant),
        ftEvery = Seq(4, 2, 8, 3, 20, 5)(variant),
        rtEvery = Seq(5, 3, 8, 20, 3, 6)(variant),
        fixedR = Seq(-1, -1, 0, 7, 2, -1)(variant),
        // Decoding every prefix of a damaged packet with the specification is slow: only for the short vectors
        fuzz = if f <= 35 then 6 else if f <= 65 then 2 else 0
      )
      val seed = rnd.nextLong()
      attempt(s"run $run: $p seed=$seed")(runSequence(p, seed))
      run += 1
    }

    for (c <- SpecTest.loadDifferentialCases("src/test/res/test-vectors/differential/cases.json"))
      attempt(s"differential ${c.name}")(runDifferential(c))

    println("Cases met:")
    for ((name, hits) <- coverage) println(f"  $hits%7d  $name")
    if (coverage.exists(_._2 == 0)) {
      ok = false
      println("FAIL  a case was never met")
    }
    if (!ok) sys.exit(1)
  }
}
