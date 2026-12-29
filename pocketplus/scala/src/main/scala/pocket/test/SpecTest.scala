package pocket
package test

import stainless.collection.{List as SList, Nil as SNil}
import java.nio.file.{Files, Paths}
import pocket.specification.{Encoder, EncoderState, EntryPoints}

/** Encode test harness: pass an input vector and the expected packet, get a pass/fail report. */
object SpecTest {
  def toArray(l: SList[Boolean]): Array[Boolean] = l.toScala.toArray
  def toSList(a: Seq[Boolean]): SList[Boolean] = SList(a*)
  def bits(a: Array[Boolean]): String = a.map(b => if b then '1' else '0').mkString
  def bitsOf(s: String): Array[Boolean] = s.map(_ == '1').toArray

  def bytesToBits(bytes: Array[Byte]): Array[Boolean] = {
    val out = Array.fill(bytes.length * 8)(false)
    for (i <- bytes.indices; b <- 0 until 8)
      out(i * 8 + b) = ((bytes(i) >> (7 - b)) & 1) == 1
    out
  }

  /** Raw binary file as MSB-first bits (bit 7 of byte 0 first). */
  def readBin(path: String): Array[Boolean] = bytesToBits(Files.readAllBytes(Paths.get(path)))

  def hexToBytes(s: String): Array[Byte] =
    Array.tabulate(s.length / 2)(i => ((Character.digit(s(2 * i), 16) << 4) + Character.digit(s(2 * i + 1), 16)).toByte)

  def bytesToHex(bytes: Array[Byte]): String = bytes.map(b => f"${b & 0xff}%02x").mkString

  /** Pads bits to a byte boundary with false, then packs 8 bits/byte MSB first. */
  def packBitsPadded(bits: Array[Boolean]): Array[Byte] = {
    val padded = bits ++ Array.fill((8 - bits.length % 8) % 8)(false)
    padded.grouped(8).map(g => g.zipWithIndex.map((b, i) => if b then 1 << (7 - i) else 0).sum.toByte).toArray
  }

  case class Case(name: String, params: EncoderState, pt: Boolean, ft: Boolean, rt: Boolean, input: Array[Boolean], expected: Array[Boolean])

  /** Convenience for the common t=0 case: robustnessT=0, forced ft=rt=pt=true, zeroed prior state. */
  def t0Case(name: String, f: Int, input: Array[Boolean], expected: Array[Boolean]): Case = {
    import EncoderState.build0
    Case(name, EncoderState(
      t = 0, f = f, m0 = build0(f), pts = SNil(),
      itMinusOne = build0(f), btMinusOne = build0(f), mtMinusOne = build0(f), dts = SNil()
    ), pt = true, ft = true, rt = true, input, expected)
  }

  def run(c: Case): Boolean = {
    val (packet, _, _, _) = Encoder.outputVector(c.params, toSList(c.input), c.pt, c.ft, c.rt, robustnessT = 0)
    val got = toArray(packet)
    val ok = bits(got) == bits(c.expected)
    if (ok) println(s"PASS  ${c.name}")
    else {
      println(s"FAIL  ${c.name}")
      println(s"  expected (${c.expected.length} bits): ${bits(c.expected)}")
      println(s"  got      (${got.length} bits): ${bits(got)}")
    }
    ok
  }

  /** EntryPoints.readInputVectorLength gives F = 44 from the packet once COUNT(F) is complete, and nothing before. */
  def runInputVectorLength(): Boolean = {
    val beforeCount = bitsOf("10" + "0000" + "0" + "110" + "1") // RLE(X_t) = '10', V_t, d_t, q_t with RLE = '10', r_t
    val count44 = bitsOf("111" + "101010") // bluebook 5.2.2: '111', then 44 - 2 = 42 on 2 * floor(log2(42) + 1) - 6 bits
    val packet = beforeCount ++ count44 ++ Array.fill(44)(false)
    val ok = (0 to packet.length).forall { n =>
      val got = EntryPoints.readInputVectorLength(toSList(packet.take(n))).map(_._1.toInt)
      got.getOrElse(0) == (if (n < beforeCount.length + count44.length) 0 else 44)
    }
    println(s"${if (ok) "PASS" else "FAIL"}  F of a truncated packet")
    ok
  }

  /** EntryPoints.decode on the first packet of a stream (F = 44, f_t = r_t = 1, 64 bits, so no padding), followed
    * by nothing, by a byte of zeros and by a byte with a bit set: the strict rule accepts the packet alone, and
    * the rule of the yellow book test vectors (CCSDS 124.0-Y-1, section 3.3) ignores what follows. */
  def runTrailingBits(): Boolean = {
    val packet = bitsOf("10" + "0000" + "0" + "110" + "1" + "111" + "101010") ++ Array.fill(44)(false)
    val zeros = packet ++ Array.fill(8)(false)
    val junk = packet ++ bitsOf("00100000")
    def decodes(bits: Array[Boolean], yellowBook: Boolean): Boolean = {
      val start = EntryPoints.initialDecoderEntryState(stainless.lang.None[BigInt]()).get
      EntryPoints.decode(start, toSList(bits), yellowBook)._1.isDefined
    }
    val strict = decodes(packet, false) && !decodes(zeros, false) && !decodes(junk, false)
    val yellowBook = decodes(packet, true) && decodes(zeros, true) && decodes(junk, true)
    val ok = packet.length == 64 && strict && yellowBook
    println(s"${if (ok) "PASS" else "FAIL"}  trailing bits: strict rule and yellow book rule")
    ok
  }

  /** A packet sequence: F, robustness R, initial mask, per-packet input + explicit {pt,ft,rt}
    * flags, and the golden byte-padded, concatenated compressed output. */
  case class SeqCase(name: String, f: Int, robustnessT: Int, m0: Array[Boolean],
      packets: Seq[Array[Boolean]], flags: Seq[(Boolean, Boolean, Boolean)], expected: Array[Byte])

  def runSeq(c: SeqCase): Boolean = {
    import EncoderState.build0
    var params = EncoderState(
      t = 0, f = c.f, m0 = toSList(c.m0),
      pts = SNil(),
      itMinusOne = build0(c.f), btMinusOne = build0(c.f), mtMinusOne = toSList(c.m0), dts = SNil()
    )
    val out = new scala.collection.mutable.ArrayBuffer[Byte]()
    for (i <- c.packets.indices) {
      val (pt, ft, rt) = c.flags(i)
      val (packet, nextParams) = Encoder.step(params, toSList(c.packets(i)), pt, ft, rt, c.robustnessT)
      out ++= packBitsPadded(toArray(packet))
      params = nextParams
    }
    val got = out.toArray
    val ok = bytesToHex(got) == bytesToHex(c.expected)
    if (ok) println(s"PASS  ${c.name}")
    else {
      println(s"FAIL  ${c.name}")
      println(s"  expected (${c.expected.length} bytes): ${bytesToHex(c.expected)}")
      println(s"  got      (${got.length} bytes): ${bytesToHex(got)}")
    }
    ok
  }

  def loadDifferentialCases(path: String): Seq[SeqCase] = {
    val root = Json.parse(new String(Files.readAllBytes(Paths.get(path)))).asInstanceOf[Map[String, Any]]
    root("cases").asInstanceOf[List[Any]].map { raw =>
      val c = raw.asInstanceOf[Map[String, Any]]
      val f = c("F").asInstanceOf[Double].toInt
      def bitsOfHex(hex: String) = bytesToBits(hexToBytes(hex)).take(f)
      val flags = c("flags").asInstanceOf[List[Any]].map(_.asInstanceOf[Map[String, Any]]).map { fl =>
        (fl("pt").asInstanceOf[Double] != 0.0, fl("ft").asInstanceOf[Double] != 0.0, fl("rt").asInstanceOf[Double] != 0.0)
      }
      SeqCase(
        name = c("id").asInstanceOf[String],
        f = f,
        robustnessT = c("R").asInstanceOf[Double].toInt,
        m0 = bitsOfHex(c("m0").asInstanceOf[String]),
        packets = c("packets").asInstanceOf[List[Any]].map(p => bitsOfHex(p.asInstanceOf[String])),
        flags = flags,
        expected = hexToBytes(c("compressed").asInstanceOf[String])
      )
    }
  }

  def main(args: Array[String]): Unit = {
    val cases: Seq[Case] = Seq(
      t0Case(
        name = "t=0, F=8, uncompressed init",
        f = 8,
        input = bitsOf("10100011"),
        expected = bitsOf("100000011011100011010100011")
      )
    )
    val seqCases = loadDifferentialCases("src/test/res/test-vectors/differential/cases.json")

    val ok = cases.map(run) ++ seqCases.map(runSeq) :+ runInputVectorLength() :+ runTrailingBits()
    if (!ok.forall(identity)) sys.exit(1)
  }
}
