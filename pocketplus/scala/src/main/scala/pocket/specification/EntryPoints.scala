package pocket.specification

import stainless.lang.{Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*

/**
  * TRUSTED entry points: what a caller needs around the codec, none of it covered by a theorem. The
  * specification and its proofs start at Encoder.step and Decoder.step, on lists of bits, with states that
  * hold F and with their preconditions assumed. The functions here do what comes before and after: they check
  * these preconditions on values that come from outside, convert between bytes and lists of bits, and find F
  * when the decoder does not know it. They are here so that such code is next to the specification rather than
  * in each caller.
  *
  * The functions on lists are checked by Stainless like any other (termination, preconditions of the calls
  * they make, state invariants), with no postcondition. The functions on bytes are @extern: Stainless does not
  * read their bodies.
  */
object EntryPoints {

  // ------------------------------------- MAIN ENTRY POINTS -------------------------------------
  // A caller uses two functions, one per direction:
  //  - encode: checks the input vector and the parameters of the step, then calls the verified Encoder.step;
  //  - decode: finds F if needed, then calls the verified Decoder.decodePrefix (Decoder.step on an output
  //    vector that may be followed by other bits), and tracks whether the decoder is synchronised.
  // The states they work on are created by initialEncoderState and initialDecoderEntryState. On the decoder
  // side a lost packet is reported with afterLostPacket. A caller that holds bytes converts them with readField,
  // readPacket and toBytes (section BYTES AND LISTS OF BITS).

  /**
    * MAIN ENTRY POINT OF THE ENCODER. TRUSTED (no specification is proven on it). Encoder.step with its
    * preconditions checked: None, and no step, if I_t does not have F bits, R_t is not in 0..MAX_R, or f_t and
    * r_t are not both set while t <= R_t (bluebook 3.3.2 c) and d)).
    *
    * @param st encoder state, from initialEncoderState or from the previous call
    * @return (output vector o_t, state for the next call)
    */
  def encode(st: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean,
             robustnessT: BigInt): Option[(List[Boolean], EncoderState)] = {
    if it.size == st.f && 0 <= robustnessT && robustnessT <= EncDecUtils.MAX_R && (st.t > robustnessT || (ft && rt)) then
      Some(Encoder.step(st, it, pt, ft, rt, robustnessT))
    else None()
  }

  /**
    * TRUSTED (no specification is proven on it). The encoder state at t = 0 for vectors of F bits and the
    * initial mask M_0, or None if F is not in 1..MAX_F or M_0 does not have F bits.
    */
  def initialEncoderState(f: BigInt, m0: List[Boolean]): Option[EncoderState] = {
    if 1 <= f && f <= RunLengthEncDec.MAX_F && m0.size == f then {
      val b0 = EncoderState.build0(f)
      Some(EncoderState(0, f, m0, Nil[Boolean](), b0, b0, m0, Nil[List[Boolean]]()))
    } else None()
  }

  /**
    * TRUSTED. What the decoder entry point keeps between two packets.
    *
    * @param f F, or None while it is not known
    * @param st the state of the verified decoder, or None while the decoder is not synchronised with the
    *           encoder: before the first packet with f_t = r_t = 1, and from a lost or rejected packet to the
    *           next one with f_t = r_t = 1
    */
  case class DecoderEntryState(f: Option[BigInt], st: Option[DecoderState]) {
    require(f match {
      case Some(fv) => 1 <= fv && fv <= RunLengthEncDec.MAX_F && (st match {
        case Some(s) => s.f == fv
        case None() => true
      })
      case None() => st.isEmpty
    })
  }

  /**
    * TRUSTED (no specification is proven on it). The state of the decoder entry point before the first packet,
    * not synchronised. F is given if the caller knows it; None is returned if it is not in 1..MAX_F.
    */
  def initialDecoderEntryState(f: Option[BigInt]): Option[DecoderEntryState] = {
    f match {
      case None() => Some(DecoderEntryState(None[BigInt](), None[DecoderState]()))
      case Some(fv) =>
        if 1 <= fv && fv <= RunLengthEncDec.MAX_F then Some(DecoderEntryState(Some(fv), None[DecoderState]()))
        else None()
    }
  }

  /**
    * TRUSTED (no specification is proven on it). The state after a packet that was lost: the decoder is no
    * longer synchronised. Decoding the next packets from the old state could give wrong inputs without any error.
    */
  def afterLostPacket(s: DecoderEntryState): DecoderEntryState = DecoderEntryState(s.f, None[DecoderState]())

  /**
    * MAIN ENTRY POINT OF THE DECODER. TRUSTED (no specification is proven on it). Decodes the next packet of a
    * stream.
    *  - Synchronised: the output vector is decoded with the verified Decoder.decodePrefix, which is Decoder.step
    *    on an output vector followed by other bits (theoremDecodePrefixEquivalent). The bits after the output
    *    vector are ignored, as the yellow book asks. A packet that does not decode is rejected and the decoder
    *    is no longer synchronised.
    *  - Not synchronised: only a packet with f_t = r_t = 1 is decoded (decodeDiscoverF), and only if its F is
    *    the known one when F is known. It gives F if F was not known. Any other packet is rejected; if it is cut
    *    inside I_t and F is not known, it still gives F (inputVectorLengthOfTruncated).
    *
    * @param s state, from initialDecoderEntryState, afterLostPacket or the previous call
    * @param bits the bits received for the packet: the output vector o_t, followed by any bits
    * @return (I_t, or None if the packet is rejected; state for the next call)
    */
  def decode(s: DecoderEntryState, bits: List[Boolean]): (Option[List[Boolean]], DecoderEntryState) = {
    s.st match {
      case Some(st) =>
        Decoder.decodePrefix(st, bits) match {
          case Some((it, next, _)) => (Some[List[Boolean]](it), DecoderEntryState(s.f, Some(next)))
          case None() => (None[List[Boolean]](), afterLostPacket(s))
        }
      case None() =>
        decodeDiscoverF(bits) match {
          case Some((it, next, _)) if s.f.isEmpty || s.f == Some(next.f) =>
            (Some[List[Boolean]](it), DecoderEntryState(Some(next.f), Some(next)))
          case _ =>
            val f: Option[BigInt] =
              if s.f.isEmpty then
                inputVectorLengthOfTruncated(bits) match {
                  case Some(fv) if 1 <= fv && fv <= RunLengthEncDec.MAX_F => Some(fv)
                  case _ => None[BigInt]()
                }
              else s.f
            (None[List[Boolean]](), DecoderEntryState(f, None[DecoderState]()))
        }
    }
  }

  // ------------------------------------- BYTES AND LISTS OF BITS -------------------------------------

  /**
    * TRUSTED, @extern. Reads the initial mask M_0 or an input vector I_t from bytes. They occupy exactly
    * ceil(F / 8) bytes, most significant bit first, and the unused low bits of the last byte are padding,
    * which must be zero: it is checked before being discarded.
    *
    * @return the F bits, or None if F is not in 1..MAX_F, the number of bytes is not ceil(F / 8), or a padding
    *         bit is set
    */
  @extern
  def readField(bytes: Array[Byte], f: Long): Option[List[Boolean]] = {
    if (f < 1 || f > RunLengthEncDec.MAX_F.toLong || bytes.length != (f + 7) / 8) None()
    else {
      val padding = 8 * bytes.length - f.toInt
      val paddingMask = (1 << padding) - 1
      if ((bytes.last & paddingMask) != 0) None()
      else Some(toBits(bytes, f))
    }
  }

  /** The largest size in bits of an output vector o_t: 9.5 * F + 44 for F = MAX_F (green book table 5-1). */
  val MAX_PACKET_BITS: BigInt = 622627

  /**
    * TRUSTED, @extern. Reads an output vector o_t from the bytes received for it, most significant bit first,
    * given the length in bits that was received with it. The bits after this length are ignored.
    *
    * @return the bits, or None if the length is not in 1..MAX_PACKET_BITS or there are fewer bytes than it
    *         needs. The decoding of a stream then stops (yellow book).
    */
  @extern
  def readPacket(bytes: Array[Byte], declaredBits: Long): Option[List[Boolean]] = {
    if (declaredBits < 1 || declaredBits > MAX_PACKET_BITS.toLong || declaredBits > bytes.length * 8L) None()
    else Some(toBits(bytes, declaredBits))
  }

  /** TRUSTED, @extern. The first n bits of the bytes, most significant bit first. */
  @extern
  def toBits(bytes: Array[Byte], n: Long): List[Boolean] = {
    require(0 <= n && n <= bytes.length * 8L)
    var l: List[Boolean] = Nil()
    var i = n - 1
    while (i >= 0) {
      l = Cons(((bytes((i >> 3).toInt) >> (7 - (i & 7).toInt)) & 1) == 1, l)
      i -= 1
    }
    l
  }

  /**
    * TRUSTED, @extern. Packs bits into bytes, most significant bit first, with zeros as padding in the last
    * byte.
    *
    * @return (the bytes, the number of bits)
    */
  @extern
  def toBytes(bits: List[Boolean]): (Array[Byte], Long) = {
    val out = scala.collection.mutable.ArrayBuffer.empty[Byte]
    var cur = 0
    var n = 0L
    var l = bits
    while (!l.isEmpty) {
      if (l.head) cur |= 0x80 >> (n & 7).toInt
      n += 1
      if ((n & 7) == 0) { out += cur.toByte; cur = 0 }
      l = l.tail
    }
    if ((n & 7) != 0) out += cur.toByte
    (out.toArray, n)
  }

  // ------------------------------------- DECODING WITHOUT KNOWING F -------------------------------------

  /**
    * TRUSTED (no specification is proven on it). Decodes an output vector without knowing F: reads F from the
    * vector (readInputVectorLength), creates a decoder state for this F and decodes the vector with
    * Decoder.decodePrefix. As decodePrefix, it accepts bits after the output vector and returns them: the yellow
    * book asks to ignore what follows the bits needed to decode a packet.
    *
    * Only an output vector with f_t = 1 and r_t = 1 is accepted, since it carries F, the whole mask M_t and the
    * whole input I_t: the result does not depend on the made-up content of the created state (I_{t-1} and
    * M_{t-1} all zero). The created state has t = 0 whatever the real time step of the vector is; the decoder
    * does not read t.
    *
    * @param bits the output vector o_t, followed by any bits
    * @return (I_t, state for the next step, bits after o_t), or None if o_t does not give F or does not decode
    */
  def decodeDiscoverF(bits: List[Boolean]): Option[(List[Boolean], DecoderState, List[Boolean])] = {
    readInputVectorLength(bits) match {
      case Some((f, true, _)) =>
        Decoder.decodePrefix(DecoderState(0, f, EncoderState.build0(f), EncoderState.build0(f)), bits)
      case _ => None()
    }: Option[(List[Boolean], DecoderState, List[Boolean])]
  }

  /**
    * TRUSTED (no specification is proven on it). F as given by an output vector that cannot be decoded because
    * it is cut inside I_t: it has r_t = 1 and COUNT(F), and fewer than F bits after it. The yellow book asks to
    * take this F into account when F is not known yet, although the vector itself is rejected.
    *
    * @param bits the bits received for an output vector
    * @return F, or None if the vector does not give F or is not cut inside I_t (then decodeDiscoverF applies)
    */
  def inputVectorLengthOfTruncated(bits: List[Boolean]): Option[BigInt] = {
    readInputVectorLength(bits) match {
      case Some((f, _, afterCount)) if afterCount.size < f => Some(f)
      case _ => None()
    }: Option[BigInt]
  }

  /**
    * TRUSTED (no specification is proven on it). Reads F from an output vector without knowing it. F is only
    * present when r_t = 1, as COUNT(F) at the start of u_t (bluebook section 5.3.3.3). The fields before it
    * can be skipped without F: RLE(<X_t>) ends with its terminator, V_t has 4 bits, k_t has one bit per code of
    * RLE(<X_t>), and the mask of q_t is again an RLE.
    *
    * @param ot an output vector o_t, possibly followed by other bits
    * @return (F, f_t, bits after COUNT(F)), or None if o_t has r_t = 0 (then d_t = 1, or the flag of u_t is 0),
    *         is not well formed up to COUNT(F), or has an RLE (of <X_t> or of the mask) that encodes a vector
    *         of more than F bits
    */
  def readInputVectorLength(ot: List[Boolean]): Option[(BigInt, Boolean, List[Boolean])] = {
    skipRunLengthEncodedBlock(ot) match {
      case None() => None()
      case Some((xtOnes, xtSpan, afterXt)) =>
        if afterXt.size < 4 then None()
        else {
          val (vtBits, afterVt) = afterXt.splitAtIndex(4)
          val vt: BigInt = RunLengthEncDec.decodeNBits(vtBits)
          val hasEt: Boolean = vt != 0 && xtOnes != 0
          if hasEt && afterVt.isEmpty then None()
          else {
            val et: Boolean = hasEt && afterVt.head
            val afterEt: List[Boolean] = if hasEt then afterVt.tail else afterVt
            val ktCtSize: BigInt = if et then xtOnes + 1 else 0 // k_t and c_t are present when e_t = 1
            // After k_t and c_t come d_t and, when d_t = 0, the flag f_t. With d_t = 1, f_t = r_t = 0 and
            // u_t has no COUNT(F).
            afterEt.drop(ktCtSize) match {
              case Cons(false, Cons(ft, afterFt)) =>
                // (size of the vector that the RLE of the mask encodes, bits after q_t)
                val afterQt: Option[(BigInt, List[Boolean])] =
                  if ft then
                    skipRunLengthEncodedBlock(afterFt) match {
                      case Some((_, maskSpan, rest)) => Some((maskSpan, rest))
                      case None() => None()
                    }
                  else Some((BigInt(0), afterFt))
                afterQt match {
                  case Some((maskSpan, Cons(true, countAndRest))) if !countAndRest.isEmpty => // r_t = 1
                    // countDecodePrefix decodes the bits that are there: check first that none is missing
                    if RunLengthEncDec.countDecodeSize(countAndRest) > countAndRest.size then None()
                    else {
                      val (count, afterCount) = RunLengthEncDec.countDecodePrefix(countAndRest)
                      if 1 <= count && count <= RunLengthEncDec.MAX_F && xtSpan <= count && maskSpan <= count then
                        Some((count, ft, afterCount))
                      else None()
                    }
                  case _ => None()
                }
              case _ => None()
            }
          }
        }
    }
  }

  /**
    * TRUSTED (no specification is proven on it). Skips an RLE code (bluebook section 5.2.3) without knowing
    * the size of the vector it encodes: COUNT codes up to the terminator '10'.
    *
    * @return (number of COUNT codes, which is the number of ones of the encoded vector; sum of the counts,
    *         which is the position of its last one, so the smallest size the vector can have; bits after the
    *         terminator), or None if a COUNT code is invalid or the terminator is missing
    */
  def skipRunLengthEncodedBlock(l: List[Boolean]): Option[(BigInt, BigInt, List[Boolean])] = {
    decreases(l.size)
    l match {
      case Nil() => None()
      case Cons(true, Cons(false, rest)) => Some((BigInt(0), BigInt(0), rest))
      case _ =>
        val (count, rest) = RunLengthEncDec.countDecodePrefix(l)
        if count <= 0 then None()
        else
          skipRunLengthEncodedBlock(rest) match {
            case Some((ones, span, afterTerminator)) => Some((ones + 1, span + count, afterTerminator))
            case None() => None()
          }
    }
  }
}
