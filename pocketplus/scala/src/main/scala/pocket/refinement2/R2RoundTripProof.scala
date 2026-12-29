package pocket.refinement2

import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.ListLemmas
import pocket.PocketImperative.{Layout, lemmaNextBit, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.imperative.RunLengthEncDecMut.prefix
import pocket.refinement1.{R1Decoder, R1DecoderState, R1DecoderStateWithLoss, R1Encoder, R1EncoderProof, R1EncoderState, R1RoundTripProof}
import pocket.specification.BitVectors.min
import pocket.specification.{Encoder, EncoderState, RobustnessProof}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, LArray, List, Nil}
import stainless.lang.{BigInt, None, Option, Some, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.math.Unsigned.{UInt, toUInt}
import stainless.proof.check

/** The round trip of the mutable codecs over a whole stream, with lost packets.
  *
  * `send` and `receive` are the programs that an application writes around the entry points of R2Encoder and R2Decoder.
  * Between them, a packet is the list of its bits. `send` refines R1Encoder.encodeTrace and `receive` refines
  * R1Decoder.decodeTraceWithLoss, for any packets, so the theorems of R1RoundTripProof apply to them. The two
  * `roundTrip` programs put them together: their contracts are the round-trip theorems.
  *
  * These programs are only verified. They are not translated to C, so they can allocate. */
object R2RoundTripProof {
  /** The largest bit array that the programs below allocate. */
  private val MaxBits: Int = 622627 // Layout.maxOutputBits(Layout.MaxF)

  // ---------------------------------------------------------------------------------------------
  // Between lists and bit arrays
  // ---------------------------------------------------------------------------------------------

  /** The bits of a from i to n. */
  private def read(a: BitArray, i: Int, n: Int): List[Boolean] = {
    StaticChecks.require(a.valid)
    require(0 <= i && i <= n && n <= a.size)
    requireWitness(read(bits(8), 0, 8))
    decreases(n - i)
    ghostExpr {
      lemmaWidth(a, a.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, n)
      Utils.compareIntPreservedByToBigInt(n, a.size)
      if i < n then lemmaNextBit(a, i)
    }
    if i >= n then Nil[Boolean]()
    else Cons(a(i), read(a, i + 1, n))
  }.ensuring(res => res == a.toList.drop(BigInt(i)).take(BigInt(n) - BigInt(i)))

  /** All the bits of a. */
  private def readAll(a: BitArray): List[Boolean] = {
    StaticChecks.require(a.valid)
    requireWitness(readAll(bits(8)))
    ghostExpr {
      lemmaWidth(a, a.size)
      ListLemmas.lemmaTakeAtLeastSize(a.toList, a.toList.size)
      check(a.toList.drop(BigInt(0)) == a.toList)
    }
    read(a, 0, a.size)
  }.ensuring(res => res == a.toList)

  /** Write xs into a from bit i onwards. */
  private def write(a: BitArray, i: Int, xs: List[Boolean]): Unit = {
    StaticChecks.require(a.valid && 0 <= i && BigInt(i) + xs.size <= a.toList.size)
    requireWitness(write(bits(8), 0, List(true)))
    decreases(xs)
    ghostExpr {
      lemmaWidth(a, a.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, a.size)
    }
    xs match {
      case Nil() => ghostExpr(ListLemmas.lemmaOverwriteEmpty(a.toList, BigInt(i)))
      case Cons(x, tail) =>
        ghostExpr {
          Utils.compareIntPreservedByToBigInt(i, Int.MaxValue)
          Utils.additionIntPreservedByToBigInt(i, 1)
          ListLemmas.lemmaOverwriteStep(a.toList, BigInt(i), x, tail)
        }
        a(i) = x
        write(a, i + 1, tail)
    }
  }.ensuring(_ => a.valid && a.size == old(a).size && a.toList == ListLemmas.overwrite(old(a).toList, BigInt(i), xs))

  /** A new bit array with the bits xs. */
  private def bitArray(xs: List[Boolean]): BitArray = {
    StaticChecks.require(xs.size <= BigInt(MaxBits))
    val n = xs.size.toInt
    ghostExpr {
      Utils.lemmaConversionBackForth(xs.size)
      Utils.compareIntPreservedByToBigInt(n, 0)
      Utils.compareIntPreservedByToBigInt(n, MaxBits)
    }
    val res = zeros(n)
    ghostExpr {
      lemmaWidth(res, n)
      ListLemmas.lemmaOverwriteAll(res.toList, xs)
    }
    write(res, 0, xs)
    res
  }.ensuring(res => res.valid && res.toList == xs && BigInt(res.size) == xs.size)

  private def zeros(n: Int): BitArray = {
    require(0 <= n && n <= MaxBits)
    BitArray(LArray[UInt]((n + BitArray.BitMask) >>> BitArray.WordShift, 0.toUInt), n)
  }.ensuring(res => res.valid && res.size == n)

  // ---------------------------------------------------------------------------------------------
  // The two sides of a stream
  // ---------------------------------------------------------------------------------------------

  /** Every packet fits in a buffer of n bits. */
  @pure
  def fit(packets: List[List[Boolean]], n: BigInt): Boolean = {
    decreases(packets)
    packets match {
      case Nil() => true
      case Cons(packet, tail) => packet.size <= n && fit(tail, n)
    }
  }

  @pure
  def receivedFit(received: List[Option[List[Boolean]]], n: BigInt): Boolean = {
    decreases(received)
    received match {
      case Nil() => true
      case Cons(Some(packet), tail) => packet.size <= n && receivedFit(tail, n)
      case Cons(None(), tail) => receivedFit(tail, n)
    }
  }

  /** Encode the vector of one time step. The result is None if the packet does not fit in `buffer`. */
  private def sendOne(st: R2EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, r: BigInt,
                      buffer: BitArray): Option[List[Boolean]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits)
    StaticChecks.require(it.size == BigInt(st.f) && 0 <= r && r <= Layout.MaxR && (BigInt(st.t) > r || (ft && rt)))
    requireWitness(sendOne(R2EncoderState.witness(), bits(8).toList, false, true, true, 0, bits(128)))
    @ghost val before = R2EncoderState.r1View(st)
    val robustnessT = r.toInt
    ghostExpr {
      st.lemmaInvariant()
      Utils.compareIntPreservedByToBigInt(st.f, Layout.MaxF)
      Utils.lemmaConversionBackForth(r)
      Utils.compareIntPreservedByToBigInt(robustnessT, 0)
      Utils.compareIntPreservedByToBigInt(robustnessT, Layout.MaxR)
      Utils.compareIntPreservedByToBigInt(st.t, robustnessT)
    }
    val input = bitArray(it)
    ghostExpr(Utils.compareIntPreservedByToBigInt(input.size, st.f))
    @ghost val (packet, next) = R1Encoder.step(before, it, pt, ft, rt, r)
    ghostExpr(check(input.toList == it && BigInt(robustnessT) == r))
    val n = R2Encoder.encodeStep(st, input, pt, ft, rt, robustnessT, buffer)
    if n < 0 then {
      ghostExpr(check(packet.size > BigInt(buffer.size)))
      None[List[Boolean]]()
    } else {
      ghostExpr {
        check(prefix(buffer, n) == packet && R2EncoderState.r1View(st) == next)
        unfold(prefix(buffer, n))
        Utils.compareIntPreservedByToBigInt(n, buffer.size)
      }
      val sent = read(buffer, 0, n)
      ghostExpr {
        check(buffer.toList.drop(BigInt(0)) == buffer.toList)
        check(sent == packet)
        check(packet.size == BigInt(n))
      }
      Some(sent)
    }
  }.ensuring(res => {
    val (packet, next) = R1Encoder.step(R2EncoderState.r1View(old(st)), it, pt, ft, rt, r)
    buffer.valid && buffer.size == old(buffer).size && (res match {
      case Some(sent) => sent == packet && packet.size <= BigInt(buffer.size) && R2EncoderState.r1View(st) == next
      case None() => packet.size > BigInt(buffer.size)
    })
  })

  /** Encode the vectors one after the other, with the flags and the robustness level of each step.
    * The result is None if some packet does not fit in `buffer`. */
  def send(st: R2EncoderState, inputs: List[List[Boolean]], pt: List[Boolean], ft: List[Boolean], rt: List[Boolean],
           rs: List[BigInt], buffer: BitArray): Option[List[List[Boolean]]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits)
    StaticChecks.require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    StaticChecks.require({
      val s = R2EncoderState.r1View(st)
      inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs)
    })
    requireWitness(send(R2EncoderState.witness(), Nil(), Nil(), Nil(), Nil(), Nil(), bits(128)))
    decreases(inputs)
    @ghost val before = R2EncoderState.r1View(st)
    @ghost val room = BigInt(buffer.size)
    @ghost val trace = R1Encoder.encodeTrace(before, inputs, pt, ft, rt, rs)
    inputs match {
      case Nil() => Some(List[List[Boolean]]())
      case Cons(it, tail) =>
        ghostExpr(check(!pt.isEmpty && !ft.isEmpty && !rt.isEmpty && !rs.isEmpty))
        sendOne(st, it, pt.head, ft.head, rt.head, rs.head, buffer) match {
          case Some(packet) =>
            @ghost val next = R2EncoderState.r1View(st)
            ghostExpr {
              check((packet, next) == R1Encoder.step(before, it, pt.head, ft.head, rt.head, rs.head))
              check(next.t == min(before.t + 1, 16))
              R1EncoderProof.lemmaClockSaturationPreservesTraceValidity(before.t + 1, next.t, ft.tail, rt.tail, rs.tail)
            }
            val rest = send(st, tail, pt.tail, ft.tail, rt.tail, rs.tail, buffer)
            ghostExpr {
              val (packets, last) = R1Encoder.encodeTrace(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
              check(trace == (Cons(packet, packets), last))
              check(fit(trace._1, room) == fit(packets, room))
              check(rest.isDefined == fit(trace._1, room))
              check(rest match {
                case Some(ps) => Cons(packet, ps) == trace._1 && R2EncoderState.r1View(st) == trace._2
                case None() => true
              })
            }
            rest match {
              case Some(packets) => Some(Cons(packet, packets))
              case None() => None[List[List[Boolean]]]()
            }
          case None() =>
            ghostExpr {
              val (first, _) = R1Encoder.step(before, it, pt.head, ft.head, rt.head, rs.head)
              check(trace._1.head == first)
              check(!fit(trace._1, room))
            }
            None[List[List[Boolean]]]()
        }
    }
  }.ensuring(res => {
    val (packets, last) = R1Encoder.encodeTrace(R2EncoderState.r1View(old(st)), inputs, pt, ft, rt, rs)
    buffer.valid && buffer.size == old(buffer).size &&
      res.isDefined == fit(packets, BigInt(old(buffer).size)) &&
      (res match {
        case Some(sent) => sent == packets && R2EncoderState.r1View(st) == last
        case None() => true
      })
  })

  /** For the decoder, a rejected packet that is given up is a lost one. */
  @ghost @opaque @inlineOnce
  private def lemmaRejectedIsLost(s: R1DecoderStateWithLoss, packet: List[Boolean]): Unit = {
    require(R1Decoder.stepWithLoss(s, Some(packet), true)._1.isEmpty)
    requireWitness(lemmaRejectedIsLost(R1DecoderStateWithLoss(R1DecoderState(1, List(false), List(false)), 0), Nil()))
  }.ensuring(_ => R1Decoder.stepWithLoss(s, Some(packet), true) == R1Decoder.stepWithLoss(s, None[List[Boolean]](), true))

  /** Decode the packet of one time step, or None if it is lost. A rejected packet is given up. */
  private def receiveOne(st: R2DecoderState, received: Option[List[Boolean]], out: BitArray): Option[List[Boolean]] = {
    StaticChecks.require(out.valid && out.size == st.f && receivedFit(List(received), BigInt(MaxBits)))
    requireWitness(receiveOne(R2DecoderState.witness(), None(), bits(8)))
    @ghost val before = R2DecoderState.r1View(st)
    received match {
      case Some(sent) =>
        val packet = bitArray(sent)
        ghostExpr(check(R2DecoderState.r1View(st) == before && packet.toList == sent))
        val n = R2Decoder.decodeStep(st, packet, out)
        ghostExpr(check(packet.toList == sent))
        if n >= 0 then {
          val it = readAll(out)
          ghostExpr {
            val (decoded, next) = R1Decoder.stepWithLoss(before, Some(sent), true)
            check(decoded == Some(out.toList))
            check(R2DecoderState.r1View(st) == next)
          }
          Some(it)
        } else {
          ghostExpr {
            check(R1Decoder.stepWithLoss(before, Some(sent), true)._1.isEmpty && R2DecoderState.r1View(st) == before)
            lemmaRejectedIsLost(before, sent)
          }
          R2Decoder.packetLost(st)
          None[List[Boolean]]()
        }
      case None() =>
        R2Decoder.packetLost(st)
        None[List[Boolean]]()
    }
  }.ensuring(res => out.valid && out.size == old(out).size && st.f == old(st).f &&
    (res, R2DecoderState.r1View(st)) == R1Decoder.stepWithLoss(R2DecoderState.r1View(old(st)), received, true))

  /** Decode the packets one after the other, with None for each one that is lost. */
  def receive(st: R2DecoderState, received: List[Option[List[Boolean]]], out: BitArray): List[Option[List[Boolean]]] = {
    StaticChecks.require(out.valid && out.size == st.f && receivedFit(received, BigInt(MaxBits)))
    requireWitness(receive(R2DecoderState.witness(), Nil(), bits(8)))
    decreases(received)
    received match {
      case Nil() => List[Option[List[Boolean]]]()
      case Cons(packet, tail) =>
        val it = receiveOne(st, packet, out)
        val rest = receive(st, tail, out)
        Cons(it, rest)
    }
  }.ensuring(res => out.valid && out.size == old(out).size && st.f == old(st).f &&
    (res, R2DecoderState.r1View(st)) == R1Decoder.decodeTraceWithLoss(R2DecoderState.r1View(old(st)), received, true))

  // ---------------------------------------------------------------------------------------------
  // The round trips
  // ---------------------------------------------------------------------------------------------

  /** What arrives when the packets marked in `lost` do not. */
  @pure
  def lose(packets: List[List[Boolean]], lost: List[Boolean]): List[Option[List[Boolean]]] = {
    StaticChecks.require(packets.size == lost.size)
    decreases(packets)
    packets match {
      case Nil() => List[Option[List[Boolean]]]()
      case Cons(packet, tail) =>
        Cons(if lost.head then None[List[Boolean]]() else Some[List[Boolean]](packet), lose(tail, lost.tail))
    }
  }.ensuring(res => res.size == packets.size)

  @ghost @opaque @inlineOnce
  private def lemmaLoseFits(packets: List[List[Boolean]], lost: List[Boolean], n: BigInt, m: BigInt): Unit = {
    require(packets.size == lost.size && fit(packets, n) && n <= m)
    decreases(packets)
    packets match {
      case Nil() => ()
      case Cons(_, tail) => lemmaLoseFits(tail, lost.tail, n, m)
    }
  }.ensuring(_ => receivedFit(lose(packets, lost), m))

  /** RobustnessProof.decodedExceptLost says that the decoder returns the inputs, without those that are lost. */
  @ghost @opaque @inlineOnce
  private def lemmaDecodedExceptLost(inputs: List[List[Boolean]], packets: List[List[Boolean]], lost: List[Boolean],
                                     decoded: List[Option[List[Boolean]]]): Unit = {
    require(inputs.size == lost.size && packets.size == lost.size)
    require(RobustnessProof.decodedExceptLost(inputs, lose(packets, lost), decoded))
    decreases(inputs)
    (inputs, packets, decoded) match {
      case (Cons(_, inputTail), Cons(_, packetTail), Cons(_, decodedTail)) =>
        lemmaDecodedExceptLost(inputTail, packetTail, lost.tail, decodedTail)
      case _ => ()
    }
  }.ensuring(_ => decoded == lose(inputs, lost))

  /** The hypotheses on the parameters of a stream that starts in state s (blue book 3.3.2). */
  @ghost @pure
  def validParameters(s: EncoderState, inputs: List[List[Boolean]], pt: List[Boolean], ft: List[Boolean],
                      rt: List[Boolean], rs: List[BigInt]): Boolean =
    inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size &&
      inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs)

  /** The hypothesis on the losses: at most R_t vectors in a row before a packet that is received, or a synchronising
    * packet (RobustnessProof.validTraceWithLoss). */
  @ghost @pure
  def validLosses(s: EncoderState, inputs: List[List[Boolean]], lost: List[Boolean], pt: List[Boolean], ft: List[Boolean],
                  rt: List[Boolean], rs: List[BigInt]): Boolean = {
    require(validParameters(s, inputs, pt, ft, rt, rs) && lost.size == inputs.size)
    val packets = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1
    RobustnessProof.validTraceWithLoss(s, inputs, packets, lose(packets, lost), pt, ft, rt, rs)
  }

  /** The state of the specification at the start of a stream (EntryPoints.encodeStream). */
  @ghost @pure
  def start(m0: List[Boolean]): EncoderState = {
    require(1 <= m0.size && m0.size <= Layout.MaxF)
    val b0 = EncoderState.build0(m0.size)
    EncoderState(0, m0.size, m0, Nil[Boolean](), b0, b0, m0, Nil[List[Boolean]]())
  }

  /** The round trip between synchronised states, with losses. The encoder is in the state that `s` compacts to, at any
    * time step, and the decoder has the same I and M. If every packet fits in `buffer`, the decoder returns the inputs,
    * without those whose packet is lost, and is synchronised again at the end. */
  def roundTrip(@ghost s: EncoderState, encoder: R2EncoderState, decoder: R2DecoderState, inputs: List[List[Boolean]],
                lost: List[Boolean], pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt],
                buffer: BitArray, out: BitArray): Option[List[Option[List[Boolean]]]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits && out.valid && out.size == decoder.f)
    StaticChecks.require(R2EncoderState.r1View(encoder) == R1EncoderState.compact(s))
    StaticChecks.require(R2DecoderState.r1View(decoder) == R1DecoderStateWithLoss(R1DecoderState.decoderView(R1EncoderState.compact(s)), 0))
    StaticChecks.require(validParameters(s, inputs, pt, ft, rt, rs) && lost.size == inputs.size && validLosses(s, inputs, lost, pt, ft, rt, rs))
    requireWitness(roundTrip(start(witnessMask().toList), witnessEncoder(), witnessDecoder(), Nil(), Nil(), Nil(), Nil(), Nil(), Nil(), bits(128), bits(8)))
    ghostExpr {
      R1EncoderProof.lemmaClockSaturationPreservesTraceValidity(s.t, R1EncoderState.compact(s).t, ft, rt, rs)
      R1EncoderProof.lemmaR1EncodeTraceEquivalent(s, inputs, pt, ft, rt, rs)
    }
    @ghost val trace = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1
    ghostExpr(R1RoundTripProof.traceRoundTripWithLossesTheorem(s, inputs, lose(trace, lost), pt, ft, rt, rs))
    exchange(encoder, decoder, inputs, lost, pt, ft, rt, rs, buffer, out) match {
      case Some(decoded) =>
        ghostExpr(lemmaDecodedExceptLost(inputs, trace, lost, decoded))
        Some(decoded)
      case None() => None[List[Option[List[Boolean]]]]()
    }
  }.ensuring(res => {
    val packets = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1
    res.isDefined == fit(packets, BigInt(old(buffer).size)) && (res match {
      case Some(decoded) => decoded == lose(inputs, lost) &&
        R2DecoderState.r1View(decoder) == R1DecoderStateWithLoss(R1DecoderState.decoderView(R2EncoderState.r1View(encoder)), 0)
      case None() => true
    })
  })

  /** The full round trip of a stream, with losses. Both states are initialised, and the decoder does not know the initial
    * mask `m0`. If every packet fits in `buffer`, the decoder returns the inputs, without those whose packet is lost, also
    * when the first ones are, and is synchronised at the end. */
  def roundTripFromStart(encoder: R2EncoderState, decoder: R2DecoderState, m0: BitArray, inputs: List[List[Boolean]],
                         lost: List[Boolean], pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt],
                         buffer: BitArray, out: BitArray): Option[List[Option[List[Boolean]]]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits && out.valid && out.size == decoder.f)
    StaticChecks.require(m0.valid && m0.size == encoder.f && decoder.f == encoder.f && !inputs.isEmpty)
    StaticChecks.require({
      encoder.lemmaInvariant()
      lemmaWidth(m0, encoder.f)
      Utils.compareIntPreservedByToBigInt(encoder.f, 1)
      Utils.compareIntPreservedByToBigInt(encoder.f, Layout.MaxF)
      val s = start(m0.toList)
      validParameters(s, inputs, pt, ft, rt, rs) && lost.size == inputs.size && validLosses(s, inputs, lost, pt, ft, rt, rs)
    })
    requireWitness({
      val m0 = witnessMask()
      val inputs = List(List.fill(BigInt(8))(false))
      val ones = List(true)
      @ghost val u = lemmaNoLoss(start(m0.toList), inputs, ones, ones, ones, List(BigInt(0)))
      roundTripFromStart(witnessEncoder(), witnessDecoder(), m0, inputs, noLoss(inputs), ones, ones, ones, List(BigInt(0)), bits(128), bits(8))
    })
    @ghost val s = start(m0.toList)
    R2Encoder.encoderInit(encoder, m0)
    R2Decoder.decoderInit(decoder)
    @ghost val trace = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1
    ghostExpr {
      check(R2EncoderState.r1View(encoder) == R1EncoderState.compact(s))
      R1EncoderProof.lemmaClockSaturationPreservesTraceValidity(s.t, R1EncoderState.compact(s).t, ft, rt, rs)
      R1EncoderProof.lemmaR1EncodeTraceEquivalent(s, inputs, pt, ft, rt, rs)
      R1RoundTripProof.streamRoundTripTheorem(s, R2DecoderState.r1View(decoder).st, inputs, lose(trace, lost), pt, ft, rt, rs)
    }
    exchange(encoder, decoder, inputs, lost, pt, ft, rt, rs, buffer, out) match {
      case Some(decoded) =>
        ghostExpr(lemmaDecodedExceptLost(inputs, trace, lost, decoded))
        Some(decoded)
      case None() => None[List[Option[List[Boolean]]]]()
    }
  }.ensuring(res => {
    val packets = Encoder.encodeTrace(start(old(m0).toList), inputs, pt, ft, rt, rs)._1
    res.isDefined == fit(packets, BigInt(old(buffer).size)) && (res match {
      case Some(decoded) => decoded == lose(inputs, lost) &&
        R2DecoderState.r1View(decoder) == R1DecoderStateWithLoss(R1DecoderState.decoderView(R2EncoderState.r1View(encoder)), 0)
      case None() => true
    })
  })

  /** Encode everything, lose some packets, and decode what is left. */
  private def exchange(encoder: R2EncoderState, decoder: R2DecoderState, inputs: List[List[Boolean]], lost: List[Boolean],
                       pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt],
                       buffer: BitArray, out: BitArray): Option[List[Option[List[Boolean]]]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits && out.valid && out.size == decoder.f && lost.size == inputs.size)
    StaticChecks.require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    StaticChecks.require({
      val s = R2EncoderState.r1View(encoder)
      inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs)
    })
    requireWitness(exchange(R2EncoderState.witness(), R2DecoderState.witness(), Nil(), Nil(), Nil(), Nil(), Nil(), Nil(), bits(128), bits(8)))
    ghostExpr {
      Utils.compareIntPreservedByToBigInt(buffer.size, MaxBits)
      lemmaTraceSize(R2EncoderState.r1View(encoder), inputs, pt, ft, rt, rs)
    }
    @ghost val room = BigInt(buffer.size)
    @ghost val trace = R1Encoder.encodeTrace(R2EncoderState.r1View(encoder), inputs, pt, ft, rt, rs)
    @ghost val before = R2DecoderState.r1View(decoder)
    val sent = send(encoder, inputs, pt, ft, rt, rs, buffer)
    ghostExpr(check(sent.isDefined == fit(trace._1, room) && trace._1.size == lost.size))
    sent match {
      case Some(packets) =>
        ghostExpr {
          check(packets == trace._1 && fit(packets, room))
          check(R2EncoderState.r1View(encoder) == trace._2)
          lemmaLoseFits(packets, lost, room, BigInt(MaxBits))
          check(R2DecoderState.r1View(decoder) == before)
        }
        val decoded = receive(decoder, lose(packets, lost), out)
        ghostExpr {
          check((decoded, R2DecoderState.r1View(decoder)) == R1Decoder.decodeTraceWithLoss(before, lose(trace._1, lost), true))
          check(R2EncoderState.r1View(encoder) == trace._2)
        }
        Some(decoded)
      case None() => None[List[Option[List[Boolean]]]]()
    }
  }.ensuring(res => {
    val (packets, last) = R1Encoder.encodeTrace(R2EncoderState.r1View(old(encoder)), inputs, pt, ft, rt, rs)
    packets.size == lost.size && res.isDefined == fit(packets, BigInt(old(buffer).size)) && (res match {
      case Some(decoded) => R2EncoderState.r1View(encoder) == last &&
        (decoded, R2DecoderState.r1View(decoder)) ==
          R1Decoder.decodeTraceWithLoss(R2DecoderState.r1View(old(decoder)), lose(packets, lost), true)
      case None() => true
    })
  })

  @ghost @opaque @inlineOnce
  private def lemmaTraceSize(s: R1EncoderState, inputs: List[List[Boolean]], pt: List[Boolean], ft: List[Boolean],
                             rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    decreases(inputs)
    inputs match {
      case Nil() => ()
      case Cons(it, tail) =>
        val (_, next) = R1Encoder.step(s, it, pt.head, ft.head, rt.head, rs.head)
        R1EncoderProof.lemmaClockSaturationPreservesTraceValidity(s.t + 1, next.t, ft.tail, rt.tail, rs.tail)
        lemmaTraceSize(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
    }
  }.ensuring(_ => R1Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1.size == inputs.size)

  /** No packet is lost. */
  @pure
  def noLoss(inputs: List[List[Boolean]]): List[Boolean] = {
    decreases(inputs)
    inputs match {
      case Nil() => List[Boolean]()
      case Cons(_, tail) => Cons(false, noLoss(tail))
    }
  }.ensuring(res => res.size == inputs.size)

  /** Without losses, only the parameters have to be valid, and `lose` changes nothing. */
  @ghost @opaque @inlineOnce
  def lemmaNoLoss(s: EncoderState, inputs: List[List[Boolean]], pt: List[Boolean], ft: List[Boolean], rt: List[Boolean],
                  rs: List[BigInt]): Unit = {
    require(validParameters(s, inputs, pt, ft, rt, rs))
    decreases(inputs)
    inputs match {
      case Nil() => ()
      case Cons(it, tail) =>
        val (_, next) = Encoder.step(s, it, pt.head, ft.head, rt.head, rs.head)
        lemmaNoLoss(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
    }
  }.ensuring(_ => validLosses(s, inputs, noLoss(inputs), pt, ft, rt, rs) &&
    lose(inputs, noLoss(inputs)) == inputs.map(it => Some[List[Boolean]](it): Option[List[Boolean]]))

  /** The full round trip without losses: the decoder returns the inputs. The only hypotheses are the sizes and the rules
    * on the flags and R_t (blue book 3.3.2). */
  def roundTripWithoutLoss(encoder: R2EncoderState, decoder: R2DecoderState, m0: BitArray, inputs: List[List[Boolean]],
                           pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt],
                           buffer: BitArray, out: BitArray): Option[List[Option[List[Boolean]]]] = {
    StaticChecks.require(buffer.valid && buffer.size <= MaxBits && out.valid && out.size == decoder.f)
    StaticChecks.require(m0.valid && m0.size == encoder.f && decoder.f == encoder.f && !inputs.isEmpty)
    StaticChecks.require({
      encoder.lemmaInvariant()
      lemmaWidth(m0, encoder.f)
      Utils.compareIntPreservedByToBigInt(encoder.f, 1)
      Utils.compareIntPreservedByToBigInt(encoder.f, Layout.MaxF)
      validParameters(start(m0.toList), inputs, pt, ft, rt, rs)
    })
    requireWitness({
      val m0 = witnessMask()
      val ones = List(true)
      roundTripWithoutLoss(witnessEncoder(), witnessDecoder(), m0, List(List.fill(BigInt(8))(false)), ones, ones, ones, List(BigInt(0)), bits(128), bits(8))
    })
    ghostExpr {
      encoder.lemmaInvariant()
      lemmaWidth(m0, encoder.f)
      Utils.compareIntPreservedByToBigInt(encoder.f, 1)
      Utils.compareIntPreservedByToBigInt(encoder.f, Layout.MaxF)
      lemmaNoLoss(start(m0.toList), inputs, pt, ft, rt, rs)
    }
    roundTripFromStart(encoder, decoder, m0, inputs, noLoss(inputs), pt, ft, rt, rs, buffer, out)
  }.ensuring(res => {
    val packets = Encoder.encodeTrace(start(old(m0).toList), inputs, pt, ft, rt, rs)._1
    res.isDefined == fit(packets, BigInt(old(buffer).size)) && (res match {
      case Some(decoded) => decoded == inputs.map(it => Some[List[Boolean]](it): Option[List[Boolean]]) &&
        R2DecoderState.r1View(decoder) == R1DecoderStateWithLoss(R1DecoderState.decoderView(R2EncoderState.r1View(encoder)), 0)
      case None() => true
    })
  })

  // Synchronised states for requireWitness.

  private def witnessMask(): BitArray = {
    val m0 = bits(8)
    m0.clear()
    m0
  }.ensuring(m0 => m0.valid && m0.size == 8 && m0.toList.size == BigInt(8) && m0.toList == List.fill(BigInt(8))(false))

  private def witnessEncoder(): R2EncoderState = {
    val st = R2EncoderState.witness()
    R2Encoder.encoderInit(st, witnessMask())
    st
  }.ensuring(st => st.f == 8 && R2EncoderState.r1View(st) == R1EncoderState.compact(start(witnessMask().toList)))

  private def witnessDecoder(): R2DecoderState = {
    val st = R2DecoderState.witness()
    R2Decoder.decoderInit(st)
    st.missed = 0
    ghostExpr(unfold(R2DecoderState.r1View(st)))
    st
  }.ensuring(st => st.f == 8 &&
    R2DecoderState.r1View(st) == R1DecoderStateWithLoss(R1DecoderState.decoderView(R1EncoderState.compact(start(witnessMask().toList))), 0))
}
