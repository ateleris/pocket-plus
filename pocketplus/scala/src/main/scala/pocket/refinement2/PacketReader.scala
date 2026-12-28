package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaDropCons, lemmaDropDrop}
import pocket.PocketImperative.{Errors, Layout, allZeroFrom, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.imperative.CountReader.{countSize, readBits, readCountKnownSize}
import pocket.imperative.RunLengthReader.readRunLengthReversed
import pocket.specification.{Decoder, RoundTripProof}
import pocket.specification.BitVectors.{hammingWeight, maskFromDiff, not, or, xor}
import pocket.specification.EncDecUtils.isAllZero
import pocket.specification.RunLengthEncDec.{MAX_F, bitInsertionFunction, countDecodePrefix, countDecodeSize, decodeNBits, runLengthDecode, runLengthEncodingSize}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.{BigInt, None, Option, Some, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** Read one o_t into scratch buffers. Every reader returns the next bit position
  * or ErrMalformed. Only R2Decoder commits the result. */
object PacketReader {
  @ghost @opaque @inlineOnce
  private def lemmaRoom(packet: BitArray, pos: Int, n: Int): Unit = {
    require(packet.valid && 0 <= pos && pos <= packet.size && 0 <= n)
    requireWitness(lemmaRoom(bits(8), 0, 4))
    lemmaWidth(packet, packet.size)
    compareIntPreservedByToBigInt(pos, 0)
    compareIntPreservedByToBigInt(pos, packet.size)
    compareIntPreservedByToBigInt(n, 0)
    subtractionIntPreservedByToBigInt(packet.size, pos)
    compareIntPreservedByToBigInt(packet.size - pos, n)
    if packet.size - pos >= n then {
      additionIntPreservedByToBigInt(pos, n)
      lemmaDropDrop(packet.toList, BigInt(pos), BigInt(n))
    }
  }.ensuring(_ => {
    val data = packet.toList.drop(BigInt(pos))
    (packet.size - pos < n) == (data.size < BigInt(n)) &&
      (packet.size == pos) == data.isEmpty &&
      (packet.size - pos < n || (pos <= pos + n && pos + n <= packet.size &&
        BigInt(pos + n) == BigInt(pos) + BigInt(n) &&
        packet.toList.drop(BigInt(pos + n)) == data.drop(BigInt(n))))
  })

  @ghost @opaque @inlineOnce
  private def lemmaConsumed(packet: BitArray, pos: Int, end: Int, n: BigInt): Unit = {
    require(packet.valid && 0 <= pos && pos <= end && end <= packet.size && BigInt(end) == BigInt(pos) + n)
    requireWitness(lemmaConsumed(bits(8), 0, 4, 4))
    compareIntPreservedByToBigInt(pos, 0)
    compareIntPreservedByToBigInt(pos, end)
    lemmaDropDrop(packet.toList, BigInt(pos), n)
  }.ensuring(_ => packet.toList.drop(BigInt(pos)).splitAtIndex(n) ==
    (packet.toList.drop(BigInt(pos)).take(n), packet.toList.drop(BigInt(end))) &&
    packet.toList.drop(BigInt(pos)).drop(n) == packet.toList.drop(BigInt(end)) && (pos == end) == (n == 0))

  /** An absent flag defaults to false and consumes no bits. */
  @opaque @inlineOnce
  private def readFlag(packet: BitArray, pos: Int, present: Boolean): Boolean = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && pos <= packet.size && (!present || pos < packet.size))
    requireWitness(readFlag(bits(8), 0, true))
    if present && pos < packet.size then {
      ghostExpr {
        lemmaRoom(packet, pos, 1)
        compareIntPreservedByToBigInt(pos, 0)
        compareIntPreservedByToBigInt(pos, packet.size)
        lemmaDropCons(packet.toList, BigInt(pos))
      }
      packet(pos)
    } else false
  }.ensuring(res => {
    val data = packet.toList.drop(BigInt(pos))
    val rest = packet.toList.drop(BigInt(if present then pos + 1 else pos))
    (!present || data.nonEmpty) && res == (present && data.head) &&
      rest == (if present then data.tail else data) && data == (if present then Cons(res, rest) else rest)
  })

  /** The raw form of u_t has a COUNT equal to the configured width, then exactly F input bits. */
  @ghost @pure
  private def raw(data: List[Boolean], f: BigInt): Option[(List[Boolean], List[Boolean])] = {
    if data.isEmpty then None()
    else {
      val (count, rest) = countDecodePrefix(data)
      if count == f && rest.size >= f then Some((rest.take(f), rest.drop(f))) else None()
    }
  }

  @ghost @pure @inline
  private def decoded(packet: BitArray, pos: Int, end: Int, out: BitArray,
                      result: Option[(List[Boolean], List[Boolean])]): Boolean = {
    require(packet.valid && out.valid)
    if end == Errors.ErrMalformed then result == None[(List[Boolean], List[Boolean])]()
    else pos <= end && end <= packet.size && result == Some((out.toList, packet.toList.drop(BigInt(end))))
  }

  @ghost @opaque @inlineOnce
  private def lemmaBadCount(data: List[Boolean], f: BigInt): Unit = {
    require(f >= 1 && (data.isEmpty || countDecodeSize(data) <= 0 || countDecodeSize(data) > data.size))
    requireWitness(lemmaBadCount(Nil[Boolean](), 8))
    if !data.isEmpty then {
      unfold(countDecodePrefix(data))
      if countDecodeSize(data) > data.size then assert(countDecodePrefix(data)._2.isEmpty)
    }
  }.ensuring(_ => raw(data, f) == None[(List[Boolean], List[Boolean])]())

  @opaque @inlineOnce
  private def readRaw(packet: BitArray, pos: Int, base: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 1 <= base.size && base.size <= Layout.MaxF && out.size == base.size)
    requireWitness(readRaw(bits(16), 0, bits(8), bits(8)))
    @ghost val data = packet.toList.drop(BigInt(pos))
    ghostExpr {
      lemmaWidth(base, base.size)
      compareIntPreservedByToBigInt(base.size, 1)
      unfold(raw(data, base.toList.size))
    }
    val n = countSize(packet, pos)
    if n < 0 then {
      ghostExpr(lemmaBadCount(data, base.toList.size))
      Errors.ErrMalformed
    } else {
      val count = readCountKnownSize(packet, pos, n)
      ghostExpr {
        compareIntPreservedByToBigInt(count, base.size)
        lemmaRoom(packet, pos, n)
      }
      val start = pos + n
      ghostExpr {
        check(countDecodePrefix(data)._2 == packet.toList.drop(BigInt(start)))
        lemmaRoom(packet, start, base.size)
      }
      if count != base.size || packet.size - start < base.size then {
        ghostExpr(check(raw(data, base.toList.size).isEmpty))
        Errors.ErrMalformed
      } else {
        DecoderVectors.readVector(packet, start, base, false, out)
        ghostExpr(check(raw(data, base.toList.size) ==
          Some((out.toList, packet.toList.drop(BigInt(start + base.size))))))
        start + base.size
      }
    }
  }.ensuring(res => out.valid && out.size == old(out).size &&
    decoded(packet, pos, res, out, raw(packet.toList.drop(BigInt(pos)), base.toList.size)))

  @ghost @pure
  private def payload(data: List[Boolean], base: List[Boolean], mask: List[Boolean],
                      x: List[Boolean], dt: Boolean, includeX: Boolean): Option[(List[Boolean], List[Boolean])] = {
    require(base.size == mask.size && mask.size == x.size)
    if !dt && data.isEmpty then None()
    else {
      val rt = !dt && data.head
      val ut = if dt then data else data.tail
      if rt then raw(ut, base.size)
      else {
        val selector = if includeX then or(x, mask) else mask
        val n = hammingWeight(selector)
        if ut.size < n then None()
        else Some((bitInsertionFunction(base, selector, ut.take(n)), ut.drop(n)))
      }
    }
  }

  @opaque @inlineOnce
  private def readPayload(packet: BitArray, pos: Int, base: BitArray, mask: BitArray, x: BitArray,
                          dt: Boolean, includeX: Boolean, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && mask.valid && x.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 1 <= base.size && base.size <= Layout.MaxF)
    require(base.size == mask.size && mask.size == x.size && base.size == out.size)
    requireWitness(readPayload(bits(16), 0, bits(8), bits(8), bits(8), true, false, bits(8)))
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(mask, base.size)
      lemmaWidth(x, base.size)
      lemmaRoom(packet, pos, 1)
      unfold(payload(packet.toList.drop(BigInt(pos)), base.toList, mask.toList, x.toList, dt, includeX))
    }
    @ghost val result = payload(packet.toList.drop(BigInt(pos)), base.toList, mask.toList, x.toList, dt, includeX)
    if !dt && pos == packet.size then {
      ghostExpr(check(result == None[(List[Boolean], List[Boolean])]()))
      Errors.ErrMalformed
    }
    else {
      val rt = readFlag(packet, pos, !dt)
      val start = if !dt then pos + 1 else pos
      ghostExpr {
        check(packet.toList.drop(BigInt(start)) ==
          (if dt then packet.toList.drop(BigInt(pos)) else packet.toList.drop(BigInt(pos)).tail))
      }
      if rt then {
        ghostExpr(check(result == raw(packet.toList.drop(BigInt(start)), base.toList.size)))
        val end = readRaw(packet, start, base, out)
        ghostExpr(check(decoded(packet, pos, end, out, result)))
        end
      } else {
        val end = Insertion.readInput(packet, start, base, mask, x, includeX, out)
        ghostExpr {
          if end >= 0 then {
            val selector = if includeX then or(x.toList, mask.toList) else mask.toList
            lemmaConsumed(packet, start, end, hammingWeight(selector))
            check(result == Some((out.toList, packet.toList.drop(BigInt(end)))))
          } else check(result == None[(List[Boolean], List[Boolean])]())
        }
        end
      }
    }
  }.ensuring(res => out.valid && out.size == old(out).size && decoded(packet, pos, res, out,
    payload(packet.toList.drop(BigInt(pos)), base.toList, mask.toList, x.toList, dt, includeX)))

  /** q_t replaces the mask reconstructed from the header only when f_t is set. */
  @opaque @inlineOnce
  private def readSentMask(packet: BitArray, pos: Int, mask: BitArray): Int = {
    StaticChecks.require(packet.valid && mask.valid)
    require(0 <= pos && pos <= packet.size && 1 <= mask.size && mask.size <= Layout.MaxF)
    requireWitness(readSentMask(bits(16), 0, bits(8)))
    val end = readRunLengthReversed(packet, pos, mask)
    if end >= 0 then {
      ghostExpr {
        val data = packet.toList.drop(BigInt(pos))
        lemmaConsumed(packet, pos, end, runLengthEncodingSize(data, BigInt(mask.size)))
      }
      EncoderVectors.restoreMask(mask)
    }
    end
  }.ensuring(end => mask.valid && mask.size == old(mask).size && {
    val data = packet.toList.drop(BigInt(pos))
    val n = runLengthEncodingSize(data, BigInt(mask.size))
    if n == -1 then end == Errors.ErrMalformed
    else {
      pos < end && end <= packet.size && packet.toList.drop(BigInt(end)) == data.drop(n) &&
        mask.toList == maskFromDiff(runLengthDecode(data.take(n), BigInt(mask.size)).reverse)
    }
  })

  @ghost @pure @inline
  private def fields(packet: BitArray, pos: Int, end: Int, mask: BitArray, out: BitArray,
                     expected: Option[(List[Boolean], List[Boolean], List[Boolean])]): Boolean = {
    require(packet.valid && mask.valid && out.valid)
    if end == Errors.ErrMalformed then expected == None[(List[Boolean], List[Boolean], List[Boolean])]()
    else pos <= end && end <= packet.size &&
      expected == Some((out.toList, mask.toList, packet.toList.drop(BigInt(end))))
  }

  /** The last flags of h_t determine whether q_t and the r_t bit are present. */
  @ghost @pure
  private def body(data: List[Boolean], base: List[Boolean], mask: List[Boolean], x: List[Boolean],
                   hasC: Boolean): Option[(List[Boolean], List[Boolean], List[Boolean])] = {
    require(1 <= base.size && base.size <= MAX_F && mask.size == base.size && x.size == base.size)
    val n: BigInt = if hasC then 1 else 0
    if data.size < n + 1 then None()
    else {
      val (ct, afterC) = data.splitAtIndex(n)
      val dt = afterC.head
      val q = afterC.tail
      if !dt && q.isEmpty then None()
      else {
        val ft = !dt && q.head
        val diffSize = if ft then runLengthEncodingSize(q.tail, base.size) else BigInt(0)
        if diffSize == -1 then None()
        else {
          val mt = if ft then maskFromDiff(runLengthDecode(q.tail.take(diffSize), base.size).reverse) else mask
          val rest = if dt then q else if ft then q.tail.drop(diffSize) else q.tail
          payload(rest, base, mt, x, dt, (dt || ft) && ct == List(true)) match {
            case Some((it, suffix)) => Some((it, mt, suffix))
            case None() => None()
          }
        }
      }
    }
  }

  @ghost @opaque @inlineOnce
  private def lemmaFlags(data: List[Boolean], hasC: Boolean, ct: Boolean, dt: Boolean, rest: List[Boolean]): Unit = {
    require(data == (if hasC then Cons(ct, Cons(dt, rest)) else Cons(dt, rest)) && (hasC || !ct))
    requireWitness(lemmaFlags(List(true), false, false, true, Nil[Boolean]()))
    if hasC then assert(data.head == ct)
  }.ensuring(_ => {
    val pair = data.splitAtIndex(if hasC then BigInt(1) else BigInt(0))
    (pair._1 == List(true)) == ct && pair._2.nonEmpty && pair._2.head == dt && pair._2.tail == rest
  })

  @opaque @inlineOnce
  private def readBody(packet: BitArray, pos: Int, base: BitArray, mask: BitArray, x: BitArray,
                       hasC: Boolean, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && mask.valid && x.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 1 <= base.size && base.size <= Layout.MaxF)
    require(base.size == mask.size && mask.size == x.size && base.size == out.size)
    requireWitness(readBody(bits(16), 0, bits(8), bits(8), bits(8), false, bits(8)))
    @ghost val data = packet.toList.drop(BigInt(pos))
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(mask, base.size)
      lemmaWidth(x, base.size)
      compareIntPreservedByToBigInt(base.size, 1)
      compareIntPreservedByToBigInt(base.size, Layout.MaxF)
      unfold(body(data, base.toList, mask.toList, x.toList, hasC))
      lemmaRoom(packet, pos, if hasC then 2 else 1)
    }
    @ghost val result = body(data, base.toList, mask.toList, x.toList, hasC)
    if packet.size - pos < (if hasC then 2 else 1) then {
      ghostExpr(check(result == None[(List[Boolean], List[Boolean], List[Boolean])]()))
      Errors.ErrMalformed
    } else {
      val ct = readFlag(packet, pos, hasC)
      val p = if hasC then pos + 1 else pos
      val dt = readFlag(packet, p, true)
      val q = p + 1
      @ghost val afterH = packet.toList.drop(BigInt(q))
      ghostExpr {
        check(packet.toList.drop(BigInt(p)) == Cons(dt, afterH))
        lemmaFlags(data, hasC, ct, dt, afterH)
        lemmaRoom(packet, q, 1)
      }
      if !dt && q == packet.size then {
        ghostExpr(check(result == None[(List[Boolean], List[Boolean], List[Boolean])]()))
        Errors.ErrMalformed
      } else {
        val ft = readFlag(packet, q, !dt)
        val start = if !dt then q + 1 else q
        ghostExpr {
          check(ft == (!dt && afterH.head))
          check(packet.toList.drop(BigInt(start)) == (if dt then afterH else afterH.tail))
        }
        val u = if ft then readSentMask(packet, start, mask) else start
        if u < 0 then {
          ghostExpr(check(result == None[(List[Boolean], List[Boolean], List[Boolean])]()))
          Errors.ErrMalformed
        } else {
          ghostExpr {
            lemmaWidth(mask, base.size)
            val decodedInput = payload(packet.toList.drop(BigInt(u)), base.toList, mask.toList,
              x.toList, dt, (dt || ft) && ct)
            check(result == (decodedInput match {
              case Some((it, suffix)) => Some((it, mask.toList, suffix))
              case None() => None[(List[Boolean], List[Boolean], List[Boolean])]()
            }))
          }
          val end = readPayload(packet, u, base, mask, x, dt, (dt || ft) && ct, out)
          ghostExpr(check(fields(packet, pos, end, mask, out, result)))
          end
        }
      }
    }
  }.ensuring(end => mask.valid && mask.size == old(mask).size && out.valid && out.size == old(out).size &&
    fields(packet, pos, end, mask, out, body(packet.toList.drop(BigInt(pos)), base.toList, old(mask).toList, x.toList, hasC)))

  /** When V_t = 0 or X_t is all zero, the changes toggle the old mask. Otherwise
    * e_t signals whether the selected bits of the inverted mask follow. */
  @ghost @pure
  private def afterV(data: List[Boolean], base: List[Boolean], previous: List[Boolean], x: List[Boolean],
                     hasE: Boolean): Option[(List[Boolean], List[Boolean], List[Boolean])] = {
    require(1 <= base.size && base.size <= MAX_F && previous.size == base.size && x.size == base.size)
    if hasE && data.isEmpty then None()
    else {
      val sendY = hasE && data.head
      val k = if hasE then data.tail else data
      val weight = hammingWeight(x.reverse)
      val n = if sendY then weight else BigInt(0)
      if k.size < n then None()
      else {
        val (kt, rest) = k.splitAtIndex(n)
        val y = if sendY then kt else List.fill(weight)(false)
        val mt = if !hasE then xor(previous, x)
                 else not(bitInsertionFunction(not(previous).reverse, x.reverse, y)).reverse
        body(rest, base, mt, x, kt.nonEmpty)
      }
    }
  }

  @opaque @inlineOnce
  private def readAfterV(packet: BitArray, pos: Int, base: BitArray, previous: BitArray, x: BitArray,
                         hasE: Boolean, mask: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && previous.valid && x.valid && mask.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 1 <= base.size && base.size <= Layout.MaxF)
    require(base.size == previous.size && mask.size == x.size && base.size == mask.size && out.size == base.size)
    requireWitness(readAfterV(bits(16), 0, bits(8), bits(8), bits(8), true, bits(8), bits(8)))
    ghostExpr {
      lemmaWidth(previous, base.size)
      lemmaWidth(x, base.size)
      lemmaWidth(base, base.size)
      compareIntPreservedByToBigInt(base.size, 1)
      compareIntPreservedByToBigInt(base.size, Layout.MaxF)
      lemmaRoom(packet, pos, 1)
      unfold(afterV(packet.toList.drop(BigInt(pos)), base.toList, previous.toList, x.toList, hasE))
    }
    @ghost val data = packet.toList.drop(BigInt(pos))
    @ghost val result = afterV(data, base.toList, previous.toList, x.toList, hasE)
    if hasE && pos == packet.size then Errors.ErrMalformed
    else {
      val sendY = readFlag(packet, pos, hasE)
      val start = if hasE then pos + 1 else pos
      @ghost val k = packet.toList.drop(BigInt(start))
      @ghost val weight = hammingWeight(x.toList.reverse)
      @ghost val n = if sendY then weight else BigInt(0)
      ghostExpr {
        check(k == (if hasE then data.tail else data))
        check(sendY == (hasE && data.head))
      }
      val end = if hasE then Insertion.readMask(packet, start, previous, x, sendY, mask, base)
      else {
        ghostExpr {
          ListSpecs.appendTakeDrop(previous.toList, Nil[Boolean](), previous.toList.size)
          ListSpecs.rightUnitAppend(previous.toList)
        }
        DecoderVectors.readVector(previous, 0, x, true, mask)
        ghostExpr(check(mask.toList == xor(previous.toList, x.toList)))
        start
      }
      if end < 0 then {
        ghostExpr(check(k.size < n && result == None[(List[Boolean], List[Boolean], List[Boolean])]()))
        Errors.ErrMalformed
      } else {
        ghostExpr {
          lemmaConsumed(packet, start, end, n)
          check(n <= k.size && (k.take(n).nonEmpty == (start != end)))
          if hasE then {
            val y = if sendY then k.take(n) else List.fill(weight)(false)
            check(mask.toList == not(bitInsertionFunction(not(previous.toList).reverse, x.toList.reverse, y)).reverse)
          }
          check(result == body(packet.toList.drop(BigInt(end)), base.toList, mask.toList, x.toList, start != end))
        }
        readBody(packet, end, base, mask, x, start != end, out)
      }
    }
  }.ensuring(end => mask.valid && mask.size == old(mask).size && out.valid && out.size == old(out).size &&
    fields(packet, pos, end, mask, out, afterV(packet.toList.drop(BigInt(pos)), base.toList, previous.toList, x.toList, hasE)))

  /** Relate the cursor boundaries to the splits in the executable specification.
    * x in scratch space is the reverse of the field decoded from the wire. */
  @ghost @opaque @inlineOnce
  private def lemmaDecodeFields(data: List[Boolean], base: List[Boolean], previous: List[Boolean]): Unit = {
    require(1 <= base.size && base.size <= MAX_F && previous.size == base.size)
    val f = base.size
    unfold(Decoder.decodeFieldsPrefix(f, base, previous, data))
    val n = runLengthEncodingSize(data, f)
    if n != -1 then {
      val (encoded, rest) = data.splitAtIndex(n)
      val xt = runLengthDecode(encoded, f)
      ListSpecs.reverseReverse(xt)
      if rest.size >= 4 then {
        val (v, restV) = rest.splitAtIndex(4)
        val hasE = decodeNBits(v) != 0 && !isAllZero(xt)
        unfold(afterV(restV, base, previous, xt.reverse, hasE))
        if !hasE || restV.nonEmpty then {
          val (et, afterE) = restV.splitAtIndex(if hasE then BigInt(1) else BigInt(0))
          val k = if et == List(true) then hammingWeight(xt) else BigInt(0)
          if afterE.size >= k then {
            val (kt, afterK) = afterE.splitAtIndex(k)
            val y = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
            val mt = if !hasE then xor(previous, xt.reverse)
                     else not(bitInsertionFunction(not(previous).reverse, xt, y)).reverse
            unfold(body(afterK, base, mt, xt.reverse, kt.nonEmpty))
          }
        }
      }
    }
  }.ensuring(_ => {
    val n = runLengthEncodingSize(data, base.size)
    val result = Decoder.decodeFieldsPrefix(base.size, base, previous, data)
    if n == -1 || data.drop(n).size < 4 then result == None[(List[Boolean], List[Boolean], List[Boolean])]()
    else {
      val xt = runLengthDecode(data.take(n), base.size)
      val v = decodeNBits(data.drop(n).take(4))
      result == afterV(data.drop(n).drop(4), base, previous, xt.reverse, v != 0 && !isAllZero(xt))
    }
  })

  @ghost @opaque @inlineOnce
  private def lemmaZeroReverse(xt: List[Boolean]): Unit = {
    if isAllZero(xt) then RoundTripProof.lemmaIsAllZeroReverse(xt)
    else if isAllZero(xt.reverse) then {
      RoundTripProof.lemmaIsAllZeroReverse(xt.reverse)
      ListSpecs.reverseReverse(xt)
    }
  }.ensuring(_ => isAllZero(xt) == isAllZero(xt.reverse))

  @opaque @inlineOnce
  def readFields(packet: BitArray, base: BitArray, previous: BitArray, x: BitArray,
                 mask: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && previous.valid && x.valid && mask.valid && out.valid)
    require(1 <= base.size && base.size <= Layout.MaxF && previous.size == base.size)
    require(x.size == base.size && mask.size == base.size && out.size == base.size)
    requireWitness(readFields(bits(16), bits(8), bits(8), bits(8), bits(8), bits(8)))
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(previous, base.size)
      compareIntPreservedByToBigInt(base.size, 1)
      compareIntPreservedByToBigInt(base.size, Layout.MaxF)
      lemmaDecodeFields(packet.toList, base.toList, previous.toList)
      assert(packet.toList.drop(0) == packet.toList)
    }
    @ghost val expected = Decoder.decodeFieldsPrefix(base.toList.size, base.toList, previous.toList, packet.toList)
    @ghost val n = runLengthEncodingSize(packet.toList, base.toList.size)
    val pos = readRunLengthReversed(packet, 0, x)
    ghostExpr(check(BigInt(x.size) == base.toList.size))
    if pos < 0 then {
      ghostExpr(check(n == -1 && expected == None[(List[Boolean], List[Boolean], List[Boolean])]()))
      Errors.ErrMalformed
    } else {
      ghostExpr {
        check(BigInt(pos) == n)
        lemmaRoom(packet, pos, 4)
      }
      if packet.size - pos < 4 then {
        ghostExpr(check(expected == None[(List[Boolean], List[Boolean], List[Boolean])]()))
        Errors.ErrMalformed
      } else {
        val vt = readBits(packet, pos, 4)
        val hasE = vt != 0 && !allZeroFrom(x, 0)
        ghostExpr {
          val xt = runLengthDecode(packet.toList.take(n), base.toList.size)
          check(x.toList == xt.reverse)
          lemmaZeroReverse(xt)
          compareIntPreservedByToBigInt(vt, 0)
          check(hasE == (BigInt(vt) != 0 && !isAllZero(xt)))
          check(expected == afterV(packet.toList.drop(BigInt(pos + 4)), base.toList, previous.toList, x.toList, hasE))
        }
        val end = readAfterV(packet, pos + 4, base, previous, x, hasE, mask, out)
        ghostExpr(check(fields(packet, 0, end, mask, out, expected) && (end == Errors.ErrMalformed || end > 0)))
        end
      }
    }
  }.ensuring(end => x.valid && x.size == old(x).size && mask.valid && mask.size == old(mask).size &&
    out.valid && out.size == old(out).size &&
    fields(packet, 0, end, mask, out, Decoder.decodeFieldsPrefix(base.toList.size, base.toList, previous.toList, packet.toList)) &&
    (end == Errors.ErrMalformed || end > 0))
}
