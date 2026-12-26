package pocket.format

import pocket.specification.RunLengthEncDec
import stainless.collection.{Cons, List, Nil}

/** Conversion between byte-oriented inputs and the bit lists used by the specification. */
object PackedBits {
  /** The initial mask M_0 and each input field I_t occupy exactly ceil(F / 8) bytes.
    * Check the unused low bits before discarding them.
    */
  def readField(bytes: Array[Byte], f: Long): Option[List[Boolean]] = {
    if (f < 1 || f > RunLengthEncDec.MAX_F.toLong || bytes.length != (f + 7) / 8) None
    else {
      val padding = 8 * bytes.length - f.toInt
      val paddingMask = (1 << padding) - 1
      if ((bytes.last & paddingMask) != 0) None
      else Some(toBits(bytes, f))
    }
  }

  /** Read the first n bits, most significant bit first. */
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
}
