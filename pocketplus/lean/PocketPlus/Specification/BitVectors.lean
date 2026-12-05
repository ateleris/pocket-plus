import Std

namespace PocketPlus.Specification

/-- The order of bits matches the Scala specification. Packet fields are MSB first. -/
abbrev Bits := List Bool

namespace BitVectors

def xor (a b : Bits) (_width : a.length = b.length) : Bits :=
  List.zipWith Bool.xor a b

def or (a b : Bits) (_width : a.length = b.length) : Bits :=
  List.zipWith (· || ·) a b

@[simp] theorem length_xor (a b : Bits) (width : a.length = b.length) :
    (xor a b width).length = a.length := by
  simp [xor, width]

@[simp] theorem length_or (a b : Bits) (width : a.length = b.length) :
    (or a b width).length = a.length := by
  simp [or, width]

private def orManyBits : List Bits → Bits
  | [] => []
  | first :: rest => rest.foldl (List.zipWith (· || ·)) first

/-- OR the history vectors. As in Scala, the empty history yields the empty vector. -/
def orMany (width : Nat) (vectors : List Bits) (_positive : 0 < width)
    (_widths : ∀ v ∈ vectors, v.length = width) : Bits :=
  orManyBits vectors

@[simp] theorem orMany_singleton (width : Nat) (vector : Bits) (positive : 0 < width)
    (widths : ∀ v ∈ [vector], v.length = width) :
    orMany width [vector] positive widths = vector := rfl

private theorem length_foldl_or (width : Nat) (first : Bits) (rest : List Bits)
    (hfirst : first.length = width) (hrest : ∀ v ∈ rest, v.length = width) :
    (rest.foldl (List.zipWith (· || ·)) first).length = width := by
  induction rest generalizing first with
  | nil => simpa using hfirst
  | cons next rest ih =>
    rw [List.foldl_cons]
    apply ih
    · simp [hfirst, hrest next (by simp)]
    · intro v hv
      exact hrest v (List.mem_cons_of_mem _ hv)

theorem length_orMany_of_ne_nil (width : Nat) (vectors : List Bits) (positive : 0 < width)
    (widths : ∀ v ∈ vectors, v.length = width) (nonempty : vectors ≠ []) :
    (orMany width vectors positive widths).length = width := by
  cases vectors with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest =>
    exact length_foldl_or width first rest (widths first (by simp))
      (fun v hv => widths v (List.mem_cons_of_mem _ hv))

def not (a : Bits) : Bits := a.map Bool.not

def leftShift : Bits → Bits
  | [] => []
  | _ :: rest => rest ++ [false]

/-- Recover a mask from its difference with its one-bit left shift. -/
def maskFromDiff : Bits → Bits
  | [] => []
  | bit :: rest =>
    let mask := maskFromDiff rest
    Bool.xor bit (mask.headD false) :: mask

@[simp] theorem length_not (a : Bits) : (not a).length = a.length := by simp [not]

@[simp] theorem length_leftShift (a : Bits) : (leftShift a).length = a.length := by
  cases a <;> simp [leftShift]

@[simp] theorem length_maskFromDiff (a : Bits) : (maskFromDiff a).length = a.length := by
  induction a with
  | nil => rfl
  | cons bit rest ih => simp [maskFromDiff, ih]

def equalWhereSelectIsZero (a b selector : Bits)
    (_widths : a.length = selector.length ∧ b.length = selector.length) : Prop :=
  ∀ (i : Nat) (hi : i < selector.length), selector[i] = false →
    a[i]'(by omega) = b[i]'(by omega)

def hammingWeight (a : Bits) : Nat := a.count true

@[simp] theorem hammingWeight_cons_false (a : Bits) :
    hammingWeight (false :: a) = hammingWeight a := by
  simp [hammingWeight]

@[simp] theorem hammingWeight_cons_true (a : Bits) :
    hammingWeight (true :: a) = hammingWeight a + 1 := by
  simp [hammingWeight]

end BitVectors
end PocketPlus.Specification
