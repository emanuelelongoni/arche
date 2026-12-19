import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Rings.FractionPairs

/-- ring.forced.pairs allows every numerator. -/
def Pair (R : Type*) [CommRing R] := {p : R × R // p.2 ≠ 0}

variable {R : Type*} [CommRing R]

/-- The relation in ring.forced.pairs and ring.forced.false-pairs-any-ring. -/
def Cross (p q : Pair R) : Prop := p.val.1 * q.val.2 = p.val.2 * q.val.1

/-- The class in ring.forced.pairs, part 2. -/
def fraction (p : Pair R) : Set (Pair R) := {q | Cross p q}

/-- ring.forced.pairs.proof, step 1 (reflexive). -/
theorem reflexive (p : Pair R) : Cross p p := mul_comm _ _

/-- ring.forced.pairs.proof, step 2 (symmetric). -/
theorem symmetric {p q : Pair R} (h : Cross p q) : Cross q p := by
  calc
    q.val.1 * p.val.2 = p.val.2 * q.val.1 := mul_comm _ _
    _ = p.val.1 * q.val.2 := Eq.symm h
    _ = q.val.2 * p.val.1 := mul_comm _ _

/-- ring.forced.pairs.proof, step 3 (carry). -/
theorem carry (a b c d e f : R) (h : a * d = b * c) (k : c * f = d * e) :
    d * (a * f) = d * (b * e) := by
  calc
    d * (a * f) = (a * d) * f := by ac_rfl
    _ = (b * c) * f := by rw [h]
    _ = b * (c * f) := mul_assoc _ _ _
    _ = b * (d * e) := by rw [k]
    _ = d * (b * e) := by ac_rfl

/-- ring.forced.pairs.proof, step 4 (cancel). -/
theorem cancel [NoZeroDivisors R] (a b d e f : R) (hd : d ≠ 0)
    (h : d * (a * f) = d * (b * e)) : a * f = b * e := by
  have difference : d * (a * f - b * e) = 0 := by rw [mul_sub, h, sub_self]
  have zero : a * f - b * e = 0 := (mul_eq_zero.mp difference).resolve_left hd
  exact sub_eq_zero.mp zero

/-- ring.forced.pairs.proof, steps 1–4 do not require 1 ≠ 0. -/
theorem equivalence_without_one_ne_zero [NoZeroDivisors R] :
    Equivalence (Cross (R := R)) := by
  refine ⟨reflexive, symmetric, ?_⟩
  intro p q r h k
  exact cancel p.val.1 p.val.2 q.val.2 r.val.1 r.val.2 q.property
    (carry p.val.1 p.val.2 q.val.1 q.val.2 r.val.1 r.val.2 h k)

/-- ring.forced.pairs.proof, step 5 (classes), using grp.order.classes-equal-or-disjoint
    via 2 ⇒ 3 ⇒ 1 and 1 ⇒ 2. -/
theorem classes_equal {X : Type*} (r : X → X → Prop) (h : Equivalence r) (x y : X) :
    {z | r x z} = {z | r y z} ↔ r x y := by
  constructor
  · intro eq
    have common : ∃ z, r x z ∧ r y z := by
      refine ⟨y, ?_, h.refl y⟩
      change y ∈ {z | r x z}
      rw [eq]
      exact h.refl y
    obtain ⟨z, hx, hy⟩ := common
    exact h.trans hx (h.symm hy)
  · intro xy
    have yxSub : {z | r y z} ⊆ {z | r x z} := fun _ hz => h.trans xy hz
    have xySub : {z | r x z} ⊆ {z | r y z} := fun _ hz => h.trans (h.symm xy) hz
    exact Set.Subset.antisymm xySub yxSub

/-- ring.forced.pairs.proof proves both parts of ring.forced.pairs. -/
theorem fraction_pairs (D : Type*) [CommRing D] [IsDomain D] :
    Equivalence (Cross (R := D)) ∧ ∀ p q : Pair D,
      fraction p = fraction q ↔ p.val.1 * q.val.2 = p.val.2 * q.val.1 := by
  have h := equivalence_without_one_ne_zero (R := D)
  exact ⟨h, classes_equal Cross h⟩

/-- ring.forced.false-pairs-any-ring.witness refutes ring.forced.false-pairs-any-ring
    by exhibiting the failed transitivity and its nonzero annihilated difference. -/
theorem fails_modulo_four :
    (1 : ZMod 4) ≠ 0 ∧ ∃ p q r : Pair (ZMod 4),
      p.val = (0, 1) ∧ q.val = (0, 2) ∧ r.val = (2, 1) ∧
      Cross p q ∧ Cross q r ∧ ¬ Cross p r ∧ (2 : ZMod 4) ≠ 0 ∧
      (0 * 1 - 1 * 2 : ZMod 4) = 2 ∧ (2 : ZMod 4) * (0 * 1 - 1 * 2) = 0 ∧
      ¬ Equivalence (Cross (R := ZMod 4)) := by
  have one : (1 : ZMod 4) ≠ 0 := by decide
  have two : (2 : ZMod 4) ≠ 0 := by decide
  let p : Pair (ZMod 4) := ⟨(0, 1), one⟩
  let q : Pair (ZMod 4) := ⟨(0, 2), two⟩
  let r : Pair (ZMod 4) := ⟨(2, 1), one⟩
  have square : (2 : ZMod 4) * 2 = 0 := by decide
  have pq : Cross p q := (zero_mul (2 : ZMod 4)).trans (mul_zero 1).symm
  have qr : Cross q r := (zero_mul (1 : ZMod 4)).trans square.symm
  have pr : ¬ Cross p r := by
    change (0 : ZMod 4) * 1 ≠ 1 * 2
    rw [zero_mul, one_mul]
    exact Ne.symm two
  have diff : (0 * 1 - 1 * 2 : ZMod 4) = 2 := by
    rw [zero_mul, one_mul, zero_sub]
    decide
  refine ⟨one, p, q, r, rfl, rfl, rfl, pq, qr, pr, two, diff, ?_, ?_⟩
  · rw [diff, square]
  · exact fun h => pr (h.trans pq qr)

end Arche.Lessons.Rings.FractionPairs
