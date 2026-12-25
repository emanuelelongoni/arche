import Arche.Lessons.First.W1Numbers.Integers
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim2

open Arche.Lessons.First.W1Numbers.Integers (CommRingLaws)

/-!
Certificate for the claim `m2` of `dev.set.numbers.pairs.minus-times-minus`, stated in the section
"Could it have been decreed differently?".

A commutative ring is a set `K` with `0`, `1`, `+`, `*` that satisfies the laws listed on the page
(`CommRingLaws`), and `-x` is any choice of an element with `x + (-x) = 0`. No other fact about
rings is used.
-/

universe u

section
variable {K : Type u} [Zero K] [One K] [Add K] [Mul K] [Neg K] (L : CommRingLaws K)
  (neg : ∀ x : K, x + -x = 0)
include L

omit [Neg K] in
theorem zero_add' (x : K) : 0 + x = x := (L.add_comm 0 x).trans (L.add_zero x)

include neg

/-- An element with `x + x = x` is `0`: add `-x` on both sides. -/
theorem eq_zero_of_double {x : K} (h : x + x = x) : x = 0 :=
  calc x = x + (x + -x) := by rw [neg, L.add_zero]
    _ = (x + x) + -x := (L.add_assoc _ _ _).symm
    _ = 0 := by rw [h, neg]

/-- `x * 0 = x * (0 + 0) = x * 0 + x * 0`. -/
theorem mul_zero' (x : K) : x * 0 = 0 :=
  eq_zero_of_double L neg (by rw [← L.mul_add, L.add_zero])

/-- The sum `x y + x (-y) + (-x)(-y)` in two ways. -/
theorem neg_mul_neg' (x y : K) : -x * -y = x * y := by
  have first : (x * y + x * -y) + -x * -y = -x * -y := by
    rw [← L.mul_add, neg, mul_zero' L neg, zero_add' L]
  have last : (x * y + x * -y) + -x * -y = x * y := by
    rw [L.add_assoc, L.mul_comm x (-y), L.mul_comm (-x), ← L.mul_add, neg, mul_zero' L neg,
      L.add_zero]
  exact first.symm.trans last

/-- `0 = (-1) * 0 = (-1) * (1 + (-1)) = -1 + (-1)(-1)`. -/
theorem neg_one_add : (-1 : K) + -1 * -1 = 0 := by
  have h : (-1 : K) * (1 + -1) = 0 := by rw [neg, mul_zero' L neg]
  rwa [L.mul_add, L.mul_one] at h

/-- If `(-1)(-1) = -1`, then `-1 + (-1) = 0`, and then `1 + 1 = 0`. -/
theorem two_eq_zero (h : (-1 : K) * -1 = -1) : (-1 : K) + -1 = 0 ∧ (1 : K) + 1 = 0 := by
  have h2 : (-1 : K) + -1 = 0 := by
    have := neg_one_add L neg
    rwa [h] at this
  refine ⟨h2, ?_⟩
  calc (1 : K) + 1 = (1 + 1) + (-1 + -1) := by rw [h2, L.add_zero]
    _ = 1 + ((1 + -1) + -1) := by rw [L.add_assoc, L.add_assoc 1 (-1)]
    _ = 0 := by rw [neg, zero_add' L, neg]

end

/-- The claim `m2`. -/
theorem certificate :
    (∀ (K : Type u) [Zero K] [One K] [Add K] [Mul K] [Neg K], CommRingLaws K →
      (∀ x : K, x + -x = 0) →
      (∀ x : K, x * 0 = 0) ∧ (∀ x y : K, -x * -y = x * y) ∧
      -- the other decree
      ((-1 : K) * -1 = -1 → (-1 : K) + -1 = 0 ∧ (1 : K) + 1 = 0)) ∧
    -- on the clock with two hours all laws hold, and the other decree too
    (CommRingLaws (ZMod 2) ∧ (∀ x : ZMod 2, x + -x = 0) ∧ (0 : ZMod 2) ≠ 1 ∧
      (-1 : ZMod 2) * -1 = -1 ∧ (1 : ZMod 2) + 1 = 0 ∧ (-1 : ZMod 2) = 1) := by
  refine ⟨fun K _ _ _ _ _ L neg => ⟨mul_zero' L neg, neg_mul_neg' L neg, two_eq_zero L neg⟩,
    ⟨add_assoc, add_comm, add_zero, fun x => ⟨-x, add_neg_cancel x⟩, mul_assoc, mul_comm, mul_one,
      mul_add⟩, add_neg_cancel, ?_⟩
  decide

end Arche.Developments.MinusTimesMinus.Claim2
