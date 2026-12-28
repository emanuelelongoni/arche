import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# One plus one is missing
-/

namespace Arche.Lessons.Next.N3Finite.ProductsEnough

instance five_prime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- In every field the equation `x ^ 3 = x` says `x (x - 1) (x + 1) = 0`. -/
lemma cubic {K : Type*} [Field K] (x : K) : x ^ 3 = x ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [← sub_eq_zero, show x ^ 3 - x = x * ((x - 1) * (x + 1)) by ring, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- `fld.power.false-products-enough.witness`. In `𝔽₅` the solutions of `x ^ 3 = x` are `0`, `1`
and `-1`; `1 + 1 = 2` is not one of them, since `2 ^ 3 = 8 = 3 ≠ 2`. So it is false that the solutions
of `x ^ m = x` with `m ≥ 2` always form a subfield. What fails is `(x + y) ^ 3 = x ^ 3 + y ^ 3`. In
characteristic `3` it holds, and there the three solutions form a subfield. -/
theorem witness :
    ((∀ x : ZMod 5, x ^ 3 = x ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
      (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) ^ 3 = 8 ∧ (8 : ZMod 5) = 3 ∧ (3 : ZMod 5) ≠ 2) ∧
    (¬ ∃ S : Subfield (ZMod 5), (S : Set (ZMod 5)) = {x | x ^ 3 = x}) ∧
    (¬ ∀ (K : Type) [Field K] (m : ℕ), 2 ≤ m → ∃ S : Subfield K, (S : Set K) = {x | x ^ m = x}) ∧
    ((1 + 1 : ZMod 5) ^ 3 ≠ 1 ^ 3 + 1 ^ 3) ∧
    (∀ (K : Type*) [Field K] [CharP K 3],
      (∀ x y : K, (x + y) ^ 3 = x ^ 3 + y ^ 3) ∧
      (∀ x : K, x ^ 3 = x ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
      (0 : K) ≠ 1 ∧ (0 : K) ≠ -1 ∧ (1 : K) ≠ -1 ∧
      ∃ S : Subfield K, (S : Set K) = {x | x ^ 3 = x}) := by
  have two : (2 : ZMod 5) ^ 3 = 8 ∧ (8 : ZMod 5) = 3 ∧ (3 : ZMod 5) ≠ 2 := by decide
  have no : ¬ ∃ S : Subfield (ZMod 5), (S : Set (ZMod 5)) = {x | x ^ 3 = x} := by
    rintro ⟨S, hS⟩
    have h : (1 : ZMod 5) + 1 ∈ (S : Set (ZMod 5)) := S.add_mem S.one_mem S.one_mem
    rw [hS, Set.mem_ofPred_eq, one_add_one_eq_two, two.1, two.2.1] at h
    exact two.2.2 h
  refine ⟨⟨cubic, one_add_one_eq_two, two⟩, no, fun h => no (h (ZMod 5) 3 (by norm_num)), by decide,
    fun K _ _ => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have add : ∀ x y : K, (x + y) ^ 3 = x ^ 3 + y ^ 3 := fun x y => add_pow_char x y 3
  have three : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  refine ⟨add, cubic, zero_ne_one, by simp, fun h => one_ne_zero (α := K) ?_,
    { carrier := {x | x ^ 3 = x}
      mul_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at *; rw [mul_pow, hx, hy]
      one_mem' := one_pow 3
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at *; rw [add, hx, hy]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by
        rw [Set.mem_ofPred_eq] at *; rw [Odd.neg_pow (by decide), hx]
      inv_mem' := fun x hx => by
        rw [Set.mem_ofPred_eq] at *; rw [inv_pow, hx] }, rfl⟩
  linear_combination three - h

end Arche.Lessons.Next.N3Finite.ProductsEnough
