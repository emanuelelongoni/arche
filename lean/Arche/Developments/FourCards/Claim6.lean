import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim6

/-!
Certificate for the claim `m6` of `dev.logic.sentences.values.four-cards`, the problem
"Logic as arithmetic". The field with two elements is `ZMod 2`.
-/

/-- A truth value as an element of the field with two elements. -/
def num (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The table of the sum that belongs to a set `S` of sets of variables: at `x` it has the value
"sum over `A` in `S` of the product of the `x i`, `i` in `A`". -/
def table {n : ℕ} (S : Finset (Finset (Fin n))) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ A ∈ S, ∏ i ∈ A, x i

/-- The value 1 for the variables in `A`, and 0 for all others. -/
def indicator {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : ZMod 2 := if i ∈ A then 1 else 0

/-- A product with as few variables as possible is the only one that does not vanish. -/
theorem table_indicator {n : ℕ} (S : Finset (Finset (Fin n))) {A : Finset (Fin n)} (hA : A ∈ S)
    (hmin : ∀ B ∈ S, A.card ≤ B.card) : table S (indicator A) = 1 := by
  rw [table, Finset.sum_eq_single_of_mem A hA]
  · exact Finset.prod_eq_one fun i hi => ite_eq_left hi
  · intro B hB hne
    obtain ⟨i, hi, hiA⟩ : ∃ i ∈ B, i ∉ A := by
      by_contra! h
      exact hne (Finset.eq_of_subset_of_card_le h (hmin B hB))
    exact Finset.prod_eq_zero hi (ite_eq_right hiA)

/-- Add two sums and strike out the products that occur twice. -/
theorem table_symmDiff {n : ℕ} (S T : Finset (Finset (Fin n))) (x : Fin n → ZMod 2) :
    table (symmDiff S T) x = table S x + table T x := by
  unfold table
  rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff,
    ← Finset.sum_inter_add_sum_sdiff S T, ← Finset.sum_inter_add_sum_sdiff T S,
    Finset.inter_comm T S]
  linear_combination -CharTwo.add_self_eq_zero (∑ A ∈ S ∩ T, ∏ i ∈ A, x i)

theorem table_injective (n : ℕ) : Function.Injective (table (n := n)) := by
  intro S T h
  by_contra hne
  have hD : (symmDiff S T).Nonempty := Finset.symmDiff_nonempty.2 hne
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image _ Finset.card hD
  have h1 := table_indicator _ hA hmin
  rw [table_symmDiff, h, CharTwo.add_self_eq_zero] at h1
  exact zero_ne_one h1

theorem card_sums (n : ℕ) : Fintype.card (Finset (Finset (Fin n))) = 2 ^ 2 ^ n := by simp

theorem card_tables (n : ℕ) : Fintype.card ((Fin n → ZMod 2) → ZMod 2) = 2 ^ 2 ^ n := by
  simp [ZMod.card]

/-- The claim `m6`. -/
theorem certificate :
    -- the truth values are the two elements of the field; "and", "not", and the three polynomials
    Function.Bijective num ∧
    (∀ p q : Bool, num (p && q) = num p * num q ∧ num (!p) = 1 + num p ∧
      num (p || q) = num p + num q + num p * num q ∧
      num (!p || q) = 1 + num p + num p * num q ∧
      num (p ^^ q) = num p + num q) ∧
    -- squares are never needed
    (∀ a : ZMod 2, a ^ 2 = a) ∧
    ∀ n : ℕ,
      -- there are `2 ^ 2 ^ n` sets `S`, and as many tables
      Nat.card (Finset (Finset (Fin n))) = 2 ^ 2 ^ n ∧
      Nat.card ((Fin n → ZMod 2) → ZMod 2) = 2 ^ 2 ^ n ∧
      -- every table belongs to exactly one `S`
      Function.Bijective
        (fun (S : Finset (Finset (Fin n))) (x : Fin n → ZMod 2) => ∑ A ∈ S, ∏ i ∈ A, x i) ∧
      -- a sum that is not empty has the value 1 at the indicator of a smallest `A` in it
      ∀ S : Finset (Finset (Fin n)), S.Nonempty →
        (∃ A ∈ S, ∀ B ∈ S, A.card ≤ B.card) ∧
        ∀ A ∈ S, (∀ B ∈ S, A.card ≤ B.card) →
          ∑ B ∈ S, ∏ i ∈ B, (if i ∈ A then (1 : ZMod 2) else 0) = 1 := by
  refine ⟨by decide, by decide, by decide, fun n => ⟨?_, ?_, ?_, fun S hS =>
    ⟨Finset.exists_min_image S Finset.card hS, fun A hA h => table_indicator S hA h⟩⟩⟩
  · rw [Nat.card_eq_fintype_card, card_sums]
  · rw [Nat.card_eq_fintype_card, card_tables]
  · exact (Fintype.bijective_iff_injective_and_card (table (n := n))).2
      ⟨table_injective n, (card_sums n).trans (card_tables n).symm⟩

end Arche.Developments.FourCards.Claim6
