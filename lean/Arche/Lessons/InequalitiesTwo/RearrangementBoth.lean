import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic
import Arche.Lessons.Inequalities.Rearrangement

namespace Arche.Lessons.InequalitiesTwo.RearrangementBoth
open Finset
open Arche.Lessons.Inequalities.Rearrangement (rearrange)

variable {n : ℕ} {a b : Fin n → ℝ}

/-- Step 1. Exchange the values of `σ` at a bad pair, and use the known upper bound. -/
lemma badPair (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : a i < a j) (hσ : b (σ j) < b (σ i)) :
    ∑ k, a k * b (σ k) < ∑ k, a k * b k := by
  let τ := (Equiv.swap i j).trans σ
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have τi : τ i = σ j := by simp [τ]
  have τj : τ j = σ i := by simp [τ]
  have off (k) (hi : k ≠ i) (hj : k ≠ j) : τ k = σ k := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have diff : ∑ k, a k * b (τ k) - ∑ k, a k * b (σ k) = (a j - a i) * (b (σ i) - b (σ j)) := by
    rw [← sum_sub_distrib, ← sum_subset (subset_univ {i, j}), sum_pair ne, τi, τj]
    · ring
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [off k hk.1 hk.2, sub_self]
  have pos := mul_pos (sub_pos.mpr hij) (sub_pos.mpr hσ)
  linarith [rearrange a b ha hb τ]

/-- Step 2. Without a bad pair both lists are sorted by the same list of indices. -/
lemma noBadPair (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n))
    (h : ¬ ∃ i j, a i < a j ∧ b (σ j) < b (σ i)) :
    ∑ k, a k * b (σ k) = ∑ k, a k * b k := by
  -- the indices by increasing `a i`, and for equal `a i` by increasing `b (σ i)`
  let key : Fin n → ℝ ×ₗ ℝ := fun i => toLex (a i, b (σ i))
  let τ := Tuple.sort key
  have lex {k l : Fin n} (kl : k ≤ l) :
      a (τ k) < a (τ l) ∨ a (τ k) = a (τ l) ∧ b (σ (τ k)) ≤ b (σ (τ l)) :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort key kl)
  have first : Monotone (a ∘ τ) := fun k l kl => (lex kl).elim le_of_lt fun e => e.1.le
  have second : Monotone (b ∘ (τ.trans σ)) := fun k l kl =>
    (lex kl).elim (fun lt => le_of_not_gt fun bad => h ⟨_, _, lt, bad⟩) fun e => e.2
  -- an increasing list with the same entries is the same list
  have A : a ∘ τ = a := Tuple.unique_monotone (τ := Equiv.refl _) first ha
  have B : b ∘ (τ.trans σ) = b := Tuple.unique_monotone (τ := Equiv.refl _) second hb
  rw [← Equiv.sum_comp τ]
  exact sum_congr rfl fun k _ => congrArg₂ (· * ·) (congrFun A k) (congrFun B k)

/-- The upper bound with its case of equality. -/
lemma upper (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i, a i * b (σ i) ≤ ∑ i, a i * b i ∧
    (∑ i, a i * b (σ i) = ∑ i, a i * b i ↔ ¬ ∃ i j, a i < a j ∧ b (σ j) < b (σ i)) :=
  ⟨rearrange a b ha hb σ, fun e ⟨_, _, hij, hσ⟩ => (badPair ha hb σ hij hσ).ne e,
    noBadPair ha hb σ⟩

/-- ana.inequalities-two.rearrangement.proof. The index `n + 1 - i` is `Fin.rev i`. -/
theorem both (_hn : 1 ≤ n) (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) :
    (∑ i, a i * b i.rev ≤ ∑ i, a i * b (σ i) ∧ ∑ i, a i * b (σ i) ≤ ∑ i, a i * b i) ∧
    (∑ i, a i * b (σ i) = ∑ i, a i * b i ↔ ¬ ∃ i j, a i < a j ∧ b (σ i) > b (σ j)) ∧
    (∑ i, a i * b i.rev = ∑ i, a i * b (σ i) ↔ ¬ ∃ i j, a i < a j ∧ b (σ i) < b (σ j)) := by
  -- Step 3. The negative numbers in the opposite order.
  let b' : Fin n → ℝ := fun i => -b i.rev
  have hb' : Monotone b' := fun i j h => neg_le_neg (hb (Fin.rev_le_rev.mpr h))
  let σ' := σ.trans Fin.revPerm
  have eq (i) : b' (σ' i) = -b (σ i) := by simp [b', σ']
  obtain ⟨le, iff⟩ := upper ha hb' σ'
  simp only [eq, b', mul_neg, sum_neg_distrib, neg_le_neg_iff, neg_inj, neg_lt_neg_iff] at le iff
  exact ⟨⟨le, (upper ha hb σ).1⟩, (upper ha hb σ).2, eq_comm.trans iff⟩

/-- The six sums of the example `a = b = (1, 2, 3)`. -/
theorem example_sums :
    (univ : Finset (Equiv.Perm (Fin 3))).val.map
      (fun σ => ∑ i : Fin 3, (i.val + 1) * ((σ i).val + 1)) = {10, 11, 11, 13, 13, 14} := by
  decide

end Arche.Lessons.InequalitiesTwo.RearrangementBoth

