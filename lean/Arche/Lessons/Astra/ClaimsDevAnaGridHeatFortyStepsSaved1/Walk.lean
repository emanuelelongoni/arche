import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Walk

open Finset
noncomputable section

def S (f : ℤ → ℝ) (j : ℤ) := (f (j - 1) + f (j + 1)) / 2

/-- A path is the set of tosses which turned up heads, indexed from zero. -/
def X (n : ℕ) (t : Finset ℕ) : ℤ :=
  ∑ i ∈ range n, if i ∈ t then (1 : ℤ) else -1

/-- Product of n fair coins: every subset has mass (1/2)^n. -/
def expectation (n : ℕ) (g : Finset ℕ → ℝ) :=
  (1 / 2 : ℝ) ^ n * ∑ t ∈ (range n).powerset, g t

lemma displacement {n : ℕ} {t : Finset ℕ} (ht : t ∈ (range n).powerset) :
    X n t = 2 * t.card - (n : ℤ) := by
  have he : {i ∈ range n | i ∈ t} = t := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_powerset.mp ht hi)
  unfold X
  have h (i : ℕ) : (if i ∈ t then (1 : ℤ) else -1) =
      2 * (if i ∈ t then (1 : ℤ) else 0) - 1 := by
    by_cases hi : i ∈ t <;> simp [hi]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, he]
  simp

private lemma all_paths (f : ℤ → ℝ) (n : ℕ) (j : ℤ) :
    S^[n] f j = (1 / 2 : ℝ) ^ n *
      ∑ t ∈ (range n).powerset, f (j + 2 * t.card - (n : ℤ)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S, ih, ih, range_add_one,
      sum_powerset_insert (notMem_range_self)]
    have left :
        (∑ t ∈ (range n).powerset, f (j + 2 * t.card - ((n + 1 : ℕ) : ℤ))) =
        ∑ t ∈ (range n).powerset, f (j - 1 + 2 * t.card - (n : ℤ)) := by
      apply sum_congr rfl
      intro t _
      congr 1
      omega
    have right :
        (∑ t ∈ (range n).powerset, f (j + 2 * (insert n t).card - ((n + 1 : ℕ) : ℤ))) =
        ∑ t ∈ (range n).powerset, f (j + 1 + 2 * t.card - (n : ℤ)) := by
      apply sum_congr rfl
      intro t ht
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) notMem_range_self)]
      congr 1
      omega
    rw [left, right, pow_succ]
    ring

theorem average (f : ℤ → ℝ) (n : ℕ) (j : ℤ) :
    S^[n] f j = (1 / 2 : ℝ) ^ n *
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * f (j + 2 * i - (n : ℤ)) ∧
    S^[n] f j = expectation n (fun t => f (j + X n t)) := by
  rw [all_paths]
  constructor
  · have h := sum_powerset_apply_card (x := range n)
      (fun i => f (j + 2 * i - (n : ℤ)))
    simp only [card_range, nsmul_eq_mul] at h
    rw [h]
  · unfold expectation
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [displacement ht]
    congr 1
    ring

private lemma square (n : ℕ) (j : ℤ) :
    S^[n] (fun x => (x : ℝ) ^ 2) j = (j : ℝ) ^ 2 + n := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S, ih, ih]
    push_cast
    ring

theorem second_moment (n : ℕ) :
    expectation n (fun t => (X n t : ℝ) ^ 2) = n := by
  have h := (average (fun x => (x : ℝ) ^ 2) n 0).2.symm
  rw [square] at h
  simpa using h

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Walk
