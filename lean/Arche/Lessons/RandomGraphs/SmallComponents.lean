import Mathlib
import Arche.Lessons.RandomGraphs.Transfer

/-! Auxiliary for `Giant`, Step 1: for `c < 1` all components have at most `K ln n` vertices. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.SmallComponents
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Trials Arche.Lessons.RandomGraphs.Exploration
open Arche.Lessons.RandomGraphs.Transfer

variable {V : Type} [Fintype V] [Nonempty V]

/-- Some vertex is active. -/
def Active (_ : ℕ) (σ : State V) : Prop := σ.1.Nonempty

/-- The component of `v` has at least `k` vertices only if there is an active vertex before each of
the first `k` steps; this probability is computed with trials. -/
lemma prob_size_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (v : V) (k : ℕ) :
    prob p (fun G : SimpleGraph V => k ≤ size G v) ≤ trial h0 h1 Active (start v) k := by
  rw [← transfer h0 h1]
  exact prob_mono h0 h1 fun G hG t ht => active_of_size G v hG t ht

/-- Then at least `k - 1` new vertices were found in the first `k` steps, so there were at least
`k - 1` successes. -/
lemma many_successes (v : V) {k : ℕ} (hk : 1 ≤ k) (ω : Rows V k)
    (h : Holds Active (fun t _ => rows ω t) (start v) k) : k - 1 ≤ ∑ t, #(ω t) := by
  have a := found_le (start_disjoint v) (rows ω) (k - 1) fun s hs => h s (by omega)
  have b : 1 ≤ #(run (fun t _ => rows ω t) (start v) (k - 1)).1 := card_pos.mpr (h (k - 1) (by omega))
  have c := (good (fun t _ => rows ω t) (start_disjoint v) (k - 1)).card
  have d : #(start v).2 + 1 = Fintype.card V := by
    rw [← start_card v, add_comm]; simp [start]
  rw [start_card] at c
  have e : ∑ s ∈ range (k - 1), #(rows ω s) ≤ ∑ t, #(ω t) := by
    calc ∑ s ∈ range (k - 1), #(rows ω s) ≤ ∑ s ∈ range k, #(rows ω s) :=
          sum_le_sum_of_subset (range_subset_range.mpr (Nat.sub_le _ _))
      _ = ∑ t : Fin k, #(rows ω t) := (Fin.sum_univ_eq_sum_range (fun s => #(rows ω s)) k).symm
      _ = _ := sum_congr rfl fun t _ => by rw [rows, dite_eq_left t.2]
  omega

omit [Nonempty V] in
/-- Markov's inequality for `t ^ B`, where `B` is the number of successes in `k n` trials. -/
lemma tail {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 1 ≤ t) (k j : ℕ) :
    Space.P (Trials.law h0 h1 V k) (fun ω => j ≤ ∑ s, #(ω s)) ≤
      Real.exp (p * (t - 1) * (Fintype.card V * k)) / t ^ j := by
  have pos : 0 < t ^ j := by positivity
  have m : Space.P (Trials.law h0 h1 V k) (fun ω => j ≤ ∑ s, #(ω s)) ≤
      Space.E (Trials.law h0 h1 V k) (fun ω => t ^ (∑ s, #(ω s))) / t ^ j := by
    refine le_trans (Space.eventMono _ (B := fun ω => t ^ j ≤ t ^ (∑ s, #(ω s))) fun ω h =>
      pow_le_pow_right₀ ht h) ?_
    exact Deviations.markov _ _ (fun ω => by positivity) pos
  refine m.trans (div_le_div_of_nonneg_right ?_ pos.le)
  simp_rw [← prod_pow_eq_pow_sum]
  rw [E_prod h0 h1 fun _ M => t ^ #M]
  simp_rw [row_pow]
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have b : 1 - p + p * t ≤ Real.exp (p * (t - 1)) := by
    have := Real.add_one_le_exp (p * (t - 1)); linarith
  refine (pow_le_pow_left₀ (by nlinarith) b _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1; push_cast; ring

/-- `α = c - 1 - ln c`. -/
def α (c : ℝ) : ℝ := c - 1 - Real.log c

lemma α_pos {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : 0 < α c := by
  have := Real.log_lt_sub_one_of_pos h0 h1.ne
  unfold α; linarith

/-- The component of `v` has at least `k` vertices with a probability of at most
`exp (-α k) / c`. -/
lemma prob_size {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (v : V) {k : ℕ} (hk : 1 ≤ k) :
    prob (c / Fintype.card V) (fun G : SimpleGraph V => k ≤ size G v) ≤
      1 / c * Real.exp (-(α c * k)) := by
  have n1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have p0 : 0 ≤ c / Fintype.card V := by positivity
  have p1 : c / Fintype.card V ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine (prob_size_le p0 p1 v k).trans ((Space.eventMono _ fun ω h =>
    many_successes v hk ω h).trans ((tail p0 p1 (one_le_one_div h0 h1.le) k (k - 1)).trans_eq ?_))
  have e : c / Fintype.card V * (1 / c - 1) * (Fintype.card V * k) = k * (1 - c) := by
    field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have l : Real.exp (-(α c * (m + 1 : ℕ))) =
      Real.exp ((m + 1 : ℕ) * (1 - c)) * c ^ (m + 1) := by
    rw [← Real.exp_log (pow_pos h0 (m + 1)), Real.log_pow, ← Real.exp_add]
    congr 1; unfold α; ring
  rw [e, l, Nat.add_sub_cancel, pow_succ, one_div_pow]
  field_simp

/-- Step 1: with a probability of at least `1 - 1 / (c n)` no component has `2 ln n / α` or more
vertices. -/
lemma none_large {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {k : ℕ} (hk : 1 ≤ k)
    (h : 2 * Real.log (Fintype.card V) / α c ≤ k) :
    prob (c / Fintype.card V) (fun G : SimpleGraph V => ∃ v, k ≤ size G v) ≤
      1 / (c * Fintype.card V) := by
  have n1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have p0 : 0 ≤ c / Fintype.card V := by positivity
  have p1 : c / Fintype.card V ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have b : 1 / c * Real.exp (-(α c * k)) ≤ 1 / (c * (Fintype.card V : ℝ) ^ 2) := by
    rw [div_le_iff₀' (α_pos h0 h1)] at h
    have : Real.exp (-(α c * k)) ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
      rw [← Real.exp_log (show (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 by positivity), ← Real.exp_neg,
        Real.log_pow]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
  have u := prob_exists_le (V := V) p0 p1 univ fun v G => k ≤ size G v
  simp only [mem_univ, true_and] at u
  refine u.trans ((sum_le_sum fun v _ => (prob_size h0 h1 v hk).trans b).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Arche.Lessons.RandomGraphs.SmallComponents
