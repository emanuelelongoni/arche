import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheGenerousBank.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.series.e.the-generous-bank`, stated in the section
"Paid one more time".
-/

open Filter Topology Finset

/-- What one coin becomes if the interest of a hundred per cent is paid in `n` equal parts. -/
noncomputable def x (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ n

/-- The same with one factor more. -/
noncomputable def y (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ (n + 1)

/-- The inequality of the means, for the product itself: the product of `n` positive numbers is at
most the `n`th power of their mean, and equal to it only if all the numbers are equal to the
mean. -/
theorem means {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, a i ≤ ((∑ i, a i) / n) ^ n ∧
      (∏ i, a i = ((∑ i, a i) / n) ^ n ↔ ∀ i, a i = (∑ i, a i) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : ℝ := (∑ i, a i) / n with hA
  have pA : 0 < A := div_pos (sum_pos (fun i _ => ha i) univ_nonempty) hn'
  have total : ∏ i, A * Real.exp (a i / A - 1) = A ^ n := by
    rw [prod_mul_distrib, ← Real.exp_sum, sum_sub_distrib, ← sum_div]
    have : (∑ i, a i) / A = n := by
      rw [hA]
      have : (∑ i, a i) ≠ 0 := (sum_pos (fun i _ => ha i) univ_nonempty).ne'
      field_simp
    simp [this]
  have one (i : Fin n) : a i ≤ A * Real.exp (a i / A - 1) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a i / A - 1)) pA.le
    rwa [sub_add_cancel, mul_div_cancel₀ _ pA.ne'] at h
  have le : ∏ i, a i ≤ A ^ n :=
    total ▸ prod_le_prod₀ (fun i _ => (ha i).le) fun i _ => one i
  refine ⟨le, fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have strict : a j < A * Real.exp (a j / A - 1) := by
    have h0 : a j / A - 1 ≠ 0 := by
      intro h0
      exact hj ((div_eq_one_iff_eq pA.ne').1 (by linarith))
    have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp h0) pA
    rwa [sub_add_cancel, mul_div_cancel₀ _ pA.ne'] at h
  have := prod_lt_prod₀ (fun i _ => ha i) (fun i _ => one i) ⟨j, mem_univ j, strict⟩
  rw [total] at this
  exact this.ne h

/-- `n` factors `a` and one factor `1`: their product is less than the power of their mean, if `a`
is not 1. -/
theorem one_more {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) :
    a ^ n * 1 < ((n * a + 1) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  let f : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => a
  have sum : ∑ i, f i = n * a + 1 := by simp [f, Fin.sum_univ_succ, add_comm]
  have prod : ∏ i, f i = a ^ n * 1 := by simp [f, Fin.prod_univ_succ]
  obtain ⟨le, eq⟩ := means (n := n + 1) (by omega) f
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [f, ha])
  rw [sum, prod] at le eq
  refine lt_of_le_of_ne le fun h => h1 ?_
  have h2 := eq.1 h
  have e0 : f 0 = 1 := rfl
  have e1 : f (Fin.succ ⟨0, hn⟩) = a := rfl
  rw [← e1, h2, ← h2 0, e0]

theorem x_rises {n : ℕ} (hn : 1 ≤ n) : x n < x (n + 1) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have h := one_more hn (a := 1 + 1 / (n : ℝ)) (by positivity)
    (by have : 0 < 1 / (n : ℝ) := by positivity
        linarith)
  have mean : (n * (1 + 1 / (n : ℝ)) + 1) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rwa [mean, mul_one] at h

theorem inv_y {n : ℕ} (hn : 1 ≤ n) : 1 / y n = (n / (n + 1 : ℝ)) ^ (n + 1) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [y, one_div, ← inv_pow]
  congr 1
  field_simp

theorem inv_y_rises {n : ℕ} (hn : 1 ≤ n) : 1 / y n < 1 / y (n + 1) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have h := one_more (n := n + 1) (by omega) (a := n / (n + 1 : ℝ)) (by positivity)
    (by intro h; rw [div_eq_one_iff_eq (by positivity)] at h; linarith)
  have mean : (((n + 1 : ℕ) : ℝ) * (n / (n + 1 : ℝ)) + 1) / ((n + 1 + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
    push_cast; field_simp
  rwa [mean, mul_one, ← inv_y hn, ← inv_y (by omega)] at h

theorem y_pos (n : ℕ) : 0 < y n := by unfold y; positivity

theorem y_falls {n : ℕ} (hn : 1 ≤ n) : y (n + 1) < y n :=
  (one_div_lt_one_div (y_pos n) (y_pos _)).1 (inv_y_rises hn)

theorem gap (n : ℕ) : y n - x n = x n / n := by unfold y x; rw [pow_succ]; ring

theorem x_le {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : x n ≤ x m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (x_rises (hn.trans hk)).le

theorem y_le {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : y m ≤ y n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (y_falls (hn.trans hk)).le.trans ih

theorem x_lt_y {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : x n < y m := by
  have pos : (0 : ℝ) < max n m := by exact_mod_cast hn.trans (le_max_left n m)
  have mid : x (max n m) < y (max n m) := by
    have px : 0 < x (max n m) := by unfold x; positivity
    have := gap (max n m)
    have : 0 < x (max n m) / ((max n m : ℕ) : ℝ) := div_pos px (by exact_mod_cast pos)
    linarith
  exact (x_le hn (le_max_left _ _)).trans_lt (mid.trans_le (y_le hm (le_max_right _ _)))

theorem gap_lt {n : ℕ} (hn : 1 ≤ n) : y n - x n < 4 / n := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gap]
  have : y 1 = 4 := by norm_num [y]
  exact div_lt_div_of_pos_right (this ▸ x_lt_y hn le_rfl) pn

theorem x_tendsto : Tendsto x atTop (𝓝 (Real.exp 1)) := Real.tendsto_one_add_div_pow_exp 1

theorem y_tendsto : Tendsto y atTop (𝓝 (Real.exp 1)) := by
  have g : Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => ?_)
      ((eventually_ge_atTop 1).mono fun n hn => (gap_lt hn).le)
      (tendsto_const_div_atTop_nhds_zero_nat 4)
    rw [gap]; unfold x; positivity
  simpa using g.add x_tendsto

/-- The claim `m1`. -/
theorem certificate :
    -- the inequality of the means, with equality only for equal numbers
    (∀ (n : ℕ) (a : Fin n → ℝ), 1 ≤ n → (∀ i, 0 < a i) → ∏ i, a i ≤ ((∑ i, a i) / n) ^ n ∧
      (∏ i, a i = ((∑ i, a i) / n) ^ n ↔ ∀ i, a i = (∑ i, a i) / n)) ∧
    -- the mean of `n` factors `1 + 1/n` and one factor 1, and what the inequality gives
    (∀ n : ℕ, 1 ≤ n →
      (n * (1 + 1 / (n : ℝ)) + 1) / (n + 1) = 1 + 1 / (n + 1) ∧
      x n = (1 + 1 / (n : ℝ)) ^ n * 1 ∧ x n < x (n + 1)) ∧
    -- the mean of `n + 1` factors `n/(n + 1)` and one factor 1, and what the inequality gives
    (∀ n : ℕ, 1 ≤ n →
      ((n + 1) * (n / (n + 1 : ℝ)) + 1) / (n + 2) = (n + 1) / (n + 2) ∧
      1 / y n = (n / (n + 1 : ℝ)) ^ (n + 1) * 1 ∧
      1 / y n < ((n + 1) / (n + 2 : ℝ)) ^ (n + 2) ∧
      ((n + 1) / (n + 2 : ℝ)) ^ (n + 2) = 1 / y (n + 1) ∧ y (n + 1) < y n) ∧
    -- every `x` is below every `y`, for example below `y 1 = 4`
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → x n < y m) ∧ y 1 = 4 ∧
    -- the gap
    (∀ n : ℕ, 1 ≤ n → y n - x n = x n / n ∧ y n - x n < 4 / n) ∧
    -- both have the limit `e`
    Tendsto x atTop (𝓝 (Real.exp 1)) ∧ Tendsto y atTop (𝓝 (Real.exp 1)) := by
  refine ⟨fun n a hn ha => means hn a ha, fun n hn => ?_, fun n hn => ?_,
    fun n m hn hm => x_lt_y hn hm, by norm_num [y], fun n hn => ⟨gap n, gap_lt hn⟩,
    x_tendsto, y_tendsto⟩
  · have pn : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by field_simp, by rw [mul_one, x], x_rises hn⟩
  · have pn : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ((n + 1) / (n + 2 : ℝ)) ^ (n + 2) = 1 / y (n + 1) := by
      rw [inv_y (by omega)]
      push_cast
      congr 2
      ring
    refine ⟨by field_simp, by rw [mul_one, inv_y hn], ?_, e, y_falls hn⟩
    rw [e]
    exact inv_y_rises hn

end Arche.Developments.TheGenerousBank.Claim1
