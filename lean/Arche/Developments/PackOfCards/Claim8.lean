import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter
open scoped Topology Nat

namespace Arche.Developments.PackOfCards.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.series.stirling.pack-of-cards`, stated in the problem
"Two averages".
-/

lemma factorial_eq {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) = R n * (√n * ((n : ℝ) / exp 1) ^ n) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold R
  field_simp

lemma R_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ R n ∧ R n ≤ exp 1 := by
  rw [R_eq n hn]
  have a := A_lower 1 n le_rfl hn
  rw [A_one] at a
  norm_num at a
  refine ⟨one_le_exp (by linarith), exp_le_exp.2 ?_⟩
  rcases hn.eq_or_lt with rfl | h
  · rw [A_one]; norm_num
  · linarith [A_anti le_rfl h, A_one]

/-- The quotient of the geometric and the arithmetic average of `1, ..., n`. -/
lemma averages : Tendsto (fun n : ℕ => (n ! : ℝ) ^ (1 / (n : ℝ)) / (((n : ℝ) + 1) / 2))
    atTop (𝓝 (2 / exp 1)) := by
  have z : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have a : Tendsto (fun n : ℕ => R n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa using R_limit.rpow z (Or.inl (by positivity))
  have b : Tendsto (fun n : ℕ => √((n : ℝ) ^ (1 / (n : ℝ)))) atTop (𝓝 1) := by
    simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).sqrt
  have c : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have l := ((a.mul b).mul c).mul_const (2 / exp 1)
  simp only [one_mul] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have root : (((n : ℝ) / exp 1) ^ n) ^ (1 / (n : ℝ)) = n / exp 1 := by
    rw [one_div]
    exact pow_rpow_inv_natCast (by positivity) (by omega)
  have half : √(n : ℝ) ^ (1 / (n : ℝ)) = √((n : ℝ) ^ (1 / (n : ℝ))) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul n0.le, ← rpow_mul n0.le, mul_comm]
  rw [factorial_eq hn, mul_rpow (R_pos hn).le (by positivity),
    mul_rpow (by positivity) (by positivity), root, half]
  field_simp

/-- The terms, compared with a power of `n`. -/
lemma term (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) * exp n / (n : ℝ) ^ ((n : ℝ) + r) = R n * (n : ℝ) ^ (1 / 2 - r) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_natCast_mul, mul_one]
  rw [factorial_eq hn, rpow_add n0, rpow_natCast, rpow_sub n0, ← sqrt_eq_rpow, e, div_pow]
  field_simp

/-- The claim `m8`. The series begins with `n = 1`: its term number `k` is the one with
`n = k + 1`. -/
theorem certificate :
    Tendsto (fun n : ℕ => (n ! : ℝ) ^ (1 / (n : ℝ)) / (((n : ℝ) + 1) / 2)) atTop
      (𝓝 (2 / exp 1)) ∧
    2 / exp 1 < 1 ∧
    -- the arithmetic average, and for large `n` the geometric one is smaller
    (∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / n = ((n : ℝ) + 1) / 2) ∧
    (∀ᶠ n : ℕ in atTop, (n ! : ℝ) ^ (1 / (n : ℝ)) < ((n : ℝ) + 1) / 2) ∧
    -- the series
    (∀ r : ℝ, Summable (fun k : ℕ => ((k + 1)! : ℝ) * exp ((k + 1 : ℕ) : ℝ) /
      ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) + r)) ↔ 3 / 2 < r) := by
  have lt : 2 / exp 1 < 1 := by
    rw [div_lt_one (exp_pos _)]
    linarith [exp_one_gt_d9]
  refine ⟨averages, lt, ?_, ?_, ?_⟩
  · intro n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = m * (m + 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    rw [this]
    field_simp
  · filter_upwards [averages.eventually_lt_const lt] with n h
    rwa [div_lt_one (by positivity)] at h
  · intro r
    have t : ∀ k : ℕ, ((k + 1)! : ℝ) * exp ((k + 1 : ℕ) : ℝ) /
        ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) + r) =
        R (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 - r) := fun k => term r (by omega)
    simp only [t]
    have base : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (1 / 2 - r)) ↔ 3 / 2 < r := by
      rw [summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (1 / 2 - r)), summable_nat_rpow]
      constructor <;> intro h <;> linarith
    rw [← base]
    have pos : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 2 - r) := fun k => by positivity
    constructor
    · intro h
      refine h.of_nonneg_of_le pos fun k => ?_
      exact le_mul_of_one_le_left (pos k) (R_le (by omega)).1
    · intro h
      refine (h.mul_left (exp 1)).of_nonneg_of_le (fun k => ?_) fun k => ?_
      · exact mul_nonneg (R_pos (by omega)).le (pos k)
      · exact mul_le_mul_of_nonneg_right (R_le (by omega)).2 (pos k)

end Arche.Developments.PackOfCards.Claim8
