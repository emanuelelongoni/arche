import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! The exponential of a bounded operator as the mean of its powers under the Poisson distribution. -/

namespace Arche.Lessons.OperatorSemigroups.Shared

open Filter Topology
open scoped Nat

/-- The weight of `k` under the Poisson distribution with the mean `a`. -/
noncomputable def weight (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * (a ^ k / k !)

lemma weight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ weight a k := by
  unfold weight; positivity

lemma weight_total (a : ℝ) : HasSum (weight a) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma weight_first (a : ℝ) : HasSum (fun k : ℕ => weight a k * k) a := by
  rw [← hasSum_nat_add_iff' 1]
  convert (weight_total a).mul_left a using 1
  · funext k
    unfold weight
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

/-- The variance of the Poisson distribution with the mean `a` is `a`. -/
lemma weight_variance (a : ℝ) : HasSum (fun k : ℕ => weight a k * ((k : ℝ) - a) ^ 2) a := by
  have h2 : HasSum (fun k : ℕ => weight a k * (k * (k - 1))) (a ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    have h := (weight_total a).mul_left (a ^ 2)
    convert h using 1
    · funext k
      unfold weight
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp [Finset.sum_range_succ]
  convert (h2.add ((weight_first a).mul_left (1 - 2 * a))).add
    ((weight_total a).mul_left (a ^ 2)) using 1
  · funext k; ring
  · ring

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The series of the exponential, applied to a vector. -/
theorem exp_series (B : E →L[𝕜] E) (a : ℝ) (x : E) :
    HasSum (fun k : ℕ => ((a ^ k / k ! : ℝ) : 𝕜) • (B ^ k) x)
      (NormedSpace.exp ((a : 𝕜) • B) x) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) ((a : 𝕜) • B)).mapL
    (ContinuousLinearMap.apply 𝕜 E x)
  convert h using 1
  swap; · rfl
  funext k
  change _ = ((k ! : 𝕜)⁻¹) • (((a : 𝕜) • B) ^ k) x
  rw [smul_pow]
  change _ = ((k ! : 𝕜)⁻¹) • ((a : 𝕜) ^ k • (B ^ k) x)
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- `e^{a(C-1)} = e^{-a} e^{aC}`, applied to a vector and written as a series: the mean of the
powers of `C` with a random exponent of the Poisson distribution with the mean `a`. -/
theorem exp_mean (C : E →L[𝕜] E) (a : ℝ) (x : E) :
    HasSum (fun k => (weight a k : 𝕜) • (C ^ k) x)
      (NormedSpace.exp ((a : 𝕜) • (C - 1)) x) := by
  let _ : NormedAlgebra ℚ (E →L[𝕜] E) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  have split : NormedSpace.exp ((a : 𝕜) • (C - 1)) =
      ((Real.exp (-a) : ℝ) : 𝕜) • NormedSpace.exp ((a : 𝕜) • C) := by
    have e : (a : 𝕜) • (C - 1) = algebraMap 𝕜 (E →L[𝕜] E) (-(a : 𝕜)) + (a : 𝕜) • C := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]; abel
    rw [e, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def]
    congr 1
    rw [Real.exp_eq_exp_ℝ]
    have := NormedSpace.map_exp (algebraMap ℝ 𝕜) (by exact RCLike.continuous_ofReal) (-a)
    simpa using this.symm
  rw [split]
  convert (exp_series C a x).const_smul ((Real.exp (-a) : ℝ) : 𝕜) using 1
  funext k
  rw [smul_smul, weight]
  push_cast
  rfl

/-- The exponential `e^{a(C-1)}` is a contraction if `C` is one and `a ≥ 0`. -/
theorem exp_contraction (C : E →L[𝕜] E) (hC : ‖C‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    ‖NormedSpace.exp ((a : 𝕜) • (C - 1))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := (weight_total a).mul_right ‖x‖
  refine (exp_mean C a x).norm_le_of_bounded h fun k => ?_
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (weight_nonneg ha k)]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ha k)
  have := (C ^ k).le_opNorm x
  have p : ‖C ^ k‖ ≤ 1 := by
    rcases k with _ | k
    · exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' C k.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hC)
  nlinarith [norm_nonneg x]

end Arche.Lessons.OperatorSemigroups.Shared
