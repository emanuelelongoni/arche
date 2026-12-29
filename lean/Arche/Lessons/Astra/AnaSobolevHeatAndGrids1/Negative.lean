import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PolarEnergy
import TauCeti.Analysis.Complex.Laurent.Basic

/-! Each individual negative Laurent mode already costs infinite energy. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Negative

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Sector PolarEnergy TauCeti
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open Real (circleAverage)


variable {f : ℂ → ℂ} {r R : ℝ}

lemma coeff_average (f : ℂ → ℂ) (p : 0 < r) (k : ℕ) :
    circleLaurentCoeff f 0 r (-((k : ℤ) + 1)) =
      circleAverage (fun z => z ^ (k + 1) * f z) 0 r := by
  rw [circleLaurentCoeff_def, Real.circleAverage_eq_circleIntegral p.ne']
  congr 1
  apply circleIntegral.integral_congr p.le
  intro z hz
  have n : z ≠ 0 := norm_pos_iff.mp (p.trans_eq ((show ‖z‖ = _ by simpa [mem_sphere] using hz)).symm)
  simp only [sub_zero, neg_neg, add_sub_cancel_right, zpow_natCast, smul_eq_mul, pow_succ]
  field_simp

lemma coeff_bound (f : ℂ → ℂ) (p : 0 < r) (k : ℕ) :
    ‖circleLaurentCoeff f 0 r (-((k : ℤ) + 1))‖ ≤
      r ^ (k + 1) * circleAverage (fun z => ‖f z‖) 0 r := by
  rw [coeff_average f p k]
  apply Real.norm_circleAverage_le_circleAverage_norm.trans
  rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
  apply le_of_eq
  apply Real.circleAverage_congr_sphere
  intro z hz
  dsimp only
  rw [norm_mul, norm_pow, (show ‖z‖ = |r| by simpa [mem_sphere] using hz), abs_of_pos p, smul_eq_mul]

lemma mode_le (p : 0 < r) (l : r ≤ 1) (c : ContinuousOn f (sphere 0 r)) (k : ℕ) :
    ‖circleLaurentCoeff f 0 r (-((k : ℤ) + 1))‖ ^ 2 * r⁻¹ ≤
      r * circleAverage (fun z => ‖f z‖ ^ 2) 0 r := by
  have m := pow_le_pow_left₀ (norm_nonneg _) (coeff_bound f p k) 2
  have t := average_sq (R := r) (g := fun z => ‖f z‖) (by rw [abs_of_pos p]; exact c.norm)
  rw [mul_pow] at m
  rw [← div_eq_mul_inv, div_le_iff₀ p]
  apply m.trans
  rw [mul_right_comm r, ← sq]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by rw [pow_succ]; exact mul_le_of_le_one_left p.le (pow_le_one₀ p.le l)) 2)
    t (sq_nonneg _) (sq_nonneg _)

/-- It suffices to keep the chosen Fourier mode in the angular L² sum.
For degree -(k+1), the radial weight r^(-2k-1) dominates 1/r below 1. -/
theorem vanishes (p : 0 < R) (c : ContinuousOn f (disc R))
    (h : IntegrableOn (fun z => ‖f z‖ ^ 2) (disc R))
    (k : ℕ) {a : ℂ} (e : ∀ r ∈ Ioo (0 : ℝ) R,
      circleLaurentCoeff f 0 r (-((k : ℤ) + 1)) = a) : a = 0 := by
  let b := min R 1
  have bp : 0 < b := lt_min p one_pos
  have j := (polar h).mono_set (Ioo_subset_Ioo le_rfl (min_le_left R 1))
  have g : IntegrableOn (fun r : ℝ => ‖a‖ ^ 2 * r⁻¹) (Ioo 0 b) := by
    refine Integrable.mono' j (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have r0 : 0 < r := hr.1
    have s := lt_min_iff.mp hr.2
    have m : sphere (0 : ℂ) r ⊆ disc R := by
      intro z hz
      have ez := (show ‖z‖ = r by simpa [mem_sphere] using hz)
      exact ⟨mem_ball_zero_iff.mpr (ez.trans_lt s.1),
        norm_pos_iff.mp (r0.trans_eq ez.symm)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← e r ⟨r0,s.1⟩]
    exact mode_le r0 s.2.le (c.mono m) k
  by_contra n
  have m : ‖a‖ ^ 2 ≠ 0 := by positivity
  have i : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 b) := by
    apply (g.const_mul (‖a‖ ^ 2)⁻¹).congr
    filter_upwards with x
    rw [Real.rpow_neg_one, ← mul_assoc, inv_mul_cancel₀ m, one_mul]
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff bp).mp i)

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Negative
