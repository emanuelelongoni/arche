import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Polar
import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero

/-! The obstruction on the unit ball applies in every direction, without assuming radial symmetry. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Capacity

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Polar Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero

def density3 (u : V 3 → ℝ) (x : V 3) := ‖fderiv ℝ u x‖ ^ 2

lemma slope_bound {r a b : ℝ} (hr : 0 < r) (ha : |a| ≤ b) :
    -2 * a + -1 / r ^ 2 ≤ r ^ 2 * b ^ 2 := by
  have hb : a ^ 2 ≤ b ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  calc
    _ ≤ r ^ 2 * a ^ 2 := by
      field_simp
      nlinarith [sq_nonneg (r ^ 2 * a + 1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)

lemma on_ray {u : V 3 → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (ho : ∀ t ∈ disc 3, u t = 1) (v : S) (hi : IntegrableOn (radial (density3 u) v) (Ioi 0)) :
    1 ≤ ∫ r in Ioi (0 : ℝ), radial (density3 u) v r := by
  have hv : ‖v.val‖ = 1 := by simp
  obtain ⟨s, hs⟩ := (show IsCompact (tsupport u) from hc).isBounded.subset_ball 0
  obtain ⟨R, hR⟩ := exists_gt (max (1:ℝ) s)
  obtain ⟨hR₁, hRs⟩ := max_lt_iff.mp hR
  have hp : 0 < R := zero_lt_one.trans hR₁
  have hz : u (R • v.val) = 0 := by
    by_contra hn
    have := hs (subset_closure (show R • v.val ∈ Function.support u from hn))
    rw [mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_of_nonneg hp.le] at this
    exact hRs.not_ge this.le
  have h1 := ho v.val (by simp [disc])
  let f := fun r : ℝ => -2 * u (r • v.val) + r⁻¹
  let g := fun r : ℝ => -2 * fderiv ℝ u (r • v.val) v.val + -1 / r ^ 2
  have der (r : ℝ) (hr : r ∈ uIcc 1 R) : HasDerivAt f (g r) r := by
    rw [uIcc_of_le hR₁.le] at hr
    have hr' := zero_lt_one.trans_le hr.1
    have line : HasDerivAt (fun t : ℝ => t • v.val) v.val r := by
      simpa using (hasDerivAt_id' r).smul_const v.val
    exact (((hu.differentiable one_ne_zero (r • v.val)).hasFDerivAt.comp_hasDerivAt r
      line).const_mul (-2)).add ((hasDerivAt_id' r).inv hr'.ne')
  have cf := hu.continuous_fderiv one_ne_zero
  have hg : IntervalIntegrable g volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR₁.le]
    have hn (r : ℝ) (hr : r ∈ Icc 1 R) : r ^ 2 ≠ 0 :=
      pow_ne_zero _ (zero_lt_one.trans_le hr.1).ne'
    unfold g
    exact (by fun_prop : Continuous (fun r : ℝ => -2 * fderiv ℝ u (r • v.val) v.val)
      ).continuousOn.add (continuousOn_const.div (continuous_id.pow 2).continuousOn hn)
  have he : Continuous (radial (density3 u) v) := by unfold radial density3; fun_prop
  calc
    _ ≤ f R - f 1 := by
      simp only [f, hz, one_smul, h1, inv_one]
      linarith [inv_pos.mpr hp]
    _ = ∫ r in (1:ℝ)..R, g r := (intervalIntegral.integral_eq_sub_of_hasDerivAt der hg).symm
    _ ≤ ∫ r in (1:ℝ)..R, radial (density3 u) v r := by
      apply intervalIntegral.integral_mono_on hR₁.le hg (he.intervalIntegrable ..)
      intro r hr
      have h := (fderiv ℝ u (r • v.val)).le_opNorm v.val
      rw [hv, mul_one, Real.norm_eq_abs] at h
      exact slope_bound (zero_lt_one.trans_le hr.1) h
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hR₁.le]
      apply setIntegral_mono_set hi (.of_forall fun r => mul_nonneg (sq_nonneg r) (sq_nonneg _))
      exact .of_forall fun r hr => zero_lt_one.trans hr.1

lemma sphere_area : (volume : Measure (V 3)).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [V, finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  norm_num
  ring

theorem lower {u : V 3 → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (ho : ∀ t ∈ disc 3, u t = 1) : 4 * Real.pi ≤ energy u := by
  have hi : Integrable (density3 u) := by
    refine ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport ?_
    exact Parts.sq_support (hc.fderiv ℝ).norm
  obtain ⟨hr, hv, he⟩ := polar hi
  unfold energy
  simp_rw [Parts.grad_norm]
  change 4 * Real.pi ≤ ∫ x, density3 u x
  rw [he, ← sphere_area]
  have h := integral_mono_ae (integrable_const 1) hv
    (hr.mono fun v hi => on_ray hu hc ho v hi)
  simpa only [integral_const, smul_eq_mul, mul_one] using h

lemma obstruction : ¬Cheap 3 := by
  intro h
  obtain ⟨_, hu, hc, ho, he⟩ := h (4 * Real.pi) (by positivity)
  exact (lower hu hc ho).not_gt he

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Capacity
