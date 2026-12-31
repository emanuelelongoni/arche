import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Cutoff

def twoDimensionalCone (n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (1 - ‖x‖ / n)

def oneDimensionalHill (n : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 1 else max 0 (1 - (|x| - 1) / n)

private def ramp {E : Type*} [Norm E] (a n : ℝ) (x : E) : ℝ :=
  if ‖x‖ ≤ a then 1 else max 0 (1 - (‖x‖ - a) / n)

private theorem energy_ramp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (a n : ℝ) (ha : 0 ≤ a) (hn : 0 < n) :
    (∫ x : E, ‖fderiv ℝ (ramp a n) x‖ ^ 2) =
      (volume (ball (0 : E) (a + n) \ closedBall 0 a)).toReal * n⁻¹ ^ 2 := by
  let annulus : Set E := ball 0 (a + n) \ closedBall 0 a
  have hm : MeasurableSet annulus := measurableSet_ball.diff measurableSet_closedBall
  rw [← smul_eq_mul, ← Measure.real, ← integral_indicator_const _ hm]
  apply integral_congr_ae
  have avoid (r : ℝ) : ∀ᵐ x : E ∂volume, ‖x‖ ≠ r := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using
      (Measure.addHaar_sphere (volume : Measure E) 0 r)
  filter_upwards [avoid a, avoid (a + n)] with x hxa hxb
  have mem : x ∈ annulus ↔ a < ‖x‖ ∧ ‖x‖ < a + n := by
    simp [annulus, and_comm]
  have nbhd_lt (r : ℝ) (hx : ‖x‖ < r) : ∀ᶠ y in 𝓝 x, ‖y‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  have nbhd_gt (r : ℝ) (hx : r < ‖x‖) : ∀ᶠ y in 𝓝 x, r < ‖y‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  rcases lt_or_gt_of_ne hxa with h | h
  · have eq : ramp a n =ᶠ[𝓝 x] Function.const E (1 : ℝ) := by
      filter_upwards [nbhd_lt a h] with y hy using ite_eq_left hy.le
    simp [eq.fderiv_eq, indicator_of_notMem (fun hx => (mem.mp hx).1.not_gt h)]
  rcases lt_or_gt_of_ne hxb with h' | h'
  · have eq : ramp a n =ᶠ[𝓝 x] fun y : E => 1 - (‖y‖ - a) / n := by
      filter_upwards [nbhd_gt a h, nbhd_lt (a+n) h'] with y hl hu
      rw [ramp, ite_eq_right hl.not_ge, max_eq_right]
      exact sub_nonneg.mpr ((div_le_iff₀ hn).2 (by linarith))
    have hx : x ≠ 0 := by
      intro hx
      simp only [hx, norm_zero] at h
      linarith
    have dn : DifferentiableAt ℝ (fun y : E => ‖y‖) x := by
      exact (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
    rw [eq.fderiv_eq, indicator_of_mem (mem.mpr ⟨h, h'⟩)]
    have hd :
        HasFDerivAt (fun y : E => (1 : ℝ) - (‖y‖ - a) / n)
          (-n⁻¹ • fderiv ℝ (fun y : E => ‖y‖) x) x := by
      have hf := (dn.hasFDerivAt.sub_const a).const_smul (-n⁻¹)
      convert hf.const_add 1 using 1
      ext y
      simp [div_eq_mul_inv]
      ring
    rw [hd.fderiv, norm_smul, norm_fderiv_norm dn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · have eq : ramp a n =ᶠ[𝓝 x] Function.const E (0 : ℝ) := by
      filter_upwards [nbhd_gt (a+n) h'] with y hy
      have hflat : 1 - (‖y‖ - a) / n ≤ 0 :=
        sub_nonpos.mpr ((le_div_iff₀ hn).2 (by linarith))
      simp [ramp, show ¬ ‖y‖ ≤ a by linarith, max_eq_left hflat]
    simp [eq.fderiv_eq, indicator_of_notMem (fun hx => (mem.mp hx).2.not_gt h')]

private theorem cone_ramp (n : ℝ) : twoDimensionalCone n = ramp 0 n := by
  funext x
  by_cases hx : ‖x‖ ≤ 0
  · simp [twoDimensionalCone, ramp, le_antisymm hx (norm_nonneg x)]
  · simp [twoDimensionalCone, ramp, hx]

private theorem plane_volume (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 2)) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_ball]
  simp [Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r)]

private theorem norm_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient]
  exact ((InnerProductSpace.toDual ℝ E).norm_map _).symm

theorem cone_energy (n : ℝ) (hn : 0 < n) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient (twoDimensionalCone n) x‖ ^ 2) =
      Real.pi := by
  simp only [norm_gradient_eq]
  rw [cone_ramp, energy_ramp 0 n le_rfl hn, zero_add]
  have hdiff : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) n \ closedBall 0 0) =
      volume (ball (0 : EuclideanSpace ℝ (Fin 2)) n) := by
    rw [closedBall_zero, measure_sdiff_null (measure_singleton 0)]
  rw [hdiff, plane_volume n hn.le, ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem hill_energy (n : ℝ) (hn : 0 < n) :
    (∫ x : ℝ, ‖gradient (oneDimensionalHill n) x‖ ^ 2) = 2 / n := by
  simp only [norm_gradient_eq]
  change (∫ x : ℝ, ‖fderiv ℝ (ramp 1 n) x‖ ^ 2) = 2 / n
  rw [energy_ramp 1 n (by norm_num) hn]
  have hsub : closedBall (0 : ℝ) 1 ⊆ ball 0 (1 + n) := by
    intro x hx
    simp only [mem_closedBall, mem_ball] at *
    linarith
  rw [← Measure.real, measureReal_sdiff hsub measurableSet_closedBall,
    Real.volume_real_closedBall (by norm_num), Real.volume_real_ball (by linarith)]
  field_simp
  ring

theorem certificate (n : ℝ) (hn : 0 < n) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient (twoDimensionalCone n) x‖ ^ 2) = Real.pi ∧
    (∫ x : ℝ, ‖gradient (oneDimensionalHill n) x‖ ^ 2) = 2 / n :=
  ⟨cone_energy n hn, hill_energy n hn⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Cutoff
