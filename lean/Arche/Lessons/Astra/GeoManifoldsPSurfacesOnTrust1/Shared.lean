import Mathlib
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Shared
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rho (φ : E → ℝ) (x : E) :=
  1 + ‖x‖^2 * (∫ t in (0:ℝ)..1, (φ (t • x))⁻¹)^2

lemma pos (φ : E → ℝ) (x : E) : 0 < rho φ x := by unfold rho; positivity

lemma scale (φ : E → ℝ) (x : E) (s : ℝ) :
    rho φ (s • x) = 1 + ‖x‖^2 * (∫ t in (0:ℝ)..s, (φ (t • x))⁻¹)^2 := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t : ℝ => (φ (t • x))⁻¹) s
  simp only [zero_mul, one_mul, smul_eq_mul, mul_smul] at h
  rw [rho, ← h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma mono (φ : E → ℝ) (hφ : Continuous φ) (x : E)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, 0 < φ (t • x)) :
    MonotoneOn (fun s : ℝ => rho φ (s • x)) (Icc 0 1) := by
  intro a ha b hb hab
  simp only [scale]
  have hc : ContinuousOn (fun t : ℝ => (φ (t • x))⁻¹) (Icc 0 1) :=
    (hφ.comp (continuous_id.smul continuous_const)).continuousOn.inv₀ (fun t ht => (hx t ht).ne')
  have p (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (inv_pos.mpr (hx t ht)).le
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (intervalIntegral.integral_nonneg ha.1 (fun t ht => p t ⟨ht.1,ht.2.trans ha.2⟩))
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 hab
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using p t ⟨ht.1.le,ht.2.trans hb.2⟩
  · exact (hc.mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc hb.1

end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Shared
