import Mathlib
import Arche.Lessons.Fractals.Projections

open Set MeasureTheory
open scoped ENNReal Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Projection
open Arche.Lessons.Fractals.Projections

/-- Move the singularity to zero. The sine there is bounded above by the
distance to zero, giving a lower bound by the divergent power integral. -/
lemma κ_infinite {t : ℝ} (ht : 1 ≤ t) : κ t = ∞ := by
  by_contra fin
  have bound : (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (θ ^ (-t))) ≤ κ t := by
    rw [← shift t (π/2)]
    refine le_trans (b := ∫⁻ θ in Ioo 0 π, weight t (θ - π/2)) ?_
      (lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl)
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    rw [← ENNReal.ofReal_rpow_of_pos hθ.1,weight,Real.cos_sub_pi_div_two]
    exact rpow_anti (by linarith) (ENNReal.ofReal_le_ofReal
      (Real.abs_sin_le_abs.trans (abs_of_pos hθ.1).le))
  have hi : IntegrableOn (fun θ : ℝ => θ ^ (-t)) (Ioo 0 π) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (measurable_id.pow_const (-t)).aestronglyMeasurable ?_).mp
    · exact ne_top_of_le_ne_top fin bound
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact Real.rpow_nonneg hθ.1.le _
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mp hi
  linarith

/-- The angle integral is finite exactly below one, and the integral of
the projected energies has the asserted value and is itself finite. -/
theorem certificate {t : ℝ} (ht : 0 < t) :
    (κ t ≠ ∞ ↔ t < 1) ∧
    (t < 1 → ∀ (μ : Measure Plane) [IsFiniteMeasure μ], energy t μ ≠ ∞ →
      (∫⁻ θ in Ioc 0 π, energy t (μ.map (p θ))) = κ t * energy t μ ∧
      (∫⁻ θ in Ioc 0 π, energy t (μ.map (p θ))) ≠ ∞) := by
  refine ⟨⟨fun fin => lt_of_not_ge (fun h => fin (κ_infinite h)), κ_finite ht⟩, ?_⟩
  intro h μ _ fin
  have eq := (mean_energy ht μ).2
  exact ⟨eq, eq ▸ ENNReal.mul_ne_top (κ_finite ht h) fin⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Projection
