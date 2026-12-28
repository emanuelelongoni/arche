import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Table

open MeasureTheory ProbabilityTheory

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))

noncomputable def scale {k : ℕ} (z : E k) :=
  Real.sqrt ((∑ j : Fin k, (z j.succ)^2) / (k:ℝ))

theorem positive (k : ℕ) (hk : 0 < k) : ∀ᵐ z ∂stdGaussian (E k), 0 < scale z := by
  let j : Fin k := ⟨0,hk⟩
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have ne : ∀ᵐ z ∂stdGaussian (E k), z j.succ ≠ 0 := by
    unfold E
    rw [← map_pi_eq_stdGaussian, ae_map_iff (by fun_prop) (by measurability)]
    exact (measurePreserving_eval (μ := fun _ => gaussianReal 0 1) j.succ).quasiMeasurePreserving.ae
      ((gaussianReal 0 1).ae_ne 0)
  filter_upwards [ne] with z hz
  apply Real.sqrt_pos.mpr
  apply div_pos _ (by exact_mod_cast hk)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hz⟩

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Table
