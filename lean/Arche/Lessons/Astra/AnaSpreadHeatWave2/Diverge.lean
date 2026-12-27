import Mathlib

namespace Arche.Lessons.Astra.AnaSpreadHeatWave2.Diverge
open Filter MeasureTheory
noncomputable section

def integrand (x t y : ℝ) := Real.exp (-((x-y)^2)/(4*t)) * Real.exp (y^2/4)

theorem divergence : (∀ y, integrand 0 1 y = 1) ∧
    (∀ x t : ℝ, 1 < t → Tendsto (integrand x t) (comap (fun y : ℝ => |y|) atTop) atTop) ∧
    ∀ t : ℝ, 1 ≤ t → (∫⁻ y, ENNReal.ofReal (integrand 0 t y)) = ⊤ := by
  refine ⟨fun y => ?_, fun x t ht => ?_, fun t ht => ?_⟩
  · rw [integrand, ← Real.exp_add, show -((0-y)^2)/(4*1) + y^2/4 = 0 by ring, Real.exp_zero]
  · let L := comap (fun y : ℝ => |y|) atTop
    let a := x / (t-1)
    have h : Tendsto (fun y : ℝ => |y|) L atTop := tendsto_comap
    have hs : Tendsto (fun y : ℝ => |y+a|) L atTop := by
      refine tendsto_atTop_mono (fun y => ?_) (tendsto_atTop_add_const_right L (-|a|) h)
      linarith [abs_sub (y+a) a, show |y+a-a| = |y| by simp]
    have ht' : 0 < t := by linarith
    have hd : 0 < t-1 := by linarith
    have hc : 0 < (t-1)/(4*t) := by positivity
    refine (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right L (-(x^2)/(4*(t-1)))
      ((hs.atTop_mul_atTop₀ hs).const_mul_atTop hc))).congr (fun y => ?_)
    simp only [Function.comp_apply,integrand, ← Real.exp_add, ← sq, sq_abs]
    congr 1
    unfold a
    field_simp
    ring
  · apply top_unique
    calc
      ⊤ = ∫⁻ _ : ℝ, ENNReal.ofReal 1 := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        rw [integrand, ← Real.exp_add,zero_sub,neg_sq,neg_div]
        apply Real.one_le_exp
        linarith [div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num : (0:ℝ) < 4)
          (by linarith : 4 ≤ 4*t)]

end
end Arche.Lessons.Astra.AnaSpreadHeatWave2.Diverge
