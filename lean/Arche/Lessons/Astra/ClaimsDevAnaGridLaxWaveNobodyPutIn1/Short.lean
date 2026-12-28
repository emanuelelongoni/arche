import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Short
open MeasureTheory Set Real
noncomputable section

theorem certificate (h θ : ℝ) (hh : 0 < h) :
    let k := h^2
    ‖(1:ℂ) - (↑(k/h * sin θ) : ℂ) * Complex.I‖ ≤ √(1+k) ∧
    √(1+k) ≤ 1+k/2 := by
  dsimp
  rw [show h^2/h = h by field_simp]
  constructor
  · rw [Complex.norm_def, Complex.normSq_apply]
    apply sqrt_le_sqrt
    simp [-Complex.ofReal_sin]
    nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) (sq_nonneg h)]
  · rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (h^2)]⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Short
