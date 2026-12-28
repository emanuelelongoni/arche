import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Plates
noncomputable section
/-- With consistent edge orientations the closed flux is bag minus disc.
The same scalar work must serve both spanning surfaces. -/
theorem certificate (ε μ I : ℝ) (he : 0 < ε) (hm : 0 < μ) (hi : I ≠ 0)
    (q bag disc : ℝ → ℝ) (t b d : ℝ)
    (charge : HasDerivAt q I t)
    (gauss : ∀ u, bag u - disc u = q u / ε)
    (hb : HasDerivAt bag b t) (hd : HasDerivAt disc d t) :
    (¬ ∃ work : ℝ, work = μ * I ∧ work = μ * 0) ∧
    b - d = I / ε ∧
    (∃ work : ℝ, work = μ * I + ε * μ * d ∧ work = μ * 0 + ε * μ * b) ∧
    (0 < I → d = 0 → 0 < b) := by
  have diff : b - d = I / ε := by
    have eq : bag - disc = fun u => q u / ε := funext gauss
    have h := hb.sub hd
    rw [eq] at h
    exact h.unique (charge.div_const ε)
  refine ⟨?_,diff,⟨_,rfl,?_⟩,?_⟩
  · rintro ⟨w,rfl,hw⟩
    rw [mul_zero] at hw
    exact (mul_ne_zero hm.ne' hi) hw
  · have e := (eq_div_iff he.ne').mp diff
    linear_combination -μ * e
  · intro hp hz
    rw [hz,sub_zero] at diff
    rw [diff]
    exact div_pos hp he
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Plates
