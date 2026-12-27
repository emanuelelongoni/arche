import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Resonance
open Real
noncomputable section

def u (m x : ℝ) := (cos (π*x) - 1) / π^2 + (m/π) * sin (π*x)

def slope (m x : ℝ) := -sin (π*x)/π + m * cos (π*x)

lemma first (m x : ℝ) : HasDerivAt (u m) (slope m x) x := by
  have h := (hasDerivAt_id' x).const_mul π
  unfold u slope
  convert! (((h.cos.sub_const 1).div_const (π^2)).add (h.sin.const_mul (m/π))) using 1
  have := pi_pos
  field_simp

lemma second (m x : ℝ) :
    HasDerivAt (deriv (u m)) (-1 - π^2*u m x) x := by
  rw [show deriv (u m) = slope m from funext (fun t => (first m t).deriv)]
  have h := (hasDerivAt_id' x).const_mul π
  unfold slope u
  convert! ((h.sin.neg.div_const π).add (h.cos.const_mul m)) using 1
  have := pi_pos
  field_simp
  ring

theorem certificate (m : ℝ) :
    (∀ x : ℝ, DifferentiableAt ℝ (u m) x ∧ DifferentiableAt ℝ (deriv (u m)) x ∧
      -deriv (deriv (u m)) x - π^2 * u m x = 1) ∧
    u m 0 = 0 ∧ deriv (u m) 0 = m ∧ u m 1 = -2 / π^2 := by
  refine ⟨fun x => ⟨(first m x).differentiableAt, (second m x).differentiableAt, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [(second m x).deriv]
    ring
  · simp [u]
  · simp [(first m 0).deriv, slope]
  · norm_num [u]

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Resonance

