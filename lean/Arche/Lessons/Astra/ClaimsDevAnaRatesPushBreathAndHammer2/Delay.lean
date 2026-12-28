import Arche.Lessons.Astra.AnaRates1.Damped

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Delay

open Real Filter Topology
open Complex (I)
open Arche.Lessons.Astra.AnaRates1.Damped

def remaining (c w t : ℝ) := R c w w * sin (w*t)
def push (w t : ℝ) := cos (w*t)

lemma width {c w : ℝ} (hc : 0 < c) (hw : 0 < w) : R c w w = 1/(2*c*w) := by
  unfold R
  rw [show (w^2-w^2)^2 + 4*c^2*w^2 = (2*c*w)^2 by ring, sqrt_sq (by positivity)]

theorem own_rhythm_delay {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    R c w w = 1/(2*c*w) ∧
    (R c w w : ℂ) * Complex.exp (-I * ((π/2 : ℝ) : ℂ)) = 1/(2*I*c*w) ∧
    (∀ t, remaining c w t = R c w w * cos (w*t-π/2)) ∧
    Sol c w w (remaining c w) ∧
    (∀ x, Sol c w w x → Tendsto (fun t => x t - remaining c w t) atTop (𝓝 0)) ∧
    IsGreatest (Set.range |remaining c w|) (R c w w) ∧
    R (c/2) w w = 2 * R c w w ∧ R c w w < R (c/2) w w ∧
    (∀ t, deriv (remaining c w) t = w * R c w w * push w t) ∧
    IsGreatest (Set.range (push w)) 1 ∧
    ∀ t, (IsMaxOn (push w) Set.univ t ↔ IsMaxOn (deriv (remaining c w)) Set.univ t) ∧
      (IsMaxOn (push w) Set.univ t → remaining c w t = 0 ∧
        ¬ IsMaxOn (remaining c w) Set.univ t) := by
  have hR := width hc hw
  have pos : 0 < R c w w := by rw [hR]; positivity
  have half : R (c/2) w w = 2 * R c w w := by
    rw [width (by positivity) hw, hR]
    field_simp
  have eq (t : ℝ) : remaining c w t = R c w w * cos (w*t-π/2) := by
    simp [remaining, cos_sub]
  have hsol := (certificate hc hw hw).2.1 (π/2) (by simp) (by rw [sin_pi_div_two,hR]; field_simp)
  rw [← funext eq] at hsol
  have peak : remaining c w (π/2/w) = R c w w := by
    rw [remaining, mul_div_cancel₀ _ hw.ne', sin_pi_div_two, mul_one]
  have dv (t : ℝ) : deriv (remaining c w) t = w * R c w w * push w t := by
    unfold remaining push
    rw [((((hasDerivAt_id' t).const_mul w).sin).const_mul (R c w w)).deriv]
    ring
  have zero : push w 0 = 1 := by simp [push]
  refine ⟨hR, ?_, eq, hsol.1, by simpa only [eq] using hsol.2, ?_, half, by linarith, dv,
    ⟨⟨0,zero⟩, ?_⟩, ?_⟩
  · rw [show -I * ((π/2 : ℝ) : ℂ) = ((-(π/2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, hR]
    push_cast
    field_simp [Complex.I_ne_zero]
    linear_combination -Complex.I_sq
  · constructor
    · exact ⟨π/2/w, by change |remaining c w _| = _; rw [peak,abs_of_pos pos]⟩
    · rintro _ ⟨t,rfl⟩
      change |R c w w * sin (w*t)| ≤ _
      rw [abs_mul,abs_of_pos pos]
      exact mul_le_of_le_one_right pos.le (abs_sin_le_one _)
  · rintro _ ⟨t,rfl⟩
    exact cos_le_one _
  · intro t
    constructor
    · simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, dv,
        mul_le_mul_iff_right₀ (mul_pos hw pos)]
    · intro ht
      have hm : push w 0 ≤ push w t := ht (Set.mem_univ _)
      rw [zero] at hm
      have hcos : cos (w*t) = 1 := le_antisymm (cos_le_one _) hm
      have hs : sin (w*t) = 0 := by nlinarith [sin_sq_add_cos_sq (w*t)]
      have h0 : remaining c w t = 0 := by simp [remaining,hs]
      refine ⟨h0, fun h => ?_⟩
      have hh : remaining c w (π/2/w) ≤ remaining c w t := h (Set.mem_univ _)
      exact pos.not_ge (by rwa [peak,h0] at hh)

end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Delay
