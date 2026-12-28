import Arche.Lessons.Astra.AnaRates1.Push

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Fault

open Real Arche.Lessons.Astra.AnaRates1
open Swing (Solves)
open Push (drive resonant regular)

noncomputable section

def trial (C ω t : ℝ) := C * cos (ω*t)

/-- The trial has initial displacement C. Only after subtracting the free
oscillation do we ask for zero displacement. -/
lemma substitution (w ω C : ℝ) :
    Solves w C 0 (drive ω) (trial C ω) ↔ C * (w^2 - ω^2) = 1 := by
  have d (t : ℝ) : HasDerivAt (fun s => ω*s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  let v (t : ℝ) := C * (-sin (ω*t)*ω)
  have dv (t : ℝ) : HasDerivAt (trial C ω) (v t) t := (d t).cos.const_mul _
  have ev : deriv (trial C ω) = v := funext fun t => (dv t).deriv
  have da (t : ℝ) : HasDerivAt v (-C*ω^2*cos (ω*t)) t := by
    refine ((((d t).sin.neg.mul_const ω).const_mul C)).congr_deriv ?_
    ring
  unfold Solves
  rw [ev]
  constructor
  · intro h
    have e := (da 0).unique (h.2.2 0).2
    simp [trial, drive] at e
    linarith
  · intro e
    refine ⟨by simp [trial], by simp [v], fun t => ⟨dv t, (da t).congr_deriv ?_⟩⟩
    unfold trial drive
    linear_combination cos (ω*t) * e

/-- The third line divides by zero at resonance. Away from resonance the
remaining steps are valid, including the explicit bound on the motion. -/
theorem certificate {w ω : ℝ} (hw : 0 < w) (ho : 0 < ω) :
    (∀ C, Solves w C 0 (drive ω) (trial C ω) ↔ C * (w^2 - ω^2) = 1) ∧
    (Solves w (1/(w^2 - ω^2)) 0 (drive ω) (trial (1/(w^2 - ω^2)) ω) ↔ ω ≠ w) ∧
    (ω ≠ w →
      let C := 1/(w^2 - ω^2)
      (∀ x, Solves w 0 0 (drive ω) x ↔ x = trial C ω - trial C w) ∧
      ∀ t, |(trial C ω - trial C w) t| ≤ 2 / |w^2 - ω^2|) ∧
    (ω = w →
      (∀ C, ¬ Solves w C 0 (drive ω) (trial C ω)) ∧
      (∀ x, Solves w 0 0 (drive ω) x ↔ x = fun t => t * sin (w*t) / (2*w)) ∧
      ∀ B : ℝ, ∃ t > 0, B < t * sin (w*t) / (2*w)) := by
  refine ⟨substitution w ω, ?_, ?_, ?_⟩
  · rw [substitution]
    constructor
    · intro e h
      rw [h] at e
      simp at e
    · intro hn
      have h : w^2 - ω^2 ≠ 0 := by
        rw [sq_sub_sq]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn.symm)
      exact div_mul_cancel₀ _ h
  · intro hn C
    have e : trial C ω - trial C w = regular w ω := by
      funext t
      simp only [Pi.sub_apply, trial, C, regular]
      ring
    rw [e]
    exact (Push.certificate hw ho).1 hn
  · intro he
    obtain ⟨sol, _, growth⟩ := (Push.certificate hw ho).2 he
    refine ⟨fun C => ?_, sol, growth⟩
    rw [substitution,he]
    simp

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Fault
