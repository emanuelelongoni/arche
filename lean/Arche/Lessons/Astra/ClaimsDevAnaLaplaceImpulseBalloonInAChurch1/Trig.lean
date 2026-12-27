import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Trig
open Real Set

lemma sign (m : ℤ) (s : ℝ) :
    sin (m * π - s) * sin s = -cos (m * π) * (sin s)^2 := by
  rw [sin_sub, sin_int_mul_pi]
  ring

lemma convolution (t : ℝ) :
    (∫ s in (0:ℝ)..t, sin (t-s) * sin s) = (sin t - t*cos t)/2 := by
  let F := fun s : ℝ => -sin (t-2*s)/4 - s*cos t/2
  have d (s : ℝ) : HasDerivAt F (sin (t-s)*sin s) s := by
    have h := (((hasDerivAt_id' s).const_mul 2).const_sub t).sin
    unfold F
    convert! ((h.neg.div_const 4).sub (((hasDerivAt_id' s).mul_const (cos t)).div_const 2)) using 1
    have hc := cos_sub_cos (t-2*s) t
    rw [show (t-2*s+t)/2 = t-s by ring, show (t-2*s-t)/2 = -s by ring, sin_neg] at hc
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => d s)
    ((show Continuous (fun s => sin (t-s)*sin s) by fun_prop).intervalIntegrable _ _)]
  dsimp [F]
  rw [show t-2*t = -t by ring, sin_neg, mul_zero, sub_zero]
  ring

theorem resonance :
    (∀ m : ℤ, 1 ≤ m →
      (∀ s ∈ Icc (0:ℝ) (m*π), 0 ≤ sin (m*π-s)*sin s) ∨
      (∀ s ∈ Icc (0:ℝ) (m*π), sin (m*π-s)*sin s ≤ 0)) ∧
    (∀ t : ℝ, (∫ s in (0:ℝ)..t, sin (t-s) * sin s) = (sin t - t*cos t)/2) := by
  refine ⟨fun m _ => ?_, convolution⟩
  rcases le_total 0 (-cos (m*π)) with h|h
  · exact Or.inl (fun s _ => (sign m s).symm ▸ mul_nonneg h (sq_nonneg _))
  · exact Or.inr (fun s _ => (sign m s).symm ▸ mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))

lemma two (a s : ℝ) : (∀ t : ℝ, sin t + a*sin (t-s) = 0) ↔
    (∃ m : ℤ, s = 2*π*m ∧ a = -1) ∨ (∃ m : ℤ, s = (2*m+1)*π ∧ a = 1) := by
  constructor
  · intro h
    have z := h s
    simp only [sub_self,sin_zero,mul_zero,add_zero] at z
    have hz := h (π/2)
    rw [sin_sub, sin_pi_div_two, cos_pi_div_two] at hz
    have hc := cos_sq_add_sin_sq s
    rw [z] at hc
    have eq : (cos s - 1) * (cos s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp eq with e|e
    · have c := sub_eq_zero.mp e
      obtain ⟨m,hm⟩ := (cos_eq_one_iff s).mp c
      rw [c] at hz
      exact Or.inl ⟨m,by rw [← hm]; ring,by linarith⟩
    · have c : cos s = -1 := by linarith
      obtain ⟨m,hm⟩ := cos_eq_neg_one_iff.mp c
      rw [c] at hz
      exact Or.inr ⟨m,by rw [← hm]; ring,by linarith⟩
  · rintro (⟨m,hs,rfl⟩|⟨m,hs,rfl⟩) t
    · have c : cos s = 1 := (cos_eq_one_iff s).mpr ⟨m,by rw [hs]; ring⟩
      have z : sin s = 0 := sin_eq_zero_iff.mpr ⟨2*m,by rw [hs]; push_cast; ring⟩
      rw [sin_sub,c,z]
      ring
    · have c : cos s = -1 := cos_eq_neg_one_iff.mpr ⟨m,by rw [hs]; ring⟩
      have z : sin s = 0 := sin_eq_zero_iff.mpr ⟨2*m+1,by rw [hs]; push_cast; ring⟩
      rw [sin_sub,c,z]
      ring

lemma three (t s : ℝ) :
    sin t + sin (t-s) + sin (t-2*s) = (1+2*cos s)*sin (t-s) := by
  have h := sin_add_sin t (t-2*s)
  rw [show (t+(t-2*s))/2 = t-s by ring, show (t-(t-2*s))/2 = s by ring] at h
  linarith

theorem taps :
    (∀ a s : ℝ, (∀ t : ℝ, sin t + a*sin (t-s) = 0) ↔
      (∃ m : ℤ, s = 2*π*m ∧ a = -1) ∨ (∃ m : ℤ, s = (2*m+1)*π ∧ a = 1)) ∧
    (∀ t s : ℝ, sin t + sin (t-s) + sin (t-2*s) = (1+2*cos s)*sin (t-s)) ∧
    IsLeast {s : ℝ | 0 < s ∧ ∀ t : ℝ, sin t + sin (t-s) + sin (t-2*s) = 0} (2*π/3) := by
  have c : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = 2*(π/3) by ring, cos_two_mul, cos_pi_div_three]
    norm_num
  refine ⟨two,three,⟨by positivity,fun t => ?_⟩,?_⟩
  · rw [three,c]
    ring
  · rintro s ⟨hs,h⟩
    by_contra! hl
    have hp := pi_pos
    have lt := strictAntiOn_cos (show s ∈ Icc 0 π from ⟨hs.le,by linarith⟩)
      (show 2*π/3 ∈ Icc 0 π from ⟨by positivity,by linarith⟩) hl
    have e := h (π/2+s)
    rw [three,add_sub_cancel_right,sin_pi_div_two] at e
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Trig

