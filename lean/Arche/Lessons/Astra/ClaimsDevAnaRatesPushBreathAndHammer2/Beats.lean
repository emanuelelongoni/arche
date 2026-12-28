import Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Fault
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Beats
open Set
noncomputable section
open Real Arche.Lessons.Astra.AnaRates1

def slow (t : ℝ) := sin ((2*π*10 - 2*π*11)*t/2)

lemma sign (t : ℝ) : slow t = -sin (π*t) := by
  rw [slow,show (2*π*10-2*π*11)*t/2 = -(π*t) by ring,sin_neg]

theorem certificate :
    (∀ x, Swing.Solves (2*π*10) 0 0 (Push.drive (2*π*11)) x →
      ∀ t, x t = 2/( (2*π*10)^2 - (2*π*11)^2 ) * sin (21*π*t) * slow t) ∧
    IsLeast {t : ℝ | 0 < t ∧ slow t = 0} 1 ∧
    (∀ t, |slow t| ≤ 1) ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ |slow t| = 1} (1/2) := by
  have pos (t : ℝ) (a : 0 < t) (b : t < 1) : 0 < sin (π*t) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  refine ⟨?_,⟨?_,?_⟩,fun _ => abs_sin_le_one _,⟨?_,?_⟩⟩
  · intro x h t
    have f := Fault.certificate (w := 2*π*10) (ω := 2*π*11) (by positivity) (by positivity)
    rw [((f.2.2.1 (by linarith [pi_pos])).1 x).mp h, Pi.sub_apply, Fault.trial, Fault.trial,
      ← mul_sub, cos_sub_cos, show (2*π*11*t+2*π*10*t)/2 = 21*π*t by ring,
      show (2*π*11*t-2*π*10*t)/2 = π*t by ring,sign]
    ring
  · simp [sign]
  · rintro t ⟨a,h⟩
    rw [sign] at h
    exact le_of_not_gt fun b => by linarith [pos t a b]
  · norm_num [sign, ← div_eq_mul_one_div]
  · rintro t ⟨a,h⟩
    by_contra! b
    rw [sign,abs_neg,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos]))] at h
    have lt : π*t < π/2 := by nlinarith [pi_pos]
    have u := strictMonoOn_sin (show π*t ∈ Icc (-(π/2)) (π/2) from
      ⟨by nlinarith [pi_pos],lt.le⟩) (right_mem_Icc.mpr (by linarith [pi_pos])) lt
    linarith [sin_pi_div_two]
end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Beats
