import Arche.Lessons.Transform.InversionCommuting
import Arche.Lessons.Transform.Hermite

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Spectrum
open Real FourierTransform Arche.Lessons.Transform.Hermite
open Arche.Lessons.Transform.InversionCommuting
open scoped SchwartzMap FourierTransform
noncomputable section

lemma sch (n : ℕ) : ∃ f : S, ⇑f = h n := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := bellSchwartz
    refine ⟨f, ?_⟩
    rw [hf]
    funext x
    rw [(ladder 0).1]
    simp [bell]
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨(2 * (π : ℂ)) • X f - SchwartzMap.derivCLM ℝ ℂ f, ?_⟩
    funext x
    rw [(ladder n).2.1, ← hf]
    change 2 * (π : ℂ) * X f x - deriv ⇑f x = _
    rw [Xval, Complex.real_smul]
    ring

def occurs (z : ℂ) := ∃ f : S, f ≠ 0 ∧ 𝓕 f = z • f

lemma witness (n : ℕ) : occurs ((-Complex.I)^n) := by
  obtain ⟨f,hf⟩ := sch n
  refine ⟨f, ?_, ?_⟩
  · intro hz
    have e := (ladder n).2.2.2.2.2.2 n
    rw [← hf,hz] at e
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have hk : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp at e
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hp)) hk)
      (Complex.ofReal_ne_zero.mpr (by positivity))) e.symm
  · ext1 x
    rw [SchwartzMap.fourier_coe]
    change 𝓕 ⇑f x = (-Complex.I)^n * f x
    rw [hf]
    exact (ladder n).2.2.2.2.1 x

theorem certificate :
    (∀ (f : S) (z : ℂ), f ≠ 0 → 𝓕 f = z • f → z^4 = 1) ∧
    occurs 1 ∧ occurs (-1) ∧ occurs Complex.I ∧ occurs (-Complex.I) := by
  refine ⟨?_, by simpa using witness 0, by simpa [Complex.I_sq] using witness 2,
    by simpa [pow_succ,Complex.I_mul_I] using witness 3, by simpa using witness 1⟩
  intro f z hf he
  have eq := inversion.2.2 f
  simp only [he, fourier_smul, smul_smul] at eq
  apply (smul_left_injective ℂ hf)
  change z^4 • f = (1:ℂ) • f
  rw [one_smul,show z^4 = z*z*z*z by ring]
  exact eq

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Spectrum

