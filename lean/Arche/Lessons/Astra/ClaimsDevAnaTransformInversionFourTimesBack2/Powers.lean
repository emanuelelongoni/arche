import Arche.Lessons.Transform.InversionCommuting
open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap FourierTransform
namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Powers
open Arche.Lessons.Transform.InversionCommuting
noncomputable section
def twice (f : S) := 𝓕 (𝓕 f)
lemma mirror (f : S) (x : ℝ) : twice f x = f (-x) := by
  have h := congrArg (fun g : S => g (-x)) (show 𝓕⁻ (𝓕 f) = f by simp)
  change twice f (- -x) = f (-x) at h
  simpa using h

lemma fourth (f : S) : twice (twice f) = f := by
  ext x
  simp [mirror]

theorem many_times (f : S) (h₀ : f 0 = 2) (h₁ : f 1 = 3) (hm : f (-1) = 5) :
    twice f 1 = 5 ∧ twice (twice f) 1 = 3 ∧ twice (twice (twice f)) (-1) = 3 ∧
    (∫ x : ℝ, 𝓕 f x) = 2 := by
  refine ⟨by rw [mirror,hm],by rw [fourth,h₁],by rw [fourth,mirror,neg_neg,h₁],?_⟩
  have h := mirror f 0
  unfold twice at h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  simpa [h₀] using h

def Both (A : S → S) := ∀ f : S,
  A (lineDerivOpCLM ℂ S (1 : ℝ) f) = lineDerivOpCLM ℂ S (1 : ℝ) (A f) ∧ A (X f) = X (A f)

theorem which_commute :
    Both (fun f => (3:ℂ) • f) ∧ ¬ Both (SchwartzMap.compSubConstCLM ℂ (1:ℝ)) ∧
    ¬ Both twice ∧ Both (fun f => twice (twice f)) ∧ Both (fun _ => 0) := by
  obtain ⟨g,hg⟩ := bellSchwartz
  have hn : g (-1) ≠ 0 := by rw [hg]; exact Complex.exp_ne_zero _
  refine ⟨fun f => ⟨by simp, ?_⟩, ?_, ?_, fun f => by simp [fourth], fun f => by simp⟩
  · ext x
    simp [Xval,smul_comm]
  · intro h
    have eq := congrArg (fun u : S => u (0:ℝ)) (h g).2
    simp [SchwartzMap.compSubConstCLM_apply,Xval,hn] at eq
  · intro h
    have eq := congrArg (fun u : S => u (1:ℝ)) (h g).2
    simp [mirror,Xval] at eq
    apply hn
    linear_combination -eq / 2
end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Powers

