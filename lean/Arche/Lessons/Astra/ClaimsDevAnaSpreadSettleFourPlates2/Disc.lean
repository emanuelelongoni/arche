import Mathlib

open InnerProductSpace Metric Set Real

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Disc

theorem small_circle {c : ℂ} {f g : ℂ → ℝ} (hf : HarmonicOnNhd f (ball c 2))
    (hg : HarmonicOnNhd g (ball c 2)) (he : EqOn f g (sphere c 1)) :
    EqOn f g (ball c 1) := by
  have hs : closedBall c 1 ⊆ ball c 2 := closedBall_subset_ball (by norm_num)
  intro z hz
  rw [← (hf.mono hs).circleAverage_poissonKernel_smul hz,
    ← (hg.mono hs).circleAverage_poissonKernel_smul hz]
  apply circleAverage_congr_sphere
  rw [abs_one]
  intro w hw
  exact congrArg (fun r : ℝ => poissonKernel c z w • r) (he hw)

private theorem centre {f : ℂ → ℝ} (hf : HarmonicContOnCl f (ball 0 1))
    (P : ℂ → ℂ) (hp : ∀ z, AnalyticAt ℂ P z)
    (he : ∀ z ∈ sphere (0 : ℂ) 1, f z = (P z).re) : f 0 = (P 0).re := by
  have hf' : HarmonicContOnCl f (ball 0 |(1 : ℝ)|) := by simpa using hf
  have hp' : HarmonicOnNhd (fun z => (P z).re) (closedBall 0 |(1 : ℝ)|) :=
    fun z _ => (hp z).harmonicAt_re
  rw [← hf'.circleAverage_eq, ← hp'.circleAverage_eq]
  apply circleAverage_congr_sphere
  rw [abs_one]
  exact fun z hz => he z hz

theorem centre_of_a_disc {f : ℂ → ℝ} (hf : HarmonicContOnCl f (ball 0 1)) :
    ((∀ z ∈ sphere (0 : ℂ) 1, f z = 3 + z.im) → f 0 = 3) ∧
    ((∀ z ∈ sphere (0 : ℂ) 1, f z = z.re ^ 2) → f 0 = 1/2) ∧
    ((∀ z ∈ sphere (0 : ℂ) 1, f z = z.re * z.im) → f 0 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [centre hf (fun z => 3 - Complex.I * z) (by intro z; fun_prop)]
    · simp
    · intro z hz
      simp [h z hz]
  · rw [centre hf (fun z => (1 + z*z) / 2) (by intro z; fun_prop)]
    · norm_num
    · intro z hz
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      have hs := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at hs
      rw [h z hz]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.mul_re]
      linarith
  · rw [centre hf (fun z => -(Complex.I * (z*z)) / 2) (by intro z; fun_prop)]
    · simp
    · intro z hz
      simp [h z hz, Complex.mul_re, Complex.mul_im]
      ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Disc
