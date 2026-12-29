import Mathlib

open Complex MeasureTheory Metric
open scoped FourierTransform SchwartzMap ContDiff

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Fault

noncomputable section

private def bump (c : ℝ) : ContDiffBump c where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def testFunction (x : ℝ) : ℝ := bump (1/2) x + bump (-1/2) x

private theorem regular : ContDiff ℝ ∞ testFunction :=
  (bump (1/2)).contDiff.add (bump (-1/2)).contDiff

private theorem compact : HasCompactSupport testFunction :=
  (bump (1/2)).hasCompactSupport.add (bump (-1/2)).hasCompactSupport

private theorem nonneg (x : ℝ) : 0 ≤ testFunction x :=
  add_nonneg (bump (1/2)).nonneg (bump (-1/2)).nonneg

private theorem small_support (x : ℝ) (hx : 1 ≤ |x|) : testFunction x = 0 := by
  have h (c : ℝ) (hc : |c| = 1/2) : (bump c) x = 0 := by
    apply (bump c).zero_of_le_dist
    have e := abs_sub_abs_le_abs_sub x c
    rw [Real.dist_eq]
    change (1/4 : ℝ) ≤ |x-c|
    linarith
  unfold testFunction
  rw [h _ (by norm_num), h _ (by norm_num), add_zero]

private theorem at_integer (n : ℤ) : testFunction (n : ℝ) = 0 := by
  have h (c : ℝ) (hc : c = 1/2 ∨ c = -1/2) : (bump c) (n : ℝ) = 0 := by
    apply (bump c).zero_of_le_dist
    rw [Real.dist_eq]
    change (1/4 : ℝ) ≤ |(n : ℝ)-c|
    by_cases hn : n ≤ 0
    · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rcases hc with rfl | rfl
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · by_cases hn0 : n = 0
        · norm_num [hn0]
        · have hh : n ≤ -1 := by omega
          have hr : (n : ℝ) ≤ -1 := by exact_mod_cast hh
          rw [abs_of_nonpos (by linarith)]
          linarith
    · have hh : 1 ≤ n := by omega
      have hr : (1 : ℝ) ≤ n := by exact_mod_cast hh
      rcases hc with rfl | rfl <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  unfold testFunction
  rw [h _ (Or.inl rfl), h _ (Or.inr rfl), add_zero]

def sample : 𝓢(ℝ, ℂ) :=
  (compact.comp_left (show ((0 : ℝ) : ℂ) = 0 by rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp regular)

private theorem feval (x : ℝ) : sample x = (testFunction x : ℂ) := rfl

private theorem zero_mode_integral : 𝓕 sample 0 = Complex.ofReal (∫ x, testFunction x) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp [feval, integral_complex_ofReal]

private theorem zero_mode : 0 < (𝓕 sample 0).re := by
  have hp : testFunction (1/2) ≠ 0 := by
    have h : (bump (1/2)) (1/2) = 1 :=
      (bump (1/2)).one_of_mem_closedBall (by simp [bump])
    have hn : 0 ≤ (bump (-1/2)) (1/2) := (bump (-1/2)).nonneg
    unfold testFunction
    linarith
  have hi : 0 < ∫ x, testFunction x :=
    regular.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compact nonneg hp
  simpa only [zero_mode_integral, ofReal_re] using hi

theorem which_line :
    (∀ x, 1 ≤ |x| → (sample x).re ≤ 0) ∧
    (𝓕 sample 0).im = 0 ∧ 0 < (𝓕 sample 0).re ∧
    (∑' n : ℤ, sample (n : ℝ)) = sample 0 ∧
    (∑' n : ℤ, sample (n : ℝ)) = ∑' n : ℤ, 𝓕 sample (n : ℝ) ∧
    (∑' n : ℤ, 𝓕 sample (n : ℝ)).re < (𝓕 sample 0).re := by
  have eval (n : ℤ) : sample (n : ℝ) = 0 := by simp [feval, at_integer]
  have hsum : (∑' n : ℤ, sample (n : ℝ)) = 0 := by simp [eval]
  have hzero : sample 0 = 0 := by simpa using eval 0
  have hpoisson : (∑' n : ℤ, sample (n : ℝ)) = ∑' n : ℤ, 𝓕 sample (n : ℝ) := by
    simpa [AddCircle.fourier_apply] using sample.tsum_eq_tsum_fourier 0
  refine ⟨fun x hx => by simp [feval, small_support x hx], by simp only [zero_mode_integral, ofReal_im], zero_mode, hsum.trans hzero.symm, hpoisson, ?_⟩
  rw [← hpoisson, hsum, zero_re]
  exact zero_mode

end

end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Fault
