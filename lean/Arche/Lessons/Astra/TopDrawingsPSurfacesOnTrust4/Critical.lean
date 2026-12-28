import Mathlib

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Critical
open Real Set
open scoped ContDiff

noncomputable def height (p : ℝ × ℝ) := Real.cos (2*Real.pi*p.1) + Real.cos (2*Real.pi*p.2)

theorem smooth : ContDiff ℝ ∞ height := by unfold height; fun_prop

private lemma angles {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    sin (2*π*x) = 0 ↔ x = 0 ∨ x = 1/2 := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h
    have eq : (n:ℝ) = 2*x := mul_right_cancel₀ pi_ne_zero (by rw [hn]; ring)
    have lo : (0:ℝ) ≤ n := by linarith [hx.1]
    have hi : (n:ℝ) < 2 := by linarith [hx.2]
    have lo' : 0 ≤ n := by exact_mod_cast lo
    have hi' : n < 2 := by exact_mod_cast hi
    interval_cases n <;> norm_num at eq <;> first | left; linarith | right; linarith
  · rintro (rfl|rfl)
    · simp
    · rw [show 2*π*(1/2) = π by ring, sin_pi]

theorem differential (p : ℝ × ℝ) :
    fderiv ℝ height p =
      -sin (2*π*p.1) • ((2*π) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      -sin (2*π*p.2) • ((2*π) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (2*π)).cos.add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2*π)).cos).fderiv

theorem critical (p : ℝ × ℝ) (hp : p ∈ Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1) :
    fderiv ℝ height p = 0 ↔ (p.1 = 0 ∨ p.1 = 1/2) ∧ (p.2 = 0 ∨ p.2 = 1/2) := by
  rw [differential, ← angles hp.1, ← angles hp.2]
  constructor
  · intro e
    have h := DFunLike.congr_fun e (1,0)
    have k := DFunLike.congr_fun e (0,1)
    constructor
    · simpa [pi_ne_zero] using h
    · simpa [pi_ne_zero] using k
  · rintro ⟨h,k⟩
    simp [h,k]

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Critical
