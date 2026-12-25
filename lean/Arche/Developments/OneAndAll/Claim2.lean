import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spaces.solutions.one-and-all`, stated in
"You have met this before", on calculus, and in the pause there.
-/

/-- A function whose derivative is 0 at every point of a convex open set of real numbers takes the
same value at any two points of it. -/
theorem eq_of_deriv_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (ho : IsOpen s)
    (h : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  ho.is_const_of_deriv_eq_zero hs.isPreconnected
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) hx hy

/-- The claim `m2`. The function in the second and third part is a function on the real line of
which only the values at the points different from 0 are used. -/
theorem certificate :
    -- the functions on the line with the derivative 0 everywhere are the constants
    (∀ f : ℝ → ℝ, (∀ x, HasDerivAt f 0 x) ↔ ∃ C, ∀ x, f x = C) ∧
    -- away from 0: the functions with the derivative `1 / x`
    (∀ f : ℝ → ℝ, (∀ x, x ≠ 0 → HasDerivAt f (1 / x) x) ↔
      ∃ C₁ C₂, (∀ x, x < 0 → f x = Real.log |x| + C₁) ∧ (∀ x, 0 < x → f x = Real.log |x| + C₂)) ∧
    -- with two different constants it is not `ln |x| + C`
    (∀ (f : ℝ → ℝ) (C₁ C₂ : ℝ), (∀ x, x < 0 → f x = Real.log |x| + C₁) →
      (∀ x, 0 < x → f x = Real.log |x| + C₂) → C₁ ≠ C₂ →
      ¬ ∃ C, ∀ x, x ≠ 0 → f x = Real.log |x| + C) := by
  have hlog : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y => Real.log |y|) (1 / x) x := by
    intro x hx
    simpa only [Real.log_abs, one_div] using Real.hasDerivAt_log hx
  refine ⟨fun f => ⟨fun h => ⟨f 0, fun x => ?_⟩, ?_⟩, fun f => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact eq_of_deriv_zero convex_univ isOpen_univ (fun z _ => h z) trivial trivial
  · rintro ⟨C, hC⟩ x
    rw [funext hC]
    exact hasDerivAt_const x C
  · have hd : ∀ x, x ≠ 0 → HasDerivAt (fun y => f y - Real.log |y|) 0 x := by
      intro x hx
      have e := (h x hx).sub (hlog x hx)
      rw [sub_self] at e
      exact e
    refine ⟨f (-1) - Real.log |-1|, f 1 - Real.log |1|, fun x hx => ?_, fun x hx => ?_⟩
    · have := eq_of_deriv_zero (convex_Iio (0 : ℝ)) isOpen_Iio (fun z hz => hd z (ne_of_lt hz))
        (x := x) (y := -1) hx (by norm_num : (-1 : ℝ) < 0)
      linarith
    · have := eq_of_deriv_zero (convex_Ioi (0 : ℝ)) isOpen_Ioi (fun z hz => hd z (ne_of_gt hz))
        (x := x) (y := 1) hx (by norm_num : (0 : ℝ) < 1)
      linarith
  · rintro ⟨C₁, C₂, h₁, h₂⟩ x hx
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · refine ((hlog x hx).add_const C₁).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx'] with y hy using h₁ y hy
    · refine ((hlog x hx).add_const C₂).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx'] with y hy using h₂ y hy
  · rintro f C₁ C₂ h₁ h₂ hne ⟨C, hC⟩
    have e₁ := (h₁ (-1) (by norm_num)).symm.trans (hC (-1) (by norm_num))
    have e₂ := (h₂ 1 (by norm_num)).symm.trans (hC 1 (by norm_num))
    exact hne (by linarith)

end Arche.Developments.OneAndAll.Claim2
