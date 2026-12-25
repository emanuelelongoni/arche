import Arche.Lessons.Derivatives.Sign
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.UnderYourFeet.Claim2

open Set
open Arche.Lessons.Derivatives

/-!
Certificate for the claim `m2` of `dev.ana.deriv.sign.under-your-feet`, stated in the section "A path
with a hole that nobody sees".

The slope of a function on a set `U` is taken over the points of `U`.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- Let `A` and `B` be intervals, not empty, with a number `p` between them that is in neither.
    -- Then a function on both together has the slope 0 at every point and two values.
    (∀ (A B : Set ℝ) (p : ℝ), A.OrdConnected → B.OrdConnected → A.Nonempty → B.Nonempty →
      (∀ x ∈ A, x < p) → (∀ x ∈ B, p < x) →
      ∃ f : ℝ → ℝ, (∀ x ∈ A ∪ B, HasDerivWithinAt f 0 (A ∪ B) x) ∧
        (∀ x ∈ A, f x = 0) ∧ ∀ x ∈ B, f x = 1) ∧
    -- An example: `0 < x < 1` and `2 < x < 3`.
    (∃ f : ℝ → ℝ, (∀ x ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3, HasDerivAt f 0 x) ∧
      ∃ u ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3, ∃ v ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3, f u ≠ f v) ∧
    -- That no point is common to both is not enough: if the two together are one interval, as
    -- `0 < x ≤ 1` and `1 < x < 2` are, the function is constant.
    (∀ A B : Set ℝ, (A ∪ B).OrdConnected → ∀ f : ℝ → ℝ,
      (∀ x ∈ A ∪ B, HasDerivWithinAt f 0 (A ∪ B) x) → ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, f x = f y) ∧
    (Disjoint (Ioc (0 : ℝ) 1) (Ioo 1 2) ∧ (Ioc (0 : ℝ) 1 ∪ Ioo 1 2).OrdConnected) ∧
    -- `x³` rises strictly on the line, and its slope at 0 is 0.
    StrictMono (fun x : ℝ => x ^ 3) ∧ HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
  classical
  refine ⟨fun A B p _ _ _ _ hA hB => ?_, ⟨_, Sign.gap⟩, fun A B hU f hf => ?_, ⟨?_, ?_⟩, Sign.cube⟩
  · let f : ℝ → ℝ := fun x => if x < p then 0 else 1
    have l : ∀ x < p, f x = 0 := fun x hx => by simp [f, hx]
    have r : ∀ x > p, f x = 1 := fun x hx => by simp [f, (le_of_lt hx).not_gt]
    refine ⟨f, fun x hx => HasDerivAt.hasDerivWithinAt ?_, fun x hx => l x (hA x hx),
      fun x hx => r x (hB x hx)⟩
    rcases hx with h | h
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds (hA x h)).mono fun y hy => l y hy)
    · exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds (hB x h)).mono fun y hy => r y hy)
  · have d : ∀ t ∈ interior (A ∪ B), HasDerivAt f 0 t := fun t ht =>
      (hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
    exact (Sign.sign hU (fun x hx => (hf x hx).continuousWithinAt)
      fun t ht => (d t ht).differentiableAt).1 fun t ht => (d t ht).deriv
  · exact disjoint_left.2 fun x hx hy => hx.2.not_gt hy.1
  · rw [Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)]
    exact ordConnected_Ioo

end Arche.Developments.UnderYourFeet.Claim2
