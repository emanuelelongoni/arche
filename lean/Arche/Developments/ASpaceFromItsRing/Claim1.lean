import Arche.Lessons.First.W6Points.Continuous
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.points.functions.a-space-from-its-ring`, stated in the opening and in "What
a point leaves behind". `C(Set.Icc a b, ℝ)` is the ring of the continuous real functions on the interval of all `t`
with `a ≤ t ≤ b`, and `M x` is the ideal of the functions that are `0` at `x`.
-/

open Arche.Lessons.First.W6Points.Continuous

/-- On every topological space: a continuous real function has an inverse in the ring of these functions exactly if it
has no zero. -/
theorem unit_iff {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : IsUnit f ↔ ∀ x, f x ≠ 0 := by
  constructor
  · intro h x h0
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have : f x * g x = 1 := congrArg (fun k : C(X, ℝ) => k x) hg
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro h
    refine IsUnit.of_mul_eq_one ⟨fun x => (f x)⁻¹, f.continuous.inv₀ h⟩ ?_
    ext x
    exact mul_inv_cancel₀ (h x)

/-- The claim `m1`. -/
theorem certificate (a b : ℝ) :
    (∀ f : C(Set.Icc a b, ℝ), IsUnit f ↔ ¬ ∃ x, f x = 0) ∧
    ∀ x y : Set.Icc a b, x ≠ y → ∃ d : C(Set.Icc a b, ℝ), (∀ t, d t = (t : ℝ) - x) ∧ d ∈ M x ∧ d ∉ M y := by
  refine ⟨fun f => by rw [unit_iff, not_exists], fun x y ne => ?_⟩
  refine ⟨⟨fun t => (t : ℝ) - x, by fun_prop⟩, fun _ => rfl, sub_self (x : ℝ), fun h => ?_⟩
  exact ne (Subtype.ext (sub_eq_zero.1 (mem_M.1 h)).symm)

end Arche.Developments.ASpaceFromItsRing.Claim1
