import Arche.Developments.LagrangeEqualCosets.Shared
import Mathlib.Algebra.Order.Group.Int

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim6

open Pointwise Shared

/-!
Certificate for the claim `m6` of `dev.grp.cosets.lagrange.equal-cosets`, stated at the end of the
section "The relation you will usually meet".

`b + N` is the set of the integers from `b` on. For a subgroup, `a` lies in `aH`, so it lies in `bH`,
and the criterion for equal cosets applies.
-/

/-- The claim `m6`. The sign `⊂` is strict inclusion. -/
theorem certificate :
    (∀ a b : ℤ, a < b → b +ᵥ {n : ℤ | 0 ≤ n} ⊂ a +ᵥ {n : ℤ | 0 ≤ n}) ∧
    ∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G),
      a • (H : Set G) ⊆ b • (H : Set G) → a • (H : Set G) = b • (H : Set G) := by
  constructor
  · intro a b lt
    have mem (c x : ℤ) : x ∈ c +ᵥ {n : ℤ | 0 ≤ n} ↔ c ≤ x := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      show 0 ≤ -c + x ↔ c ≤ x
      omega
    refine ⟨fun x hx => ?_, fun all => ?_⟩
    · rw [mem] at hx ⊢
      omega
    · -- `a` itself is missing from `b + N`
      have := (mem b a).1 (all ((mem a a).2 (le_refl a)))
      omega
  · intro G _ H a b sub
    exact ((coset_eq_iff H b a).2 (sub (self_mem H a))).symm

end Arche.Developments.LagrangeEqualCosets.Claim6
