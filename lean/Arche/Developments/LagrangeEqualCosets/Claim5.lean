import Arche.Developments.LagrangeEqualCosets.Shared
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim5

open Pointwise Shared

/-!
Certificate for the claim `m5` of `dev.grp.cosets.lagrange.equal-cosets`, stated in the section "The
relation you will usually meet". `H` is any subset of the group, and each property of the relation
is proved from its own condition only.
-/

/-- The claim `m5`, for the relation `a ∼ b` when `a⁻¹b ∈ H`. -/
theorem certificate (G : Type*) [Group G] (H : Set G) :
    -- the set of all `b` with `a ∼ b` is `aH`
    (∀ a : G, {b : G | a⁻¹ * b ∈ H} = a • H) ∧
    -- reflexive
    ((1 : G) ∈ H → ∀ a : G, a⁻¹ * a ∈ H) ∧
    -- symmetric
    ((∀ h ∈ H, h⁻¹ ∈ H) → ∀ a b : G, a⁻¹ * b ∈ H → b⁻¹ * a ∈ H) ∧
    -- transitive
    ((∀ h ∈ H, ∀ k ∈ H, h * k ∈ H) →
      ∀ a b c : G, a⁻¹ * b ∈ H → b⁻¹ * c ∈ H → a⁻¹ * c ∈ H) := by
  refine ⟨fun a => ?_, fun one a => ?_, fun inv a b hab => ?_, fun mul a b c hab hbc => ?_⟩
  · ext b
    exact (mem_translate H a b).symm
  · rw [inv_mul_cancel]
    exact one
  · have e : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
    exact e ▸ inv _ hab
  · have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
    exact e ▸ mul _ hab _ hbc

end Arche.Developments.LagrangeEqualCosets.Claim5
