import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.first.cyclic.one-element`, stated in the pause of the
section "Dividing by a submodule".
-/

/-- The quarter turn `T(x, y) = (-y, x)` of `ℤ²`. -/
def T (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

/-- The subgroup of all `(x, 0)`. -/
def N : AddSubgroup (ℤ × ℤ) where
  carrier := {v | ∃ x : ℤ, v = (x, 0)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, rfl⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, rfl⟩

/-- The claim `m5`. -/
theorem certificate :
    (∀ x y : ℤ, T (x, y) = (-y, x)) ∧ (∀ v, v ∈ N ↔ ∃ x : ℤ, v = (x, 0)) ∧
    ((1, 0) - (0, 0) : ℤ × ℤ) ∈ N ∧ T (1, 0) - T (0, 0) ∉ N ∧
    -- the two images are `(0, 1)` and `(0, 0)`
    T (1, 0) = (0, 1) ∧ T (0, 0) = (0, 0) := by
  refine ⟨fun _ _ => rfl, fun _ => Iff.rfl, ⟨1, rfl⟩, ?_, rfl, rfl⟩
  rintro ⟨x, hx⟩
  have h : (1 : ℤ) = 0 := congrArg Prod.snd hx
  omega

end Arche.Developments.OneGenerator.Claim5
