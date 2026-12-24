import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Ring.Int.Defs

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Shared

open Pointwise

/-!
Lemmas for the certificates of `dev.grp.cosets.lagrange.equal-cosets`: the elements of a translate
`gS`, and the criterion for equal cosets, `aH = bH` exactly when `b` lies in `aH`, proved as in the
reading; and the elements of `nℤ`.
-/

variable {G : Type*} [Group G]

/-- `x` lies in `gS` exactly when `g⁻¹x` lies in `S`. -/
theorem mem_translate (S : Set G) (g x : G) : x ∈ g • S ↔ g⁻¹ * x ∈ S := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (inv_mul_cancel_left g s).symm ▸ hs
  · exact fun hx => ⟨g⁻¹ * x, hx, mul_inv_cancel_left g x⟩

/-- An element names its own coset. -/
theorem self_mem (H : Subgroup G) (g : G) : g ∈ g • (H : Set G) :=
  (mem_translate _ _ _).2 (by rw [inv_mul_cancel]; exact H.one_mem)

/-- If `h` lies in `H`, then `hH = H`. -/
theorem translate_eq_self (H : Subgroup G) {h : G} (hh : h ∈ H) : h • (H : Set G) = H := by
  ext k
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact H.mul_mem hh hx
  · exact fun hk => ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, mul_inv_cancel_left h k⟩

/-- The criterion: `aH = bH` exactly when `b` lies in `aH`. -/
theorem coset_eq_iff (H : Subgroup G) (a b : G) :
    a • (H : Set G) = b • (H : Set G) ↔ b ∈ a • (H : Set G) := by
  constructor
  · intro e
    rw [e]
    exact self_mem H b
  · rintro ⟨h, hh, rfl⟩
    show a • (H : Set G) = (a * h) • (H : Set G)
    rw [mul_smul, translate_eq_self H hh]

/-- The elements of `nℤ` are the multiples of `n`. -/
theorem mem_multiples (n x : ℤ) : x ∈ AddSubgroup.zmultiples n ↔ n ∣ x := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [mul_comm]⟩

end Arche.Developments.LagrangeEqualCosets.Shared
