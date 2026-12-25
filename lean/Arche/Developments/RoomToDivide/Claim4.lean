import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
margin note "The same idea with counting". The proof is the one of the note: multiplication by an
element other than 0 is injective, and an injective map of a finite set to itself is surjective.
-/

/-- The claim `m4`: a finite commutative ring in which `1 ≠ 0` and in which a product is 0 only if a
factor is 0 is a field. -/
theorem certificate (R : Type*) [CommRing R] [Finite R] (one : (1 : R) ≠ 0)
    (h : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) : IsField R where
  exists_pair_ne := ⟨1, 0, one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    have inj : Function.Injective fun v : R => a * v := fun v w hvw =>
      sub_eq_zero.mp ((h a (v - w) (by rw [mul_sub]; exact sub_eq_zero.mpr hvw)).resolve_left ha)
    exact Finite.surjective_of_injective inj 1

end Arche.Developments.RoomToDivide.Claim4
