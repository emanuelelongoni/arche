import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Prod

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim1

open Module.End

/-!
Certificate for the claim `m1` of `dev.lin.invariant.field.quarter-turn`, stated in the section "One
matrix, many fields". The field with five elements is `ZMod 5`, the remainders on division by 5.
-/

/-- The quarter turn `J(x, y) = (y, -x)` on the pairs with entries in `K`. -/
def J (K : Type*) [Field K] : Module.End K (K × K) :=
  (LinearMap.snd K K K).prod (-LinearMap.fst K K K)

/-- The number five is prime, so `ZMod 5` is a field. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over the field with five elements `J(x, y) = (y, -x)` has exactly the eigenvalues 2 and 3, and
it leads `(1, 2)`, `(2, 4)`, `(4, 3)`, `(3, 1)` around in a circle. -/
theorem certificate :
    (∀ x y : ZMod 5, J (ZMod 5) (x, y) = (y, -x)) ∧
    (∀ c : ZMod 5, HasEigenvalue (J (ZMod 5)) c ↔ c = 2 ∨ c = 3) ∧
    J (ZMod 5) (1, 2) = (2, 4) ∧ J (ZMod 5) (2, 4) = (4, 3) ∧
    J (ZMod 5) (4, 3) = (3, 1) ∧ J (ZMod 5) (3, 1) = (1, 2) := by
  have formula : ∀ x y : ZMod 5, J (ZMod 5) (x, y) = (y, -x) := fun _ _ => rfl
  refine ⟨formula, fun c => ⟨fun h => ?_, ?_⟩, by decide, by decide, by decide, by decide⟩
  · obtain ⟨⟨x, y⟩, hv⟩ := h.exists_hasEigenvector
    have h1 : ((y, -x) : ZMod 5 × ZMod 5) = (c * x, c * y) := hv.apply_eq_smul
    have h2 := hv.2
    clear hv h
    revert c x y
    decide
  · rintro (rfl | rfl)
    · exact hasEigenvalue_of_hasEigenvector (x := ((1, 2) : ZMod 5 × ZMod 5))
        (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 (by decide), by decide⟩)
    · exact hasEigenvalue_of_hasEigenvector (x := ((1, 3) : ZMod 5 × ZMod 5))
        (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 (by decide), by decide⟩)

end Arche.Developments.QuarterTurn.Claim1
