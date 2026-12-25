import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.det.maps.same-factor`, stated in the section
"Two maps in a row".
-/

/-- The claim `m3`. The ring `R` is any commutative ring, the basis `b` is indexed by any finite
set, and `S` is the inverse of `T`. -/
theorem certificate {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι R V) (T S : V →ₗ[R] V)
    (hTS : T ∘ₗ S = LinearMap.id) (hST : S ∘ₗ T = LinearMap.id) :
    -- `det` is the determinant of the matrix in the basis `b`
    (LinearMap.det T = (LinearMap.toMatrix b b T).det ∧
      LinearMap.det S = (LinearMap.toMatrix b b S).det) ∧
    -- `det T` is invertible, with the inverse `det S`
    IsUnit (LinearMap.det T) ∧
    LinearMap.det T * LinearMap.det S = 1 ∧ LinearMap.det S * LinearMap.det T = 1 := by
  have h1 : LinearMap.det T * LinearMap.det S = 1 := by
    rw [← LinearMap.det_comp, hTS, LinearMap.det_id]
  have h2 : LinearMap.det S * LinearMap.det T = 1 := by
    rw [← LinearMap.det_comp, hST, LinearMap.det_id]
  exact ⟨⟨(LinearMap.det_toMatrix b T).symm, (LinearMap.det_toMatrix b S).symm⟩,
    IsUnit.of_mul_eq_one _ h1, h1, h2⟩

end Arche.Developments.SameFactor.Claim3
