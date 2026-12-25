import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim2

open Matrix

/-!
Certificate for the claim `m2` of `dev.lin.det.division.one-in-five`, stated in the section
"All right sides at once".
-/

/-- Entry `i` of `C b` is the determinant of `A` with column `i` replaced by `b`, for all `b`. -/
def Replaces {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A C : Matrix n n R) : Prop :=
  ∀ (b : n → R) (i : n), (C *ᵥ b) i = (A.updateCol i b).det

/-- Exactly one matrix has the property `Replaces`, namely the adjugate. -/
theorem replaces_iff {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (A C : Matrix n n R) :
    Replaces A C ↔ C = A.adjugate := by
  have key : Replaces A A.adjugate := fun b i => by
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  refine ⟨fun h => ?_, fun h => h ▸ key⟩
  refine Matrix.mulVec_injective (funext fun b => funext fun i => ?_)
  exact (h b i).trans (key b i).symm

/-- The claim `m2`. -/
theorem certificate :
    -- the adjugate of the matrix of the page, over the integers
    (!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![2, -1; -1, 3] ∧
    -- the inverse modulo 7
    ((!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * !![6, 4; 4, 2] = 1 ∧
      (!![6, 4; 4, 2] : Matrix (Fin 2) (Fin 2) (ZMod 7)) * !![3, 1; 1, 2] = 1) ∧
    -- the matrix defined by replacing columns is the adjugate
    (∀ (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] (A C : Matrix n n R),
      Replaces A C ↔ C = A.adjugate) ∧
    -- and its products with `A` are `(det A) 1`
    (∀ (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] (A C : Matrix n n R),
      Replaces A C → C * A = A.det • (1 : Matrix n n R) ∧ A * C = A.det • (1 : Matrix n n R)) := by
  refine ⟨by simp [adjugate_fin_two], by decide, fun R _ n _ _ A C => replaces_iff A C,
    fun R _ n _ _ A C h => ?_⟩
  rw [(replaces_iff A C).1 h]
  exact ⟨adjugate_mul A, mul_adjugate A⟩

end Arche.Developments.OneInFive.Claim2
