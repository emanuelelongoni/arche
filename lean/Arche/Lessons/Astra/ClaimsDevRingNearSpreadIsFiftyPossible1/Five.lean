import Mathlib
import Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Fiber

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Five

open Matrix

def residue : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 5 :=
  (show (Fin 2 → ℤ) →+ ZMod 5 from
    { toFun := fun v => ((v 1 - 2 * v 0 : ℤ) : ZMod 5)
      map_zero' := by simp
      map_add' := by intros; simp; ring }).toIntLinearMap

theorem exampleQuotient :
    Nonempty (((Fin 2 → ℤ) ⧸ Submodule.span ℤ
      (Set.range (!![3,1;1,2] : Matrix (Fin 2) (Fin 2) ℤ).col)) ≃ₗ[ℤ] ZMod 5) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![3,1;1,2]
  have onto : Function.Surjective residue := by
    intro z
    refine ⟨![0, (z.val : ℤ)], ?_⟩
    change ((↑z.val - 2 * 0 : ℤ) : ZMod 5) = z
    simp
  have ker : Submodule.span ℤ (Set.range A.col) = LinearMap.ker residue := by
    rw [← Matrix.range_mulVecLin]
    ext v
    rw [LinearMap.mem_ker]
    change _ ↔ ((v 1 - 2 * v 0 : ℤ) : ZMod 5) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨-w 0, ?_⟩
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · rintro ⟨k, hk⟩
      norm_num at hk
      refine ⟨![-k, v 0 + 3*k], ?_⟩
      funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (residue.quotKerEquivOfSurjective onto)⟩

open scoped TensorProduct

theorem certificate :
    (∀ {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
      (P : Ideal R) [P.IsPrime],
      Module.finrank P.ResidueField
        (P.ResidueField ⊗[R] ((Fin m → R) ⧸ Submodule.span R (Set.range A.col))) =
        m - (A.map (algebraMap R P.ResidueField)).rank) ∧
    Nonempty (((Fin 2 → ℤ) ⧸ Submodule.span ℤ
      (Set.range (!![3,1;1,2] : Matrix (Fin 2) (Fin 2) ℤ).col)) ≃ₗ[ℤ] ZMod 5) :=
  ⟨fun A P => Fiber.dimension A P, exampleQuotient⟩

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Five
