import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Fiber

open scoped TensorProduct
open Module

variable {R : Type*} [CommRing R] {m n : ℕ}

private theorem overField (A : Matrix (Fin m) (Fin n) R) (K : Type*) [Field K] [Algebra R K] :
    finrank K (K ⊗[R] ((Fin m → R) ⧸ Submodule.span R (Set.range A.col))) =
      m - (A.map (algebraMap R K)).rank := by
  let S := Submodule.span R (Set.range A.col)
  let e := TensorProduct.piScalarRight R K K (Fin m)
  have he : (S.baseChange K).map e.toLinearMap =
      Submodule.span K (Set.range (A.map (algebraMap R K)).col) := by
    unfold S
    rw [Submodule.baseChange_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext j i
    change e ((1 : K) ⊗ₜ[R] A.col j) i = algebraMap R K (A i j)
    simp [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, Matrix.col]
  have eq : K ⊗[R] ((Fin m → R) ⧸ S) ≃ₗ[K] (K ⊗[R] (Fin m → R)) ⧸ S.baseChange K :=
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := R) K R K S
  let : Module.Finite K (K ⊗[R] (Fin m → R)) := Module.Finite.equiv e.symm
  have hd := (S.baseChange K).finrank_quotient_add_finrank
  rw [← e.finrank_map_eq (S.baseChange K), he, Matrix.finrank_span_range_col,
    e.finrank_eq, finrank_pi, Fintype.card_fin] at hd
  rw [eq.finrank_eq]
  omega

theorem dimension (A : Matrix (Fin m) (Fin n) R) (P : Ideal R) [P.IsPrime] :
    finrank P.ResidueField (P.ResidueField ⊗[R] ((Fin m → R) ⧸ Submodule.span R (Set.range A.col))) =
      m - (A.map (algebraMap R P.ResidueField)).rank :=
  overField A P.ResidueField

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Fiber
