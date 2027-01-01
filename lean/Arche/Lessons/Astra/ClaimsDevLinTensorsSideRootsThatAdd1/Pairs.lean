import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinTensorsSideRootsThatAdd1.Pairs

open Matrix Polynomial
open scoped Kronecker

noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- The companion convention in the reading's margin note. -/
def companion (b c : ℤ) : M := !![0, 1; -c, -b]

/-- The two Vieta identities specify the unordered pair with multiplicity. -/
def rootsOf (b c : ℤ) (x y : ℂ) : Prop := (b : ℂ) = -(x+y) ∧ (c : ℂ) = x*y

set_option maxHeartbeats 1600000 in
theorem certificate (b c e d : ℤ) (x y u v : ℂ)
    (h : rootsOf b c x y) (k : rootsOf e d u v) :
    let A := companion b c
    let B := companion e d
    let S := (A ⊗ₖ (1 : M) + (1 : M) ⊗ₖ B).charpoly
    let P := (A ⊗ₖ B).charpoly
    S.map (Int.castRingHom ℂ) =
      (X - C (x+u)) * (X - C (x+v)) * (X - C (y+u)) * (X - C (y+v)) ∧
    P.map (Int.castRingHom ℂ) =
      (X - C (x*u)) * (X - C (x*v)) * (X - C (y*u)) * (X - C (y*v)) := by
  dsimp only
  obtain ⟨hb,hc⟩ := h
  obtain ⟨he,hd⟩ := k
  replace hb := congrArg (C : ℂ →+* ℂ[X]) hb
  replace hc := congrArg (C : ℂ →+* ℂ[X]) hc
  replace he := congrArg (C : ℂ →+* ℂ[X]) he
  replace hd := congrArg (C : ℂ →+* ℂ[X]) hd
  simp at hb hc he hd
  constructor
  · have mat : reindex finProdFinEquiv finProdFinEquiv (companion b c ⊗ₖ (1 : M) + (1 : M) ⊗ₖ companion e d) =
        !![0,1,1,0; -d,-e,0,1; -c,0,-b,1; 0,-c,-d,-b-e] := by
      rw [← Equiv.eq_symm_apply]
      ext ⟨i,j⟩ ⟨k,l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [companion, finProdFinEquiv, sub_eq_add_neg]
    rw [← charpoly_reindex finProdFinEquiv, mat, charpoly]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, charmatrix_apply,
      hb, hc, he, hd]
    ring
  · have mat : reindex finProdFinEquiv finProdFinEquiv (companion b c ⊗ₖ companion e d) =
        !![0,0,0,1; 0,0,-d,-e; 0,-c,0,-b; c*d,c*e,b*d,b*e] := by
      rw [← Equiv.eq_symm_apply]
      ext ⟨i,j⟩ ⟨k,l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [companion, finProdFinEquiv]
    rw [← charpoly_reindex finProdFinEquiv, mat, charpoly]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, charmatrix_apply,
      hb, hc, he, hd]
    ring

end
end Arche.Lessons.Astra.ClaimsDevLinTensorsSideRootsThatAdd1.Pairs
