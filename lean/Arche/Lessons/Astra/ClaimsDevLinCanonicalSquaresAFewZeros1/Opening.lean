import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Opening

open Matrix LinearMap Module

theorem m1 (K : Type*) [Field K] :
    (¬ ∃ S : Matrix (Fin 2) (Fin 2) K, S ^ 2 = !![0,1;0,0]) ∧
    (!![0,0,1;0,0,0;0,1,0] : Matrix (Fin 3) (Fin 3) K) ^ 2 =
      !![0,1,0;0,0,0;0,0,0] := by
  constructor
  · rintro ⟨S, h⟩
    have hz : S ^ 4 = 0 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    let e := Matrix.toLinAlgEquiv' (n := Fin 2) (R := K)
    have h4 : e S ^ 4 = 0 := by rw [← map_pow, hz, map_zero]
    have hk := Module.End.ker_pow_le_ker_pow_finrank (e S) 4
    simp only [h4, ker_zero, finrank_pi, Fintype.card_fin, top_le_iff, ker_eq_top] at hk
    have hs : S ^ 2 = 0 := e.injective (by rw [map_pow, hk, map_zero])
    rw [h] at hs
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hs
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros1.Opening
