import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Four
open Polynomial
noncomputable section

-- Adapt the two concrete examples in LinearSecond.FalseSimilar to arbitrary fields.
variable (K : Type*) [Field K]

/-- The diagonal blocks `N, N` with `N = (0 1; 0 0)`. -/
def A : Matrix (Fin 4) (Fin 4) K := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- The diagonal blocks `N, 0, 0`. -/
def B : Matrix (Fin 4) (Fin 4) K := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

lemma A_sq : (A K) ^ 2 = 0 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]

lemma B_sq : (B K) ^ 2 = 0 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]

lemma A_ne : (A K) ≠ 0 := fun h => by simpa [A] using congrFun (congrFun h 0) 1

lemma B_ne : (B K) ≠ 0 := fun h => by simpa [B] using congrFun (congrFun h 0) 1

/-- A nonzero strictly upper triangular matrix with square zero has these two polynomials. -/
lemma polynomials (M : Matrix (Fin 4) (Fin 4) K) (sq : M ^ 2 = 0) (ne : M ≠ 0) (tri : M.StrictBlockTriangular id) :
    M.charpoly = X ^ 4 ∧ minpoly K M = X ^ 2 := by
  refine ⟨by simpa using tri.charpoly_eq, ?_⟩
  have dvd : minpoly K M ∣ X ^ 2 := minpoly.dvd K M (by simpa using sq)
  obtain ⟨i, hi, as⟩ := (dvd_prime_pow prime_X 2).mp dvd
  have e : minpoly K M = X ^ i :=
    eq_of_monic_of_associated (minpoly.monic M.isIntegral) (monic_X_pow i) as
  have two : ¬ i ≤ 1 := by
    intro h
    apply ne
    obtain ⟨c, hc⟩ := pow_dvd_pow (X : K[X]) h
    have z := congrArg (aeval M) hc
    rw [map_mul, ← e, minpoly.aeval, zero_mul, pow_one, aeval_X] at z
    exact z
  rw [e, show i = 2 by omega]

lemma rank_A : (A K).rank = 2 := by
  let C : Matrix (Fin 4) (Fin 2) K := !![1, 0; 0, 0; 0, 1; 0, 0]
  let R : Matrix (Fin 2) (Fin 4) K := !![0, 1, 0, 0; 0, 0, 0, 1]
  have f : (A K) = C * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, R, Matrix.mul_apply, Fin.sum_univ_two]
  have g : C.transpose * (A K) * R.transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, R, Matrix.mul_apply, Fin.sum_univ_four]
  apply le_antisymm
  · rw [f]
    exact (Matrix.rank_mul_le_left C R).trans (by simpa using C.rank_le_width)
  · calc 2 = (1 : Matrix (Fin 2) (Fin 2) K).rank := by simp
      _ ≤ (C.transpose * (A K)).rank := g ▸ Matrix.rank_mul_le_left _ _
      _ ≤ (A K).rank := Matrix.rank_mul_le_right _ _

lemma rank_B : (B K).rank = 1 := by
  let C : Matrix (Fin 4) (Fin 1) K := !![1; 0; 0; 0]
  let R : Matrix (Fin 1) (Fin 4) K := !![0, 1, 0, 0]
  have f : (B K) = C * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, R, Matrix.mul_apply]
  have g : C.transpose * (B K) * R.transpose = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [B, C, R, Matrix.mul_apply, Fin.sum_univ_four]
  apply le_antisymm
  · rw [f]
    exact (Matrix.rank_mul_le_left C R).trans (by simpa using C.rank_le_width)
  · calc 1 = (1 : Matrix (Fin 1) (Fin 1) K).rank := by simp
      _ ≤ (C.transpose * (B K)).rank := g ▸ Matrix.rank_mul_le_left _ _
      _ ≤ (B K).rank := Matrix.rank_mul_le_right _ _


theorem certificate :
    (A K).charpoly = X^4 ∧ (B K).charpoly = X^4 ∧
    minpoly K (A K) = X^2 ∧ minpoly K (B K) = X^2 ∧
    (A K).rank = 2 ∧ (B K).rank = 1 ∧ ¬ IsConj (A K) (B K) := by
  obtain ⟨ac,am⟩ := polynomials K _ (A_sq K) (A_ne K) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A])
  obtain ⟨bc,bm⟩ := polynomials K _ (B_sq K) (B_ne K) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B])
  refine ⟨ac,bc,am,bm,rank_A K, rank_B K,?_⟩
  rintro ⟨P,hP⟩
  have e : A K = (↑P⁻¹ : Matrix (Fin 4) (Fin 4) K) * (B K * P.val) := by
    rw [← hP.eq, ← mul_assoc,P.inv_mul,one_mul]
  have le : (A K).rank ≤ (B K).rank := by
    rw [e]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  rw [rank_A,rank_B] at le
  omega

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Four
