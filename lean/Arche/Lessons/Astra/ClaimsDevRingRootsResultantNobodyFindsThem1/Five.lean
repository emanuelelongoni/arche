import Arche.Lessons.Next.N1Factoring.Meeting

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Five

open Polynomial Arche.Lessons.Next.N1Factoring.Meeting

def M : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 1, 0;
     0, 1, 0, 0, 1;
     1, 0, 1, -1, 0;
     0, 1, 0, -1, -1;
     0, 0, 1, 0, -1]

theorem combination :
    (-2 * X ^ 2 + X + 4) * (X ^ 2 + 1) + (2 * X - 1) * (X ^ 3 - X - 1) = (5 : ℤ[X]) := by
  ring

set_option maxHeartbeats 800000 in
theorem columns : matrix (X ^ 2 + 1) (X ^ 3 - X - 1) 2 3 = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, matrix, column, coeff_X_pow_mul', coeff_add, coeff_sub, coeff_X_pow,
      coeff_X, coeff_one]

set_option maxHeartbeats 800000 in
theorem determinant : M.det = 5 := by
  norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

local instance primeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem meeting (p : ℕ) (hp : p.Prime) :
    (∃ (E : Type) (_ : Field E) (_ : CharP E p), Meet E (X ^ 2 + 1) (X ^ 3 - X - 1)) ↔ p = 5 := by
  constructor
  · rintro ⟨E, _, _, z, hz, hz'⟩
    have h := congrArg (aeval z) combination
    rw [map_add, map_mul, hz, map_mul, hz', map_ofNat, mul_zero, mul_zero, add_zero] at h
    apply (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
    exact (CharP.cast_eq_zero_iff E p 5).mp (by simpa using h.symm)
  · rintro rfl
    refine ⟨ZMod 5, inferInstance, inferInstance, 2, ?_, ?_⟩ <;>
      simp only [map_add, map_sub, map_pow, aeval_X, map_one] <;> decide

theorem m4 :
    ((-2 * X ^ 2 + X + 4) * (X ^ 2 + 1) + (2 * X - 1) * (X ^ 3 - X - 1) = (5 : ℤ[X])) ∧
    matrix (X ^ 2 + 1) (X ^ 3 - X - 1) 2 3 = M ∧
    M.det = 5 ∧
    ∀ p : ℕ, p.Prime →
      ((∃ (E : Type) (_ : Field E) (_ : CharP E p), Meet E (X ^ 2 + 1) (X ^ 3 - X - 1)) ↔ p = 5) :=
  ⟨combination, columns, determinant, meeting⟩

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Five
