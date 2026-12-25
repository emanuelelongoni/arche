import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated at the
figure "diagonals". Rows and columns are numbered `0, ..., n - 1`; only differences of the numbers
matter here.
-/

/-- Let `A` be an `n` by `n` matrix over a commutative ring whose entries on and below the diagonal
are 0. For `k ≥ 1` the entry `(i, j)` of `A ^ k` is 0 whenever `j < i + k`. So `A ^ n = 0`. -/
theorem certificate {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    (∀ k : ℕ, 1 ≤ k → ∀ i j : Fin n, (j : ℕ) < i + k → (A ^ k) i j = 0) ∧ A ^ n = 0 := by
  have key : ∀ k : ℕ, ∀ i j : Fin n, (j : ℕ) < i + k → (A ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j h
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      omega
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (l : ℕ) < i + k
      · rw [ih i l hl, zero_mul]
      · rw [hA l j (Fin.le_def.2 (by omega)), mul_zero]
  refine ⟨fun k _ => key k, ?_⟩
  ext i j
  exact key n i j (by omega)

end Arche.Developments.HundredthPower.Claim1
