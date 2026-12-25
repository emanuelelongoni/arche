import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim2

open Equiv

/-!
Certificate for the claim `m2` of `dev.lin.det.unique.twenty-seven-terms`, stated in the section
"Is there a volume at all?".

The entry in row `i` and column `j` is `A i j`. The indices run through `Fin n`, that is, through
`0, ..., n - 1`. The unit column `e j` is `Pi.single j 1`.
-/

/-- The claim `m2`. -/
theorem certificate {R : Type*} [CommRing R] {n : ℕ} :
    -- two equal columns: the terms cancel in pairs
    (∀ (A : Matrix (Fin n) (Fin n) R) (j k : Fin n), j ≠ k → (∀ i, A i j = A i k) →
      ∀ s : Perm (Fin n),
        s * swap j k ≠ s ∧ (s * swap j k) * swap j k = s ∧
        Perm.sign (s * swap j k) = -Perm.sign s ∧
        ∏ i, A ((s * swap j k) i) i = ∏ i, A (s i) i ∧
        ((Perm.sign s : ℤˣ) : ℤ) * ∏ i, A (s i) i +
          ((Perm.sign (s * swap j k) : ℤˣ) : ℤ) * ∏ i, A ((s * swap j k) i) i = 0) ∧
    -- the determinant is the sum of these terms, and so it is 0 for two equal columns
    (∀ A : Matrix (Fin n) (Fin n) R,
      A.det = ∑ s : Perm (Fin n), ((Perm.sign s : ℤˣ) : ℤ) * ∏ i, A (s i) i) ∧
    (∀ (A : Matrix (Fin n) (Fin n) R) (j k : Fin n), j ≠ k → (∀ i, A i j = A i k) → A.det = 0) ∧
    -- every value at the unit columns belongs to exactly one volume
    (∀ r : R, ∃! f : (Fin n → R) [⋀^Fin n]→ₗ[R] R, f (fun j => Pi.single j 1) = r) := by
  refine ⟨fun A j k hjk h s => ?_, fun A => A.det_apply', fun A j k hjk h =>
    Matrix.det_zero_of_column_eq hjk h, fun r => ?_⟩
  · have sgn : Perm.sign (s * swap j k) = -Perm.sign s := by
      rw [Perm.sign_mul, Perm.sign_swap hjk, mul_neg_one]
    have col (x i : Fin n) : A x (swap j k i) = A x i := by
      by_cases hj : i = j
      · subst hj; rw [swap_apply_left, h]
      · by_cases hk : i = k
        · subst hk; rw [swap_apply_right, h]
        · rw [swap_apply_of_ne_of_ne hj hk]
    have prod : ∏ i, A ((s * swap j k) i) i = ∏ i, A (s i) i := by
      refine Fintype.prod_equiv (swap j k) _ _ fun i => ?_
      rw [col, Perm.mul_apply]
    refine ⟨fun e => ?_, by rw [mul_assoc, swap_mul_self, mul_one], sgn, prod, ?_⟩
    · exact hjk (swap_eq_one_iff.1 (mul_eq_left.1 e))
    · rw [prod, sgn]
      push_cast
      ring
  · have unit : (fun j => Pi.single j 1 : Fin n → Fin n → R) = Pi.basisFun R (Fin n) := by
      funext j; simp
    rw [unit]
    refine ⟨r • (Pi.basisFun R (Fin n)).det, ?_, fun f hf => ?_⟩
    · change r • (Pi.basisFun R (Fin n)).det _ = r
      rw [Module.Basis.det_self, smul_eq_mul, mul_one]
    · rw [f.eq_smul_basis_det (Pi.basisFun R (Fin n)), hf]

end Arche.Developments.TwentySevenTerms.Claim2
