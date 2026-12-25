import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false

namespace Arche.Developments.FourZeros.Claim4

open Polynomial Finset

/-!
Certificate for the claim `m4` of `dev.lin.annihilate.own.four-zeros`, stated in the problem "What
commutes with the adjugate". The proof is that of the page: with `B(t) = adj(tI - A)` the
coefficients of `(tI - A) B(t) = χ(t) I` give `B_k = A B_(k+1) + c_(k+1) I`, and `B_0 = adj(-A)`.
-/

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix `B_k` of the page: the coefficient of `t^k` in the adjugate of `tI - A`. -/
noncomputable def B (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  (matPolyEquiv A.charmatrix.adjugate).coeff k

/-- Comparing the coefficients of `t^(k+1)`: `B_k = A B_(k+1) + c_(k+1) I`. -/
theorem B_step (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    B A k = A * B A (k + 1) + A.charpoly.coeff (k + 1) • (1 : Matrix (Fin n) (Fin n) R) := by
  have h := congrArg matPolyEquiv (Matrix.mul_adjugate A.charmatrix)
  rw [map_mul, Matrix.matPolyEquiv_charmatrix, matPolyEquiv_smul_one] at h
  have h' := congrArg (fun p : (Matrix (Fin n) (Fin n) R)[X] => p.coeff (k + 1)) h
  simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map,
    Algebra.algebraMap_eq_smul_one] at h'
  exact sub_eq_iff_eq_add'.1 h'

/-- Using the last equation `N` times. -/
theorem B_zero_eq (A : Matrix (Fin n) (Fin n) R) (N : ℕ) :
    B A 0 = A ^ N * B A N + ∑ i ∈ range N, A.charpoly.coeff (i + 1) • A ^ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, B_step A N, sum_range_succ, mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm, mul_one]
    abel

/-- Putting `t = 0`: `B_0 = adj(-A)`. -/
theorem B_zero (A : Matrix (Fin n) (Fin n) R) : B A 0 = (-A).adjugate := by
  have h := matPolyEquiv_eval_eq_map A.charmatrix.adjugate 0
  rw [map_zero, ← coeff_zero_eq_eval_zero] at h
  rw [B, h, ← coe_evalRingHom, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Every characteristic polynomial has the form `t^n + c_(n-1) t^(n-1) + ... + c_0`. -/
theorem exists_coeff (A : Matrix (Fin n) (Fin n) R) :
    ∃ c : ℕ → R, A.charpoly = X ^ n + ∑ i ∈ range n, C (c i) * X ^ i := by
  nontriviality R
  refine ⟨A.charpoly.coeff, ?_⟩
  simpa using A.charpoly_monic.as_sum

/-- Let `A` be an `n` by `n` matrix over a commutative ring, `n ≥ 1`. Its characteristic polynomial
is `t^n + c_(n-1) t^(n-1) + ... + c_0` for some `c`, and for all such `c`
`adj(A) = (-1)^(n-1) (A^(n-1) + c_(n-1) A^(n-2) + ... + c_1 I)`. Every matrix that commutes with `A`
commutes with `adj(A)`. -/
theorem certificate (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (∃ c : ℕ → R, A.charpoly = X ^ n + ∑ i ∈ range n, C (c i) * X ^ i) ∧
    (∀ c : ℕ → R, A.charpoly = X ^ n + ∑ i ∈ range n, C (c i) * X ^ i →
      A.adjugate = (-1 : R) ^ (n - 1) •
        (A ^ (n - 1) + ∑ i ∈ range (n - 1), c (i + 1) • A ^ i)) ∧
    ∀ D : Matrix (Fin n) (Fin n) R, D * A = A * D → D * A.adjugate = A.adjugate * D := by
  have key : ∀ c : ℕ → R, A.charpoly = X ^ n + ∑ i ∈ range n, C (c i) * X ^ i →
      A.adjugate = (-1 : R) ^ (n - 1) •
        (A ^ (n - 1) + ∑ i ∈ range (n - 1), c (i + 1) • A ^ i) := by
    intro c hc
    have hcoeff : ∀ k, A.charpoly.coeff k = (if k = n then 1 else 0) + if k < n then c k else 0 := by
      intro k
      rw [hc]
      simp [coeff_X_pow]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    set d := (matPolyEquiv A.charmatrix.adjugate).natDegree
    have h0 : B A (k + 1 + d) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 := B_zero_eq A (k + 1 + d)
    rw [h0, mul_zero, zero_add, sum_range_add, sum_range_succ,
      sum_eq_zero (s := range d) (fun i _ => by
        rw [hcoeff, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, zero_smul]),
      hcoeff, ite_eq_left rfl, ite_eq_right (by omega), add_zero, add_zero, one_smul,
      sum_congr rfl (fun i hi => by
        have := mem_range.1 hi
        rw [hcoeff, ite_eq_right (by omega), ite_eq_left (by omega), zero_add]), B_zero] at h1
    have h2 : (-A).adjugate = (-1 : R) ^ k • A.adjugate := by
      rw [← neg_one_smul R A, Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel]
    rw [Nat.add_sub_cancel, add_comm (A ^ k), ← h1, h2, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]
  refine ⟨exists_coeff A, key, fun D hD => ?_⟩
  obtain ⟨c, hc⟩ := exists_coeff A
  have hD' : Commute D A := hD
  rw [key c hc]
  exact ((hD'.pow_right _).add_right
    (Commute.sum_right _ _ _ fun i _ => (hD'.pow_right i).smul_right _)).smul_right _

end Arche.Developments.FourZeros.Claim4
