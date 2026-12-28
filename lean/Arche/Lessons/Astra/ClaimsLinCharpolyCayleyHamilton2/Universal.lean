import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Universal

open Matrix Polynomial

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

private theorem specialize (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (aeval A A.charpoly) = aeval (A.map f) (A.map f).charpoly := by
  rw [charpoly_map]
  generalize A.charpoly = p
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, aeval_C, aeval_C]
    ext i j
    simp [algebraMap_eq_diagonal, Matrix.diagonal_apply]; split <;> simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial k a hp =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, hp, Polynomial.map_mul, Polynomial.map_X,
      map_mul (aeval (A.map f)), aeval_X, aeval_X]; rfl

/-- Test the integer polynomial entries on integer points, embedded in the complex numbers. -/
theorem letters (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, aeval A A.charpoly = 0)
    (A : Matrix (Fin n) (Fin n) R) : aeval A A.charpoly = 0 := by
  have intCase (B : Matrix (Fin n) (Fin n) ℤ) : aeval B B.charpoly = 0 := by
    have e := (specialize (Int.castRingHom ℂ) B).trans (h _)
    ext i j
    exact_mod_cast (show ((aeval B B.charpoly i j : ℤ) : ℂ) = 0 from
      congrArg (fun M => M i j) e)
  let U := mvPolynomialX (Fin n) (Fin n) ℤ
  have zero : aeval U U.charpoly = 0 := by
    apply Matrix.ext; intro i j
    apply MvPolynomial.funext
    intro x
    have e := (specialize (MvPolynomial.eval x) U).trans (intCase _)
    rw [Matrix.zero_apply, map_zero]
    exact congrArg (fun M => M i j) e
  let f := MvPolynomial.aeval (R := ℤ) fun p : Fin n × Fin n => A p.1 p.2
  have e := specialize f.toRingHom U
  have hu : U.map f.toRingHom = A := mvPolynomialX_mapMatrix_aeval ℤ A
  rwa [zero, map_zero, hu, eq_comm] at e

private theorem constantAdj (A : Matrix (Fin n) (Fin n) R) :
    ∃ p : R[X], (matPolyEquiv A.charmatrix.adjugate).coeff 0 = aeval A p := by
  let B := matPolyEquiv A.charmatrix.adjugate
  have e : (X - C A) * B = A.charpoly.map (algebraMap R _) := by
    rw [← matPolyEquiv_charmatrix, ← matPolyEquiv_smul_one]
    unfold B
    rw [← map_mul, mul_adjugate]
    rfl
  have step (i : ℕ) : B.coeff i = A * B.coeff (i+1) +
      algebraMap R _ (A.charpoly.coeff (i+1)) := by
    rw [sub_mul] at e
    rw [add_comm, ← sub_eq_iff_eq_add]
    simpa [coeff_sub, coeff_C_mul, coeff_map, coeff_X_mul] using
      congrArg (fun q : (Matrix (Fin n) (Fin n) R)[X] => q.coeff (i+1)) e
  have down (i : ℕ) (hi : i ≤ B.natDegree + 1) : ∃ p : R[X], B.coeff i = aeval A p := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]⟩
    | of_succ i hi ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨X*p + C (A.charpoly.coeff (i+1)), by rw [step, hp, map_add (aeval A), map_mul (aeval A), aeval_X, aeval_C]⟩
  exact down 0 (Nat.zero_le _)

theorem adjugate (A : Matrix (Fin n) (Fin n) R) :
    ∃ p : R[X], A.adjugate = aeval A p := by
  obtain ⟨p, hp⟩ := constantAdj (-A)
  refine ⟨p.comp (-X), ?_⟩
  rw [aeval_comp, map_neg, aeval_X, ← hp]
  let f := evalRingHom (0 : R)
  have he : f.mapMatrix (-A).charmatrix = A := by
    ext i j
    simp [f, charmatrix_apply, diagonal_apply]; split <;> simp
  calc
    _ = f.mapMatrix (-A).charmatrix.adjugate := by rw [RingHom.map_adjugate, he]
    _ = _ := by
      ext i j
      rw [matPolyEquiv_coeff_apply]
      simp [f, coeff_zero_eq_eval_zero]

end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Universal
