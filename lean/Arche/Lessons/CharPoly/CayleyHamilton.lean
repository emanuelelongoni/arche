import Mathlib

open Matrix Polynomial
noncomputable section
namespace Arche.Lessons.CharPoly.CayleyHamilton
variable {R : Type*} [CommRing R] {n : ℕ}

private lemma topZero (A : Matrix (Fin n) (Fin n) R) :
    (matPolyEquiv A.charmatrix.adjugate).coeff n = 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    ext i j
    rw [matPolyEquiv_coeff_apply, adjugate_fin_succ_eq_det_submatrix, Matrix.zero_apply]
    apply coeff_eq_zero_of_natDegree_lt
    apply Nat.lt_succ_of_le
    refine natDegree_mul_le.trans ?_
    have signBound : ((-1 : R[X]) ^ (j.val + i.val)).natDegree = 0 := by
      exact Nat.eq_zero_of_le_zero ((natDegree_pow_le).trans (by simp))
    rw [signBound, zero_add, det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro k _
        exact (charmatrix_apply_natDegree_le (M := A) _ _).trans (by split <;> decide)
      _ = n := by simp

/-- lin.charpoly.cayley-hamilton.proof-by-the-adjugate -/
theorem byAdjugate (A : Matrix (Fin n) (Fin n) R) : aeval A A.charpoly = 0 := by
  nontriviality R
  let B := matPolyEquiv A.charmatrix.adjugate
  have identity : (X - C A) * B = A.charpoly.map (algebraMap R _) := by
    rw [← matPolyEquiv_charmatrix, ← matPolyEquiv_smul_one]
    unfold B
    rw [← map_mul, mul_adjugate]
    rfl
  let prev := fun i => (X * B).coeff i
  have equations (i : ℕ) : prev i - A * B.coeff i = algebraMap R _ (A.charpoly.coeff i) := by
    rw [sub_mul] at identity
    simpa [prev, coeff_sub, coeff_C_mul, coeff_map] using
      congrArg (fun p : (Matrix (Fin n) (Fin n) R)[X] => p.coeff i) identity
  let term := fun i : ℕ => A ^ i * prev i
  have weighted (i : ℕ) : A.charpoly.coeff i • A ^ i = term i - term (i+1) := by
    rw [Algebra.smul_def, Algebra.commutes, ← equations, mul_sub, ← mul_assoc, ← pow_succ]
    simp [term, prev, coeff_X_mul]
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin]
  simp_rw [weighted]
  rw [Finset.sum_range_sub']
  simp [term, prev, coeff_X_mul, B, topZero]

private def D : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,0]

/-- lin.charpoly.false-substitution.witness -/
theorem traceWitness :
    (∀ M : Matrix (Fin 2) (Fin 2) ℚ, M.trace = M 0 0 + M 1 1) ∧
    (0 : Matrix (Fin 2) (Fin 2) ℚ).trace = 0 ∧
    D.charmatrix.trace = 2 * X - 1 ∧
    aeval D D.charmatrix.trace = !![1,0;0,-1] ∧ aeval D D.charmatrix.trace ≠ 0 ∧
    ¬ ∃ B, D.charmatrix * B = D.charmatrix.trace • (1 : Matrix (Fin 2) (Fin 2) ℚ[X]) := by
  have f : D.charmatrix.trace = 2 * X - 1 := by
    simp [trace, Fin.sum_univ_two, D]
  have e : aeval D D.charmatrix.trace = !![1,0;0,-1] := by
    rw [f, map_sub, map_mul, map_ofNat, aeval_X, map_one, two_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.one_apply]
  refine ⟨by simp [trace, Fin.sum_univ_two], trace_zero _ _, f, e, ?_, ?_⟩
  · rw [e]
    intro h
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  · rintro ⟨B,h⟩
    rw [f] at h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ[X] => eval 1 (M 0 0)) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, D, charmatrix_apply, eval_sub] at this

private def F : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,0]

/-- lin.charpoly.eg-fibonacci -/
theorem fibonacci :
    F.trace = 1 ∧ F.det = -1 ∧ F.charpoly = X^2 - X - 1 ∧ F^2 = F + 1 ∧
    (∀ k : ℕ, F^(k+1) = (Nat.fib (k+1) : ℤ) • F + (Nat.fib k : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      F^(k+1) = !![(Nat.fib (k+2) : ℤ), Nat.fib (k+1); Nat.fib (k+1), Nat.fib k] ∧
      (Nat.fib (k+2) : ℤ) * Nat.fib k - (Nat.fib (k+1) : ℤ)^2 = (-1 : ℤ)^(k+1)) ∧
    (Nat.fib 6 = 8 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ (8 : ℤ)*3-5^2 = -1) := by
  have tr : F.trace = 1 := by simp [F, trace, Fin.sum_univ_two]
  have dt : F.det = -1 := by simp [F, det_fin_two]
  have cp : F.charpoly = X^2 - X - 1 := by simp [charpoly_fin_two, tr, dt, sub_eq_add_neg]
  have sq : F^2 = F + 1 := by
    have h := byAdjugate F
    rw [cp, map_sub, map_sub, map_pow, aeval_X, map_one, sub_eq_zero, sub_eq_iff_eq_add] at h
    exact h.trans (add_comm _ _)
  refine ⟨tr, dt, cp, sq, ?_, by decide⟩
  intro k
  have powers : F^(k+1) = (Nat.fib (k+1) : ℤ) • F + (Nat.fib k : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_two, sq, one_mul,
        smul_add, Nat.fib_add_two, Nat.cast_add, add_smul]
      abel
  have entries : F^(k+1) = !![(Nat.fib (k+2) : ℤ), Nat.fib (k+1); Nat.fib (k+1), Nat.fib k] := by
    rw [powers]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [F, Nat.fib_add_two, add_comm]
  refine ⟨powers, entries, ?_⟩
  have h := congrArg det entries
  simpa [det_pow, dt, det_fin_two, pow_two] using h.symm


/-- lin.charpoly.cayley-hamilton.proof-by-the-adjugate, in dimension two. -/
theorem byAdjugateTwo (A : Matrix (Fin 2) (Fin 2) R) :
    A^2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  nontriviality R
  have e := byAdjugate A
  rw [charpoly_fin_two, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
    ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at e
  exact e

end Arche.Lessons.CharPoly.CayleyHamilton
