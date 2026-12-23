import Mathlib

namespace Arche.Lessons.CommutativeRings.DeterminantTrick

open Polynomial Matrix
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} (x : Fin n → M) (gen : Submodule.span R (Set.range x) = ⊤)
  (I : Ideal R)

private lemma adjugateStep (φ : Module.End R M) (B : Matrix (Fin n) (Fin n) R[X])
    (rows : ∀ i, ∑ j, (aeval φ (B i j)) (x j) = 0) :
    ∀ i, (aeval φ B.det) (x i) = 0 := by
  intro i
  have multiplied : ∑ j, (aeval φ ((B.adjugate * B) i j)) (x j) = 0 := by
    simp only [Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp]
    rw [Finset.sum_comm]
    simp_rw [← map_sum, rows, map_zero, Finset.sum_const_zero]
  rw [adjugate_mul] at multiplied
  rw [Finset.sum_eq_single i] at multiplied
  · simpa using multiplied
  · intro j _ h
    simp [Ne.symm h]
  · simp

include gen in
private lemma polynomial (φ : Module.End R M) (h : LinearMap.range φ ≤ I • ⊤) :
    ∃ p : R[X], aeval φ p = 0 ∧ p.natDegree ≤ n ∧ p.coeff n = 1 ∧
      ∀ j, p.coeff j ∈ I ^ (n - j) := by
  classical
  obtain ⟨A, e, entries⟩ := Matrix.isRepresentation.toEnd_exists_mem_ideal R x gen φ I h
  have rep := Matrix.isRepresentation.toEnd_represents R x gen A
  rw [e, Matrix.represents_iff'] at rep
  -- Representation matrices store images in columns. Transpose for the row equations.
  let D := A.val.transpose
  let B := D.charmatrix
  have rows (i : Fin n) : ∑ j, (aeval φ (B i j)) (x j) = 0 := by
    have diag : ∑ j, (aeval φ (diagonal (fun _ : Fin n => (X : R[X])) i j)) (x j) =
        φ (x i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp only [B, charmatrix_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib,
      diag, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      D, transpose_apply, rep, sub_self]
  have kill : aeval φ D.charpoly = 0 :=
    LinearMap.ext_on_range gen (adjugateStep x φ B rows)
  have coeff (j : ℕ) : D.charpoly.coeff j ∈ I ^ (n - j) := by
    -- The determinant expansion has n-j factors from the ideal in degree j.
    simpa using Matrix.coeff_charpoly_mem_ideal_pow (M := D) (I := I)
      (fun i j => entries j i) j
  refine ⟨D.charpoly, kill, ?_, ?_, coeff⟩
  · cases subsingleton_or_nontrivial R
    · simp [Subsingleton.elim D.charpoly 0]
    · simp
  · cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim _ _
    · have deg : D.charpoly.natDegree = n := by simp
      exact (congrArg D.charpoly.coeff deg.symm).trans D.charpoly_monic

include gen in
/-- ring.comm.determinant-trick.proof (a), indexing coefficients by exponent j = n-k. -/
theorem annihilation (φ : Module.End R M) (h : LinearMap.range φ ≤ I • ⊤) :
    ∃ c : ℕ → R, (∀ j < n, c j ∈ I ^ (n - j)) ∧
      φ ^ n + ∑ j ∈ Finset.range n, c j • φ ^ j = 0 := by
  obtain ⟨p, kill, bound, top, coeff⟩ := polynomial x gen I φ h
  refine ⟨p.coeff, fun j _ => coeff j, ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le bound), Finset.sum_range_succ,
    top, one_smul, add_comm] at kill
  exact kill

include gen in
/-- ring.comm.determinant-trick.proof (b), specializing to the identity. -/
theorem identity (full : I • (⊤ : Submodule R M) = ⊤) :
    ∃ a ∈ I, ∀ y : M, (1 - a) • y = 0 := by
  obtain ⟨c, coeff, eq⟩ := annihilation x gen I 1 (by rw [full]; exact le_top)
  let t := ∑ j ∈ Finset.range n, c j
  have ht : t ∈ I := by
    apply I.sum_mem
    intro j hj
    exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)) (coeff j
      (Finset.mem_range.mp hj))
  refine ⟨-t, I.neg_mem ht, fun y => ?_⟩
  have kill := DFunLike.congr_fun eq y
  simpa [t, sub_neg_eq_add, add_smul, Finset.sum_smul, LinearMap.sum_apply] using kill

include gen in
/-- ring.comm.determinant-trick.proof, both conclusions for the given generating family. -/
theorem trick (φ : Module.End R M) (h : LinearMap.range φ ≤ I • ⊤) :
    (∃ c : ℕ → R, (∀ j < n, c j ∈ I ^ (n - j)) ∧
      φ ^ n + ∑ j ∈ Finset.range n, c j • φ ^ j = 0) ∧
    (I • (⊤ : Submodule R M) = ⊤ → ∃ a ∈ I, ∀ y : M, (1 - a) • y = 0) :=
  ⟨annihilation x gen I φ h, identity x gen I⟩

end Arche.Lessons.CommutativeRings.DeterminantTrick
