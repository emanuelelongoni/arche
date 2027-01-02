import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Matching

open MvPolynomial

/-- There is a separate variable for each possible person-task pair.
    For an unavailable pair its matrix entry is zero. -/
noncomputable def table (R : Type*) [CommRing R] {n : ℕ} (A : Set (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) := by
  classical
  exact Matrix.of fun i j => if (i,j) ∈ A then X (i,j) else 0

/-- A matching survives evaluation at its own permutation matrix. This separates
    its determinant term from every other one, also in positive characteristic. -/
theorem m6 (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (A : Set (Fin n × Fin n)) :
    (table R A).det ≠ 0 ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, (i, σ i) ∈ A := by
  classical
  constructor
  · intro hn
    by_contra h
    push Not at h
    apply hn
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := h σ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [table, hi]), smul_zero]
  · rintro ⟨σ, hσ⟩ hzero
    let a (p : Fin n × Fin n) : R := if σ p.1 = p.2 then 1 else 0
    have mapped : (eval a).mapMatrix (table R A) = (1 : Matrix (Fin n) (Fin n) R).submatrix σ id := by
      change (table R A).map (eval a) = _
      ext i j
      rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      by_cases hj : σ i = j
      · subst j
        simp [table, hσ i, a]
      · by_cases hij : (i,j) ∈ A <;> simp [table, hij, a, hj]
    have hd := congrArg (eval a) hzero
    rw [RingHom.map_det, mapped, Matrix.det_permute, Matrix.det_one, mul_one, map_zero] at hd
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] at hd

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Matching
