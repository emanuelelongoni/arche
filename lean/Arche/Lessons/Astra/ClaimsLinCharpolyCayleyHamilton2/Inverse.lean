import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Inverse

open Matrix Polynomial

variable {R : Type*} [CommRing R]

/-- With n+1 rows, the polynomial in parentheses has degree at most n. -/
theorem inverse {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (h : IsUnit (A.charpoly.coeff 0)) :
    let B := (- (↑h.unit⁻¹ : R)) •
      (A^n + ∑ i ∈ Finset.range n, A.charpoly.coeff (i+1) • A^i)
    A.charpoly.coeff 0 = (-1)^(n+1) * A.det ∧ A * B = 1 ∧ B * A = 1 ∧
    ∀ D, Commute D A → Commute D B := by
  intro B
  have sign : A.charpoly.coeff 0 = (-1)^(n+1) * A.det := by
    rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    simp
  refine ⟨sign, ?_⟩
  have expansion : aeval A A.charpoly.divX =
      A^n + ∑ i ∈ Finset.range n, A.charpoly.coeff (i+1) • A^i := by
    nontriviality R
    have hc : A.charpoly.coeff (n+1) = 1 := by
      simpa only [leadingCoeff, charpoly_natDegree_eq_dim, Fintype.card_fin] using
        A.charpoly_monic.leadingCoeff
    rw [aeval_eq_sum_range' (n := n+1) (by
      rw [natDegree_divX_eq_natDegree_tsub_one, charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega), Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, A.charpoly.divX.coeff i • A^i)]
    simp only [coeff_divX, hc, one_smul]
  have cancel (D : Matrix (Fin (n+1)) (Fin (n+1)) R)
      (hd : D + algebraMap R _ (A.charpoly.coeff 0) = 0) :
      (- (↑h.unit⁻¹ : R)) • D = 1 := by
    rw [eq_neg_of_add_eq_zero_left hd, Algebra.algebraMap_eq_smul_one,
      neg_smul, smul_neg, neg_neg, smul_smul]
    have hu : (↑h.unit⁻¹ : R) * A.charpoly.coeff 0 = 1 := h.unit.inv_val
    rw [hu, one_smul]
  have right : A * B = 1 := by
    unfold B
    rw [← expansion, mul_smul_comm]
    apply cancel
    have he := congrArg (aeval A) (X_mul_divX_add A.charpoly)
    rwa [map_add, map_mul, aeval_X, aeval_C, aeval_self_charpoly] at he
  have left : B * A = 1 := by
    unfold B
    rw [← expansion, smul_mul_assoc]
    apply cancel
    have he := congrArg (aeval A) (divX_mul_X_add A.charpoly)
    rwa [map_add, map_mul, aeval_X, aeval_C, aeval_self_charpoly] at he
  refine ⟨right, left, fun D hd => ?_⟩
  change D * B = B * D
  calc
    D * B = B * (A * D) * B := by rw [← mul_assoc, left, one_mul]
    _ = B * D := by rw [← hd.eq, ← mul_assoc B D A, mul_assoc, right, mul_one]

theorem ringElements {S : Type*} [CommRing S] [Algebra R S] (b : S)
    (M : Submodule R S) (fg : M.FG) (one : (1 : S) ∈ M)
    (stable : ∀ x ∈ M, b*x ∈ M) : ∃ p : R[X], p.Monic ∧ aeval b p = 0 := by
  let T : Module.End R M := (Algebra.lmul R S b).restrict stable
  have : Module.Finite R M := Module.Finite.iff_fg.mpr fg
  obtain ⟨p, hp, hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero R T
  let u : M := ⟨1,one⟩
  have eval (q : R[X]) : ((aeval T q) u : S) = aeval b q := by
    induction q using Polynomial.induction_on with
    | C a =>
      rw [aeval_C, aeval_C]
      change a • (1 : S) = _
      rw [Algebra.algebraMap_eq_smul_one]
    | add f g hf hg =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hf hg
    | monomial i a hi =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul (aeval b), aeval_X, aeval_X]
      exact congrArg (b * ·) hi
  refine ⟨p, hp, ?_⟩
  rw [← eval, hz]
  rfl

end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Inverse
