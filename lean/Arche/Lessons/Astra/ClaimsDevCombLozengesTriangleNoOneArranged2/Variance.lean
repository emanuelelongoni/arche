import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Variance

open Matrix Polynomial Shared

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem eval_det_linear (s : ℝ) (M : Matrix ι ι ℝ) :
    (1 + (X : ℝ[X]) • M.map C).det.eval s = (1 + s • M).det := by
  rw [eval_det, matPolyEquiv_eval_eq_map]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (eval s)]
  exact mul_comm _ _

private theorem opposite_factors (s : ℝ) (M : Matrix ι ι ℝ) :
    (1 + s • M) * (1 + (-s) • M) = 1 + s ^ 2 • (-(M * M)) := by
  rw [neg_smul, smul_neg, add_mul, one_mul, mul_add, mul_one, mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  abel

/-- Multiplication at opposite arguments replaces the linear term in the
determinant by a quadratic term, whose coefficient is a trace. -/
private theorem det_coeff (p : ℝ[X]) (a : ℝ) (M : Matrix ι ι ℝ)
    (hp : ∀ s : ℝ, p.eval s = a * (1 + s • M).det) :
    (p * p.comp (C (-1) * X)).coeff 2 = -(a ^ 2) * (M * M).trace := by
  have he : p * p.comp (C (-1) * X) =
      C (a ^ 2) * expand ℝ 2 (1 + (X : ℝ[X]) • (-(M * M)).map C).det := by
    apply Polynomial.funext
    intro s
    rw [eval_mul, eval_comp, eval_mul, eval_C, eval_X, neg_one_mul,
      hp, hp, eval_mul, eval_C, expand_eval, eval_det_linear,
      mul_mul_mul_comm, ← Matrix.det_mul, opposite_factors, ← sq]
  rw [he, coeff_C_mul, coeff_expand (by decide : 0 < 2), ite_eq_left (dvd_refl _)]
  change a ^ 2 * (1 + (X : ℝ[X]) • (-(M * M)).map C).det.coeff 1 = _
  rw [Matrix.coeff_det_one_add_X_smul_one, Matrix.trace_neg, mul_neg, neg_mul]

omit [DecidableEq ι] in
private theorem trace_nonneg (M : Matrix ι ι ℝ) (hM : Mᵀ = M) :
    0 ≤ (M * M).trace := by
  suffices 0 ≤ (M * Mᵀ).trace by rwa [hM] at this
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem opposite_coeff (p : ℝ[X]) :
    (p * p.comp (C (-1) * X)).coeff 2 = 2 * p.coeff 0 * p.coeff 2 - (p.coeff 1) ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, comp_C_mul_X_coeff]
  norm_num
  ring

private def counts {Ω : Type} [Fintype Ω] (f : Ω → ℕ) : ℝ[X] :=
  ∑ x, (1 + X) ^ (f x)

private theorem counts_coeff {Ω : Type} [Fintype Ω] (f : Ω → ℕ) :
    (counts f * (counts f).comp (C (-1) * X)).coeff 2 =
      (Fintype.card Ω : ℝ) * ((∑ x, (f x : ℝ) ^ 2) - ∑ x, (f x : ℝ)) -
      (∑ x, (f x : ℝ)) ^ 2 := by
  rw [opposite_coeff]
  simp [counts, coeff_one_add_X_pow, Nat.cast_choose_two,
    mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, sq]
  ring

private theorem bound {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℕ)
    (h : (counts f * (counts f).comp (C (-1) * X)).coeff 2 ≤ 0) :
    Shared.variance f ≤ Shared.mean f := by
  rw [counts_coeff] at h
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [Shared.variance, Shared.mean, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  apply (div_le_div_iff_of_pos_right hn).mpr
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  linarith

/-- A symmetric determinant with a Gram perturbation controls the variance of
the count it generates. No positivity hypothesis on the base matrix is needed. -/
theorem gram_bound {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (f : Ω → ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) ι ℝ)
    (k : ℝ) (hG : Gᵀ = G)
    (h : ∀ s : ℝ, (∑ x, (1+s) ^ (f x)) = k * (G + s • (D * Dᵀ)).det) :
    Shared.variance f ≤ Shared.mean f := by
  have ha : k * G.det = (Fintype.card Ω : ℝ) := by simpa using (h 0).symm
  have hu : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    exact hn.ne (by simpa [hz] using ha)
  let M := Dᵀ * G⁻¹ * D
  have hM : Mᵀ = M := by
    simp only [M, transpose_mul, transpose_transpose, transpose_nonsing_inv, hG,
      Matrix.mul_assoc]
  have hp (s : ℝ) : (counts f).eval s = (Fintype.card Ω : ℝ) * (1 + s • M).det := by
    simp only [counts, eval_finsetSum, eval_pow, eval_add, eval_one, eval_X]
    rw [h, ← Matrix.smul_mul, Matrix.det_add_mul _ _ hu, Matrix.mul_smul, ← mul_assoc, ha]
  apply bound
  rw [det_coeff _ _ _ hp]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (trace_nonneg M hM)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Variance
