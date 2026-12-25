import Arche.Lessons.Optimisation.Conjugate

/-!
Conjugate gradients count the different eigenvalues (`lin.numeric.few-eigenvalues`).

`K A b k` is the span of `b, Ab, …, A^(k-1) b`, and `Run A b x r p` says that the sequences
`x, r, p` obey the rules of the method of conjugate gradients from the start `0`, as long as the
residual is not `0`. Both come from the certificate of `ana.optimisation.conjugate`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.FewEigenvalues

open Module Polynomial Arche.Lessons.Optimisation.Conjugate
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Module.End ℝ E} {a b : E}

/-- The finite set of the different eigenvalues of `A`. -/
def eigs (A : Module.End ℝ E) : Finset ℝ :=
  (Module.End.finite_hasEigenvalue A).toFinset

lemma mem_eigs {t : ℝ} : t ∈ eigs A ↔ A.HasEigenvalue t := by
  simp [eigs]

/-- `Q(t) = ∏ (1 - t / λ)`, the product over the numbers `λ` in `S`. -/
def Q (S : Finset ℝ) : ℝ[X] := ∏ l ∈ S, (1 - C l⁻¹ * X)

lemma Q_zero (S : Finset ℝ) : (Q S).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, Q, eval_prod]
  simp

lemma Q_degree (S : Finset ℝ) : (Q S).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
  compute_degree

/-- Step 1: `Q(t) = 1 - t p(t)`, and `p` has only coefficients below `d`. -/
lemma Q_split (S : Finset ℝ) :
    ∃ p : ℝ[X], Q S = 1 - p * X ∧ ∀ i, S.card ≤ i → p.coeff i = 0 := by
  refine ⟨-(Q S).divX, ?_, fun i hi => ?_⟩
  · have h := divX_mul_X_add (Q S)
    rw [Q_zero, C_1] at h
    linear_combination -h
  · rw [coeff_neg, coeff_divX, coeff_eq_zero_of_natDegree_lt, neg_zero]
    exact (Q_degree S).trans_lt (by omega)

/-- Step 1: `Q(A)` is `0` on each vector of a basis of eigenvectors, so it is `0`. -/
lemma Q_vanish (s : A.IsSymmetric) (pos : ∀ t, A.HasEigenvalue t → 0 < t) :
    aeval A (Q (eigs A)) = 0 := by
  apply (basis s).toBasis.ext
  intro i
  have hi := s.hasEigenvector_eigenvectorBasis (n := finrank ℝ E) rfl i
  have ev := s.hasEigenvalue_eigenvalues (n := finrank ℝ E) rfl i
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply,
    Module.End.aeval_apply_of_hasEigenvector hi, Q, eval_prod]
  rw [Finset.prod_eq_zero (mem_eigs.mpr ev), zero_smul]
  have ne := (pos _ ev).ne'
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ne
  simp [inv_mul_cancel₀ ne]

/-- Step 1: the solution lies in the span of `b, Ab, …, A^(d-1) b`. -/
lemma solution_mem (s : A.IsSymmetric) (pos : ∀ t, A.HasEigenvalue t → 0 < t)
    (sol : A a = b) : a ∈ K A b (eigs A).card := by
  obtain ⟨p, hp, small⟩ := Q_split (eigs A)
  have h := congrArg (fun T : Module.End ℝ E => T a) (Q_vanish s pos)
  simp only [hp, map_sub, map_one, map_mul, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, sol, LinearMap.zero_apply] at h
  rw [sub_eq_zero.mp h, aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply]
  by_cases hi : i < (eigs A).card
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [small i (not_lt.mp hi), zero_smul]
    exact Submodule.zero_mem _

/-- Step 2, all eigenvalues equal: `A = λ I`. -/
lemma scalar (s : A.IsSymmetric) {l : ℝ} (one : ∀ t, A.HasEigenvalue t → t = l) (v : E) :
    A v = l • v := by
  have : A = l • LinearMap.id := by
    apply (basis s).toBasis.ext
    intro i
    have hi := s.hasEigenvector_eigenvectorBasis (n := finrank ℝ E) rfl i
    rw [OrthonormalBasis.coe_toBasis]
    refine (Module.End.mem_eigenspace_iff.mp hi.1).trans ?_
    rw [one _ (s.hasEigenvalue_eigenvalues (n := finrank ℝ E) rfl i)]
    rfl
  rw [this]; rfl

/-- Step 2, at least two eigenvalues: if the method has not ended before the step `d`, then
`x_d` is the best point of a space that contains the solution. -/
lemma several (s : A.IsSymmetric) {m L : ℝ} (sp : spectrumIn A m L) (hm : 0 < m) (hl : m < L)
    (sol : A a = b) {x r p : ℕ → E} (run : Run A b x r p) {d : ℕ} (mem : a ∈ K A b d) :
    ∃ k ≤ d, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a := by
  obtain ⟨least, method⟩ := conjugate s sp hm hl sol
  obtain ⟨krylov, k, -, live, zero, hit⟩ := method x r p run
  rcases le_or_gt k d with h | h
  · exact ⟨k, h, live, zero, hit⟩
  have live' : ∀ i < d, r i ≠ 0 := fun i hi => live i (hi.trans h)
  have best := (krylov d live').2.1 a mem
  have gap := expand s b a (x d)
  rw [sol, sub_self, inner_zero_left, sub_zero] at gap
  have same : x d = a := by
    by_contra ne
    linarith [positive s sp hm _ (sub_ne_zero.mpr ne)]
  have res := (invariant s (positive s sp hm) run live').res
  rw [same, sol, sub_self] at res
  exact absurd res (live d h)

/-- `lin.numeric.few-eigenvalues.proof`. Let `A` be symmetric with positive eigenvalues, `d` the
number of its different eigenvalues, and `A a = b`. Then `a` lies in the span of
`b, Ab, …, A^(d-1) b`, and every run of the method of conjugate gradients from `0` ends at `a`
after `k ≤ d` steps. -/
theorem fewEigenvalues (s : A.IsSymmetric) (pos : ∀ t, A.HasEigenvalue t → 0 < t)
    (sol : A a = b) :
    a ∈ K A b (eigs A).card ∧ ∀ x r p, Run A b x r p →
      ∃ k ≤ (eigs A).card, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a := by
  have mem := solution_mem s pos sol
  refine ⟨mem, fun x r p run => ?_⟩
  obtain ⟨x0, r0, p0⟩ := run.init
  rcases Nat.lt_or_ge 1 (eigs A).card with two | one
  · -- the smallest and the largest eigenvalue are different
    have ne : (eigs A).Nonempty := Finset.card_pos.mp (by omega)
    exact several s (m := (eigs A).min' ne) (L := (eigs A).max' ne)
      (fun t ht => ⟨Finset.min'_le _ _ (mem_eigs.mpr ht), Finset.le_max' _ _ (mem_eigs.mpr ht)⟩)
      (pos _ (mem_eigs.mp (Finset.min'_mem _ ne)))
      (Finset.min'_lt_max'_of_card _ two) sol run mem
  rcases Nat.lt_or_ge 0 (eigs A).card with h | h
  · -- one eigenvalue
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (show (eigs A).card = 1 by omega)
    have lp : 0 < l := pos l (mem_eigs.mp (by simp [hl]))
    have act := scalar s (l := l) fun t ht => by simpa [hl] using mem_eigs.mpr ht
    by_cases hb : b = 0
    · refine ⟨0, by omega, by simp, by rw [r0, hb], ?_⟩
      rw [act, hb] at sol
      rw [x0, (smul_eq_zero.mp sol).resolve_left lp.ne']
    have nb : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
    obtain ⟨x1, r1, -⟩ := run.next 0 (by rwa [r0])
    have α : ‖r 0‖ ^ 2 / ⟪p 0, A (p 0)⟫ = l⁻¹ := by
      rw [r0, p0, act, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [α] at x1 r1
    refine ⟨1, by omega, fun i hi => ?_, ?_, ?_⟩
    · rwa [Nat.lt_one_iff.mp hi, r0]
    · rw [r1, r0, p0, act, inv_smul_smul₀ lp.ne', sub_self]
    · rw [x1, x0, p0, zero_add, ← sol, act, inv_smul_smul₀ lp.ne']
  · -- no eigenvalue: the space is 0
    have z : (eigs A).card = 0 := by omega
    have a0 : a = 0 := by simpa [z, K] using mem
    exact ⟨0, by omega, by simp, by rw [r0, ← sol, a0, map_zero], by rw [x0, a0]⟩

/-- `lin.numeric.few-eigenvalues.proof` for a symmetric real `n` by `n` matrix. -/
theorem fewEigenvalues_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (sym : M.IsSymm)
    (pos : ∀ t, Module.End.HasEigenvalue (Matrix.toEuclideanLin M) t → 0 < t)
    (a b : EuclideanSpace ℝ (Fin n)) (sol : Matrix.toEuclideanLin M a = b) :
    let d := (eigs (Matrix.toEuclideanLin M)).card
    a ∈ Submodule.span ℝ ((fun i : ℕ => ((Matrix.toEuclideanLin M) ^ i) b) '' Set.Iio d) ∧
    ∀ x r p, Run (Matrix.toEuclideanLin M) b x r p →
      ∃ k ≤ d, (∀ i < k, r i ≠ 0) ∧ r k = 0 ∧ x k = a := by
  have h : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact sym
  exact fewEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr h) pos sol

end

end Arche.Lessons.Next.C4Numeric.FewEigenvalues
