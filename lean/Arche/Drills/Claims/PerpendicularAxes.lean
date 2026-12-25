import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/spectral.yaml` assert or presuppose. -/

namespace Arche.Drills.Claims.PerpendicularAxes

open Finset Polynomial Module
open scoped RealInnerProductSpace Matrix

/-! ### Ordered eigenvalues, and spans of eigenvectors -/

section Tools

/-- The numbers `l 0 ≥ l 1 ≥ …` are the eigenvalues of the matrix `A`, ordered by size, and each is written as
often as it occurs: the characteristic polynomial is the product of the `X - l i`. -/
def Eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) : Prop :=
  Antitone l ∧ A.charpoly = ∏ i, (X - C (l i))

/-- An ordered list is determined by the product of the `X - l i`. -/
theorem antitone_unique {n : ℕ} {l m : Fin n → ℝ} (hl : Antitone l) (hm : Antitone m)
    (h : ∏ i, (X - C (l i)) = ∏ i, (X - C (m i))) : l = m := by
  have key : ∀ f : Fin n → ℝ, (∏ i, (X - C (f i))).roots = (List.ofFn f : Multiset ℝ) := by
    intro f
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)]
    simp [Fin.univ_val_map]
  have h1 := congrArg Polynomial.roots h
  rw [key, key, Multiset.coe_eq_coe] at h1
  exact List.ofFn_injective (h1.eq_of_sortedGE hl.sortedGE_ofFn hm.sortedGE_ofFn)

variable {n : ℕ}

/-- A symmetric matrix has exactly one ordered list of eigenvalues. -/
theorem eigenvalues_exist {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : ∃! l, Eigenvalues A l := by
  have hT : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hc : (Matrix.toEuclideanLin A).charpoly = A.charpoly :=
    Matrix.charpoly_toLin A (PiLp.basisFun 2 ℝ (Fin n))
  refine ⟨hT.eigenvalues hn, ⟨hT.eigenvalues_antitone hn, ?_⟩, fun m hm => ?_⟩
  · rw [← hc, hT.charpoly_eq hn]; rfl
  · refine antitone_unique hm.1 (hT.eigenvalues_antitone hn) ?_
    rw [← hm.2, ← hc, hT.charpoly_eq hn]; rfl

/-- A symmetric matrix has an orthonormal basis of eigenvectors that belong to the ordered eigenvalues. -/
theorem Eigenvalues.basis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {l : Fin n → ℝ}
    (h : Eigenvalues A l) : ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i, Matrix.toEuclideanLin A (u i) = l i • u i := by
  have hT : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hA
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hc : (Matrix.toEuclideanLin A).charpoly = A.charpoly :=
    Matrix.charpoly_toLin A (PiLp.basisFun 2 ℝ (Fin n))
  have e : l = hT.eigenvalues hn := by
    refine antitone_unique h.1 (hT.eigenvalues_antitone hn) ?_
    rw [← h.2, ← hc, hT.charpoly_eq hn]; rfl
  exact ⟨hT.eigenvectorBasis hn, fun i => by rw [e]; exact hT.apply_eigenvectorBasis hn i⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The span of the basis vectors with an index in `S`. -/
noncomputable def part (u : OrthonormalBasis (Fin n) ℝ E) (S : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : S => u i)

theorem finrank_part (u : OrthonormalBasis (Fin n) ℝ E) (S : Finset (Fin n)) :
    finrank ℝ (part u S) = S.card := by
  have := finrank_span_eq_card
    (u.orthonormal.linearIndependent.comp (Subtype.val : S → Fin n) Subtype.val_injective)
  rw [Fintype.card_coe] at this
  exact this

theorem inner_part {u : OrthonormalBasis (Fin n) ℝ E} {S : Finset (Fin n)} {v : E} (hv : v ∈ part u S)
    {j : Fin n} (hj : j ∉ S) : ⟪u j, v⟫ = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact u.orthonormal.2 (fun h => hj (h ▸ i.2))
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- In a basis of eigenvectors `⟨T v, v⟩` is the sum of the `l i ⟨u i, v⟩²`. -/
theorem form_eq (u : OrthonormalBasis (Fin n) ℝ E) {T : E →ₗ[ℝ] E} {l : Fin n → ℝ}
    (h : ∀ i, T (u i) = l i • u i) (v : E) : ⟪T v, v⟫ = ∑ i, l i * ⟪u i, v⟫ ^ 2 := by
  conv_lhs => rw [← u.sum_repr v]
  rw [map_sum, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, h, real_inner_smul_left, real_inner_smul_left, u.sum_repr, u.repr_apply_apply]
  ring

theorem norm_eq (u : OrthonormalBasis (Fin n) ℝ E) (v : E) : ⟪v, v⟫ = ∑ i, ⟪u i, v⟫ ^ 2 := by
  have := form_eq u (T := LinearMap.id) (l := fun _ => 1) (fun i => by simp) v
  simpa using this

/-- On the span of eigenvectors with eigenvalues at most `c` one has `⟨T v, v⟩ ≤ c ⟨v, v⟩`. -/
theorem form_le {u : OrthonormalBasis (Fin n) ℝ E} {T : E →ₗ[ℝ] E} {l : Fin n → ℝ}
    (h : ∀ i, T (u i) = l i • u i) {S : Finset (Fin n)} {c : ℝ} (hc : ∀ i ∈ S, l i ≤ c) {v : E}
    (hv : v ∈ part u S) : ⟪T v, v⟫ ≤ c * ⟪v, v⟫ := by
  rw [form_eq u h, norm_eq u, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [inner_part hv hi]

/-- On the span of eigenvectors with eigenvalues at least `c` one has `c ⟨v, v⟩ ≤ ⟨T v, v⟩`. -/
theorem le_form {u : OrthonormalBasis (Fin n) ℝ E} {T : E →ₗ[ℝ] E} {l : Fin n → ℝ}
    (h : ∀ i, T (u i) = l i • u i) {S : Finset (Fin n)} {c : ℝ} (hc : ∀ i ∈ S, c ≤ l i) {v : E}
    (hv : v ∈ part u S) : c * ⟪v, v⟫ ≤ ⟪T v, v⟫ := by
  rw [form_eq u h, norm_eq u, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
  · simp [inner_part hv hi]

/-- Two subspaces have more than `0` in common if their dimensions add up to more than that of the space. -/
theorem common_two [FiniteDimensional ℝ E] {U W : Submodule ℝ E}
    (h : finrank ℝ E < finrank ℝ U + finrank ℝ W) : ∃ v ∈ U, v ∈ W ∧ v ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 := Submodule.finrank_le (U ⊔ W)
  have h3 : U ⊓ W ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h1
    omega
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨v, hv.1, hv.2, h0⟩

/-- Three subspaces have more than `0` in common if their dimensions add up to more than twice that of the
space. -/
theorem common_three [FiniteDimensional ℝ E] {U V W : Submodule ℝ E}
    (h : 2 * finrank ℝ E < finrank ℝ U + finrank ℝ V + finrank ℝ W) :
    ∃ v ∈ U, v ∈ V ∧ v ∈ W ∧ v ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h2 := Submodule.finrank_le (U ⊔ V)
  obtain ⟨v, hv, hw, h0⟩ := common_two (U := U ⊓ V) (W := W) (by omega)
  exact ⟨v, hv.1, hv.2, hw, h0⟩

theorem inner_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin A v, v⟫ = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- The eigenvalues of a matrix of size two: `p ≥ q` with the right sum and the right product. -/
theorem eigenvalues_two (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ) :
    Eigenvalues A ![p, q] ↔ q ≤ p ∧ A 0 0 + A 1 1 = p + q ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = p * q := by
  have ha : Antitone ![p, q] ↔ q ≤ p := by
    constructor
    · intro h; simpa using h (Fin.zero_le 1)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  rw [Eigenvalues, ha, Matrix.charpoly_fin_two, Fin.prod_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    simp at h0 h1
    constructor <;> linarith
  · rw [h1, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, C_add, C_mul]
    ring

end Tools

/-! ### One row less -/

section OneRowLess

variable {m n : ℕ}

/-- The general form of the interlacing theorem. The columns of `J` are orthonormal, and `B = Jᵀ A J`. If the sizes
differ by `k`, then the eigenvalue number `i` of `B` lies between the eigenvalues number `i + k` and `i` of `A`. -/
theorem interlacing_compression {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {J : Matrix (Fin n) (Fin m) ℝ}
    (hJ : Jᵀ * J = 1) {l : Fin n → ℝ} {μ : Fin m → ℝ} (hl : Eigenvalues A l)
    (hμ : Eigenvalues (Jᵀ * A * J) μ) (i : Fin m) (j : Fin n) :
    ((j : ℕ) ≤ i → μ i ≤ l j) ∧ ((i : ℕ) + n ≤ j + m → l j ≤ μ i) := by
  have hB : (Jᵀ * A * J).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  obtain ⟨u, hu⟩ := hl.basis hA
  obtain ⟨w, hw⟩ := hμ.basis hB
  let F : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toLpLin 2 2 J
  have hF : ∀ x, (F x).ofLp = J *ᵥ x.ofLp := fun x => by simp [F]
  have hn : ∀ x, ⟪F x, F x⟫ = ⟪x, x⟫ := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [hF, star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  have hq : ∀ x, ⟪Matrix.toEuclideanLin A (F x), F x⟫ = ⟪Matrix.toEuclideanLin (Jᵀ * A * J) x, x⟫ := by
    intro x
    rw [inner_toEuclideanLin, inner_toEuclideanLin, hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ Jᵀ, Matrix.vecMul_transpose]
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := hn x
    rw [hx, inner_zero_left] at this
    exact inner_self_eq_zero.1 this.symm
  have hd : ∀ S, finrank ℝ ((part w S).map F) = S.card := fun S => by
    rw [← (Submodule.equivMapOfInjective F hi _).finrank_eq, finrank_part]
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have i2 := i.2
  have j2 := j.2
  constructor
  · intro hij
    obtain ⟨v, h1, ⟨x, hx, rfl⟩, h0⟩ := common_two (U := part u (Ici j)) (W := (part w (Iic i)).map F) (by
      rw [hd, finrank_part, hE, Fin.card_Ici, Fin.card_Iic]; omega)
    have hp : 0 < ⟪F x, F x⟫ := real_inner_self_pos.2 h0
    have a1 := form_le hu (c := l j) (fun k hk => hl.1 (mem_Ici.1 hk)) h1
    have a2 := le_form hw (c := μ i) (fun k hk => hμ.1 (mem_Iic.1 hk)) hx
    rw [hq, hn] at a1
    rw [hn] at hp
    exact le_of_mul_le_mul_right (a2.trans a1) hp
  · intro hij
    obtain ⟨v, h1, ⟨x, hx, rfl⟩, h0⟩ := common_two (U := part u (Iic j)) (W := (part w (Ici i)).map F) (by
      rw [hd, finrank_part, hE, Fin.card_Ici, Fin.card_Iic]; omega)
    have hp : 0 < ⟪F x, F x⟫ := real_inner_self_pos.2 h0
    have a1 := le_form hu (c := l j) (fun k hk => hl.1 (mem_Iic.1 hk)) h1
    have a2 := form_le hw (c := μ i) (fun k hk => hμ.1 (mem_Ici.1 hk)) hx
    rw [hq, hn] at a1
    rw [hn] at hp
    exact le_of_mul_le_mul_right (a1.trans a2) hp

/-- Assignment `one-row-less`, part 5. Keep only the `m` rows and the same `m` columns that `e` names, so leave out
any `n - m` of them. Then the eigenvalue number `i` of what is left is at most the eigenvalue number `i` of `A`, and
at least the one number `i + (n - m)`. -/
theorem interlacing_general {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (e : Fin m ↪ Fin n)
    {l : Fin n → ℝ} {μ : Fin m → ℝ} (hl : Eigenvalues A l) (hμ : Eigenvalues (A.submatrix e e) μ)
    (i : Fin m) (j : Fin n) :
    ((j : ℕ) = i → μ i ≤ l j) ∧ ((j : ℕ) = i + (n - m) → l j ≤ μ i) := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  let J : Matrix (Fin n) (Fin m) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e
  have hJ : Jᵀ * J = 1 := by
    ext a b
    simp [J, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  have hB : Jᵀ * A * J = A.submatrix e e := by
    ext a b
    simp [J, Matrix.mul_apply, Matrix.one_apply]
  have := interlacing_compression hA hJ hl (hB ▸ hμ) i j
  exact ⟨fun h => this.1 h.le, fun h => this.2 (by omega)⟩

/-- Assignment `one-row-less`, parts 2 and 3: the interlacing theorem of Cauchy, for every size `n + 1` (also for
`n = 0`, where it says nothing). Leave out the last row and the last column of a symmetric matrix. Then each
eigenvalue of `B` lies between two neighbouring eigenvalues of `A`: `l 0 ≥ μ 0 ≥ l 1 ≥ μ 1 ≥ … ≥ l n`. Eigenvalues
that occur more than once are written more than once. -/
theorem interlacing {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.IsSymm) {l : Fin (n + 1) → ℝ}
    {μ : Fin n → ℝ} (hl : Eigenvalues A l) (hμ : Eigenvalues (A.submatrix Fin.castSucc Fin.castSucc) μ)
    (i : Fin n) : l i.succ ≤ μ i ∧ μ i ≤ l i.castSucc :=
  ⟨(interlacing_general hA Fin.castSuccEmb hl hμ i i.succ).2 (by simp),
    (interlacing_general hA Fin.castSuccEmb hl hμ i i.castSucc).1 (by simp)⟩

/-- Assignment `one-row-less`, part 1, and part 4 for `n = 2`. For given eigenvalues `p ≥ q` the number at the upper
left can be every number from `q` to `p`, and no other. -/
theorem corner_two {p q : ℝ} (hpq : q ≤ p) (a : ℝ) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ Eigenvalues A ![p, q] ∧ A 0 0 = a) ↔ q ≤ a ∧ a ≤ p := by
  constructor
  · rintro ⟨A, hA, h, rfl⟩
    obtain ⟨-, h1, h2⟩ := (eigenvalues_two A p q).1 h
    have h3 : A 1 0 = A 0 1 := hA.apply 0 1
    rw [h3] at h2
    have h4 : 0 ≤ (p - A 0 0) * (A 0 0 - q) := by
      rw [show (p - A 0 0) * (A 0 0 - q) = A 0 1 * A 0 1 by linear_combination (-A 0 0) * h1 + h2]
      exact mul_self_nonneg _
    constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
  · rintro ⟨h1, h2⟩
    have h3 : 0 ≤ (p - a) * (a - q) := mul_nonneg (by linarith) (by linarith)
    refine ⟨!![a, √((p - a) * (a - q)); √((p - a) * (a - q)), p + q - a], ?_, ?_, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [eigenvalues_two]
      have := Real.mul_self_sqrt h3
      refine ⟨hpq, by simp, ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [this]; ring

/-- Assignment `one-row-less`, the first check of the note. -/
theorem check_three : Eigenvalues !![(2 : ℝ), 1, 0; 1, 2, 1; 0, 1, 2] ![2 + √2, 2, 2 - √2] ∧
    Eigenvalues (!![(2 : ℝ), 1, 0; 1, 2, 1; 0, 1, 2].submatrix Fin.castSucc Fin.castSucc) ![3, 1] := by
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  constructor
  · constructor
    · refine Fin.antitone_iff_succ_le.2 fun i => ?_
      fin_cases i <;> simp [h2]
    · have h : (C √2 : ℝ[X]) * C √2 = 2 := by
        rw [← C_mul, Real.mul_self_sqrt (by norm_num)]; rfl
      have e2 : (C 2 : ℝ[X]) = 2 := rfl
      rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
      simp [e2]
      linear_combination (X - 2) * h
  · rw [eigenvalues_two]
    simp [Fin.castSucc]
    norm_num

/-- Assignment `one-row-less`, the second check of the note. If `A` has the eigenvalues `1, 0, 0`, then `B` has the
eigenvalue `0`; the other one lies between `0` and `1`. -/
theorem check_rank_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (h : Eigenvalues A ![1, 0, 0])
    {μ : Fin 2 → ℝ} (hμ : Eigenvalues (A.submatrix Fin.castSucc Fin.castSucc) μ) :
    μ 1 = 0 ∧ 0 ≤ μ 0 ∧ μ 0 ≤ 1 := by
  have h0 := interlacing hA h hμ 0
  have h1 := interlacing hA h hμ 1
  have e1 : (![1, 0, 0] : Fin 3 → ℝ) (Fin.succ 1) = 0 := rfl
  have e2 : (![1, 0, 0] : Fin 3 → ℝ) (Fin.castSucc 1) = 0 := rfl
  have e3 : (![1, 0, 0] : Fin 3 → ℝ) (Fin.succ 0) = 0 := rfl
  have e4 : (![1, 0, 0] : Fin 3 → ℝ) (Fin.castSucc 0) = 1 := rfl
  rw [e1, e2] at h1
  rw [e3, e4] at h0
  exact ⟨le_antisymm h1.2 h1.1, h0⟩

end OneRowLess

/-! ### The eigenvalues of a sum -/

section Sum

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {a b c : Fin n → ℝ}

/-- Assignment `eigenvalues-of-a-sum`, part 1. The sum of all eigenvalues is the trace. -/
theorem trace_eq (hA : A.IsSymm) (ha : Eigenvalues A a) : A.trace = ∑ i, a i := by
  have h := (show A.IsHermitian from hA).splits_charpoly
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits h, ha.2,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)]
  simp [List.sum_ofFn]

/-- Assignment `eigenvalues-of-a-sum`, part 1. The eigenvalues of `A + B` have the sum of all eigenvalues of `A` and
of `B` as their sum. -/
theorem sum_eq (hA : A.IsSymm) (hB : B.IsSymm) (ha : Eigenvalues A a) (hb : Eigenvalues B b)
    (hc : Eigenvalues (A + B) c) : ∑ i, c i = ∑ i, a i + ∑ i, b i := by
  rw [← trace_eq hA ha, ← trace_eq hB hb, ← trace_eq (hA.add hB) hc, Matrix.trace_add]

/-- Assignment `eigenvalues-of-a-sum`, part 4: the inequalities of Weyl, with their proof by three spans. Counted
from `0`, the eigenvalue number `r` of `A + B` is at most the sum of number `p` of `A` and number `q` of `B` if
`p + q ≤ r`, and at least this sum if `r + (n - 1) ≤ p + q`. -/
theorem weyl (hA : A.IsSymm) (hB : B.IsSymm) (ha : Eigenvalues A a) (hb : Eigenvalues B b)
    (hc : Eigenvalues (A + B) c) (p q r : Fin n) :
    ((p : ℕ) + q ≤ r → c r ≤ a p + b q) ∧ ((r : ℕ) + (n - 1) ≤ p + q → a p + b q ≤ c r) := by
  obtain ⟨u, hu⟩ := ha.basis hA
  obtain ⟨v, hv⟩ := hb.basis hB
  obtain ⟨w, hw⟩ := hc.basis (hA.add hB)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hs : ∀ x, ⟪Matrix.toEuclideanLin (A + B) x, x⟫ =
      ⟪Matrix.toEuclideanLin A x, x⟫ + ⟪Matrix.toEuclideanLin B x, x⟫ := fun x => by
    rw [map_add, LinearMap.add_apply, inner_add_left]
  have p2 := p.2
  have q2 := q.2
  have r2 := r.2
  constructor
  · intro h
    obtain ⟨x, h1, h2, h3, h0⟩ := common_three (U := part u (Ici p)) (V := part v (Ici q)) (W := part w (Iic r))
      (by rw [finrank_part, finrank_part, finrank_part, hE, Fin.card_Ici, Fin.card_Ici, Fin.card_Iic]; omega)
    have a1 := form_le hu (c := a p) (fun k hk => ha.1 (mem_Ici.1 hk)) h1
    have a2 := form_le hv (c := b q) (fun k hk => hb.1 (mem_Ici.1 hk)) h2
    have a3 := le_form hw (c := c r) (fun k hk => hc.1 (mem_Iic.1 hk)) h3
    rw [hs] at a3
    exact le_of_mul_le_mul_right (by linarith) (real_inner_self_pos.2 h0)
  · intro h
    obtain ⟨x, h1, h2, h3, h0⟩ := common_three (U := part u (Iic p)) (V := part v (Iic q)) (W := part w (Ici r))
      (by rw [finrank_part, finrank_part, finrank_part, hE, Fin.card_Iic, Fin.card_Iic, Fin.card_Ici]; omega)
    have a1 := le_form hu (c := a p) (fun k hk => ha.1 (mem_Iic.1 hk)) h1
    have a2 := le_form hv (c := b q) (fun k hk => hb.1 (mem_Iic.1 hk)) h2
    have a3 := form_le hw (c := c r) (fun k hk => hc.1 (mem_Ici.1 hk)) h3
    rw [hs] at a3
    exact le_of_mul_le_mul_right (by linarith) (real_inner_self_pos.2 h0)

/-- Assignment `eigenvalues-of-a-sum`, part 1. The largest eigenvalue of `A + B` is at most the largest eigenvalue of
`A` plus the largest eigenvalue of `B`. -/
theorem largest_le {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {a b c : Fin (n + 1) → ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : Eigenvalues A a) (hb : Eigenvalues B b)
    (hc : Eigenvalues (A + B) c) : c 0 ≤ a 0 + b 0 :=
  (weyl hA hB ha hb hc 0 0 0).1 (by simp)

/-- Assignment `eigenvalues-of-a-sum`, part 4. Two bounds for the second largest eigenvalue of `A + B`. -/
theorem second_le {n : ℕ} {A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {a b c : Fin (n + 2) → ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (ha : Eigenvalues A a) (hb : Eigenvalues B b)
    (hc : Eigenvalues (A + B) c) : c 1 ≤ a 0 + b 1 ∧ c 1 ≤ a 1 + b 0 :=
  ⟨(weyl hA hB ha hb hc 0 1 1).1 (by simp), (weyl hA hB ha hb hc 1 0 1).1 (by simp)⟩

/-- Assignment `eigenvalues-of-a-sum`, part 5. If all eigenvalues of `B` lie between `-ε` and `ε`, then each
eigenvalue moves by at most `ε`, if the eigenvalues of `A` and of `A + B` are both ordered by size. -/
theorem moves_le (hA : A.IsSymm) (hB : B.IsSymm) (ha : Eigenvalues A a) (hb : Eigenvalues B b)
    (hc : Eigenvalues (A + B) c) {ε : ℝ} (hε : ∀ i, |b i| ≤ ε) (i : Fin n) : |c i - a i| ≤ ε := by
  have i2 := i.2
  have h1 := (weyl hA hB ha hb hc i ⟨0, by omega⟩ i).1 (by simp)
  have h2 := (weyl hA hB ha hb hc i ⟨n - 1, by omega⟩ i).2 (by simp)
  have h3 := abs_le.1 (hε ⟨0, by omega⟩)
  have h4 := abs_le.1 (hε ⟨n - 1, by omega⟩)
  rw [abs_le]
  constructor <;> linarith

/-- Assignment `eigenvalues-of-a-sum`, part 5. The bound `ε` is reached, for every `A`: add `B = ε I`. -/
theorem moves_eq (ha : Eigenvalues A a) (ε : ℝ) :
    Eigenvalues (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => ε) ∧
      Eigenvalues (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun i => a i + ε) := by
  constructor
  · refine ⟨antitone_const, ?_⟩
    rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal]
  · refine ⟨fun i j h => by simpa using ha.1 h, ?_⟩
    have h : (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly = A.charpoly.comp (X - C ε) := by
      rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
      congr 1
      ext1 i j
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [hij]
    rw [h, ha.2, Polynomial.prod_comp]
    refine prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, C_add]
    ring

/-- Assignment `eigenvalues-of-a-sum`, the hint of part 2. Every symmetric matrix of size two is a multiple of `I`
plus a matrix with the rows `x, y` and `y, -x`, and the second one has the eigenvalues `√(x² + y²)` and
`-√(x² + y²)`. -/
theorem hint_two : (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsSymm → ∃ t x y : ℝ, M = t • 1 + !![x, y; y, -x]) ∧
    ∀ x y : ℝ, Eigenvalues !![x, y; y, -x] ![√(x ^ 2 + y ^ 2), -√(x ^ 2 + y ^ 2)] := by
  constructor
  · intro M hM
    refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, M 0 1, ?_⟩
    have := hM.apply 0 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [this] <;> ring
  · intro x y
    have h := Real.mul_self_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
    have h0 := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
    rw [eigenvalues_two]
    refine ⟨by linarith, by simp, ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-- Assignment `eigenvalues-of-a-sum`, part 2: which pairs occur. Let `a₀ ≥ a₁` and `b₀ ≥ b₁`. The numbers `c₀, c₁`,
the larger one first, are the eigenvalues of `A + B` for some symmetric `A` and `B` with the eigenvalues `a₀, a₁` and
`b₀, b₁` exactly if they have the right sum and `c₀` lies between the larger one of `a₀ + b₁` and `a₁ + b₀`, and
`a₀ + b₀`. -/
theorem pairs_two {a₀ a₁ b₀ b₁ : ℝ} (ha : a₁ ≤ a₀) (hb : b₁ ≤ b₀) (c₀ c₁ : ℝ) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ B.IsSymm ∧ Eigenvalues A ![a₀, a₁] ∧
      Eigenvalues B ![b₀, b₁] ∧ Eigenvalues (A + B) ![c₀, c₁]) ↔
    c₀ + c₁ = a₀ + a₁ + b₀ + b₁ ∧ max (a₀ + b₁) (a₁ + b₀) ≤ c₀ ∧ c₀ ≤ a₀ + b₀ := by
  constructor
  · rintro ⟨A, B, hA, hB, h1, h2, h3⟩
    have s := sum_eq hA hB h1 h2 h3
    have k1 := (weyl hA hB h1 h2 h3 0 1 0).2 (by simp)
    have k2 := (weyl hA hB h1 h2 h3 1 0 0).2 (by simp)
    have k3 := largest_le hA hB h1 h2 h3
    simp [Fin.sum_univ_two] at s k1 k2 k3
    exact ⟨by linarith, max_le k1 k2, k3⟩
  · rintro ⟨s, h1, h2⟩
    have k1 := (le_max_left _ _).trans h1
    have k2 := (le_max_right _ _).trans h1
    -- half the distances of the eigenvalues
    obtain ⟨α, hα⟩ : ∃ α, α = (a₀ - a₁) / 2 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = (b₀ - b₁) / 2 := ⟨_, rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (c₀ - c₁) / 2 := ⟨_, rfl⟩
    obtain ⟨x, y, hxy, hs⟩ : ∃ x y : ℝ, x * x + y * y = β * β ∧ (α + x) * (α + x) + y * y = σ * σ := by
      by_cases h0 : α = 0
      · have : σ = β := by linarith
        exact ⟨β, 0, by ring, by rw [h0, this]; ring⟩
      · have hp : 0 < α := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have e : 2 * α * ((σ * σ - α * α - β * β) / (2 * α)) = σ * σ - α * α - β * β := by field_simp
        generalize (σ * σ - α * α - β * β) / (2 * α) = x at e
        have u1 : x ≤ β := by
          have : 2 * α * x ≤ 2 * α * β := by
            nlinarith [mul_nonneg (show 0 ≤ α + β - σ by linarith) (show 0 ≤ α + β + σ by linarith)]
          exact le_of_mul_le_mul_left this (by linarith)
        have u2 : -β ≤ x := by
          have : 2 * α * (-β) ≤ 2 * α * x := by
            nlinarith [mul_nonneg (show 0 ≤ σ - (α - β) by linarith) (show 0 ≤ σ + (α - β) by linarith)]
          exact le_of_mul_le_mul_left this (by linarith)
        have hy := Real.mul_self_sqrt (show 0 ≤ β * β - x * x by nlinarith)
        exact ⟨x, √(β * β - x * x), by linarith, by linarith⟩
    refine ⟨!![a₀, 0; 0, a₁], !![(b₀ + b₁) / 2 + x, y; y, (b₀ + b₁) / 2 - x], ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [eigenvalues_two]; simp [ha]
    · rw [eigenvalues_two]
      refine ⟨hb, by simp, ?_⟩
      simp
      subst hβ
      linarith
    · rw [eigenvalues_two]
      refine ⟨by linarith, by simp; linarith, ?_⟩
      simp
      subst hα hσ
      have hc : c₁ = a₀ + a₁ + b₀ + b₁ - c₀ := by linarith
      subst hc
      linarith

/-- Assignment `eigenvalues-of-a-sum`, the first check of the note. For the eigenvalues `4, 0` and `2, 0` the pairs
that occur are `3 + s, 3 - s` with `1 ≤ s ≤ 3`, and all of these. -/
theorem check_pairs (c₀ c₁ : ℝ) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ B.IsSymm ∧ Eigenvalues A ![4, 0] ∧
      Eigenvalues B ![2, 0] ∧ Eigenvalues (A + B) ![c₀, c₁]) ↔
    ∃ s : ℝ, 1 ≤ s ∧ s ≤ 3 ∧ c₀ = 3 + s ∧ c₁ = 3 - s := by
  rw [pairs_two (by norm_num) (by norm_num)]
  norm_num
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨c₀ - 3, by linarith, by linarith, by ring, by linarith⟩
  · rintro ⟨s, h1, h2, rfl, rfl⟩
    exact ⟨by ring, by linarith, by linarith⟩

/-- Assignment `eigenvalues-of-a-sum`, the second check of the note. If `A` and `B` of size three both have the
eigenvalues `1, 0, 0`, then the smallest eigenvalue of `A + B` is `0`. -/
theorem check_zero {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (ha : Eigenvalues A ![1, 0, 0]) (hb : Eigenvalues B ![1, 0, 0]) {c : Fin 3 → ℝ}
    (hc : Eigenvalues (A + B) c) : c 2 = 0 := by
  have h1 := (weyl hA hB ha hb hc 1 1 2).1 (by simp)
  have h2 := (weyl hA hB ha hb hc 2 2 2).2 (by simp)
  simp at h1 h2
  exact le_antisymm h1 h2

end Sum

/-! ### Two subspaces -/

section TwoSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection onto `U`, as a linear map of the whole space. -/
noncomputable abbrev proj (U : Submodule ℝ E) : E →ₗ[ℝ] E := U.starProjection.toLinearMap

theorem proj_mem (U : Submodule ℝ E) (x : E) : proj U x ∈ U := U.starProjection_apply_mem x

theorem proj_eq_self {U : Submodule ℝ E} {x : E} : proj U x = x ↔ x ∈ U :=
  Submodule.starProjection_eq_self_iff

theorem proj_symm (U : Submodule ℝ E) (x y : E) : ⟪proj U x, y⟫ = ⟪x, proj U y⟫ :=
  U.starProjection_isSymmetric x y

theorem proj_eq_zero {U : Submodule ℝ E} {x : E} : proj U x = 0 ↔ x ∈ Uᗮ :=
  Submodule.starProjection_apply_eq_zero_iff U

/-- Assignment `two-subspaces`, part 1. If `U` and `W` are the lines of the unit vectors `u` and `w`, then `PQP`
multiplies each vector of `U` by `⟨u, w⟩²`, the square of the cosine of the angle. -/
theorem lines {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {x : E} (hx : x ∈ Submodule.span ℝ {u}) :
    proj (.span ℝ {u}) (proj (.span ℝ {w}) (proj (.span ℝ {u}) x)) = ⟪u, w⟫ ^ 2 • x := by
  have h1 : ∀ y, proj (.span ℝ {u}) y = ⟪u, y⟫ • u := fun y =>
    Submodule.starProjection_unit_singleton ℝ hu y
  have h2 : ∀ y, proj (.span ℝ {w}) y = ⟪w, y⟫ • w := fun y =>
    Submodule.starProjection_unit_singleton ℝ hw y
  rw [proj_eq_self.2 hx]
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [h2, h1, inner_smul_right, inner_smul_right, real_inner_comm, smul_smul]
  congr 1
  rw [real_inner_comm]
  ring

/-- Assignment `two-subspaces`, part 2. `PQ = QP` holds exactly if `U` is the sum of `U ∩ W` and `U ∩ Wᗮ`. -/
theorem commute_iff (U W : Submodule ℝ E) :
    proj U ∘ₗ proj W = proj W ∘ₗ proj U ↔ U = (U ⊓ W) ⊔ (U ⊓ Wᗮ) := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have h1 : proj W x ∈ U := by
      have := LinearMap.congr_fun h x
      simp only [LinearMap.comp_apply] at this
      rw [proj_eq_self.2 hx] at this
      rw [← this]
      exact proj_mem U _
    refine Submodule.mem_sup.2 ⟨proj W x, ⟨h1, proj_mem W x⟩, x - proj W x, ⟨U.sub_mem hx h1, ?_⟩, by abel⟩
    rw [SetLike.mem_coe, ← proj_eq_zero, map_sub, proj_eq_self.2 (proj_mem W x), sub_self]
  · intro h
    have key : ∀ x, proj W (proj U x) ∈ U := by
      intro x
      have hx : proj U x ∈ (U ⊓ W) ⊔ (U ⊓ Wᗮ) := h ▸ proj_mem U x
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hx
      rw [← e, map_add, proj_eq_self.2 hy.2, proj_eq_zero.2 hz.2, add_zero]
      exact hy.1
    refine LinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    simp only [LinearMap.comp_apply]
    calc ⟪proj U (proj W x), y⟫ = ⟪x, proj W (proj U y)⟫ := by rw [proj_symm, proj_symm]
      _ = ⟪x, proj U (proj W (proj U y))⟫ := by rw [proj_eq_self.2 (key y)]
      _ = ⟪proj U (proj W (proj U x)), y⟫ := by rw [proj_symm, proj_symm, proj_symm]
      _ = ⟪proj W (proj U x), y⟫ := by rw [proj_eq_self.2 (key x)]

/-- Assignment `two-subspaces`, the second check of the note. For two different lines that are not perpendicular
`PQ ≠ QP`. This holds in the plane and in every other space. -/
theorem lines_not_commute {u w : E} (hne : Submodule.span ℝ {u} ≠ Submodule.span ℝ {w}) (hp : ⟪u, w⟫ ≠ 0) :
    proj (.span ℝ {u}) ∘ₗ proj (.span ℝ {w}) ≠ proj (.span ℝ {w}) ∘ₗ proj (.span ℝ {u}) := by
  intro h
  have hu : u ∈ Submodule.span ℝ {u} := Submodule.mem_span_singleton_self u
  have hw : w ∈ Submodule.span ℝ {w} := Submodule.mem_span_singleton_self w
  have h0 : proj (.span ℝ {w}) u ≠ 0 := fun h0 =>
    hp ((real_inner_comm _ _).trans (proj_eq_zero.1 h0 w hw))
  have h1 : proj (.span ℝ {w}) u ∈ Submodule.span ℝ {u} := by
    have := LinearMap.congr_fun h u
    simp only [LinearMap.comp_apply] at this
    rw [proj_eq_self.2 hu] at this
    rw [← this]
    exact proj_mem _ _
  have h2 := proj_mem (.span ℝ {w}) u
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  have r0 : r ≠ 0 := by rintro rfl; exact h0 (by rw [← hr, zero_smul])
  have s0 : s ≠ 0 := by rintro rfl; exact h0 (by rw [← hs, zero_smul])
  apply hne
  rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 r r0) u, hr, ← hs,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 s s0) w]

/-- Assignment `two-subspaces`, part 3. `PQP` is self-adjoint. -/
theorem pqp_symmetric (U W : Submodule ℝ E) : (proj U ∘ₗ proj W ∘ₗ proj U).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [proj_symm, proj_symm, proj_symm]

/-- Assignment `two-subspaces`, part 3. `U` itself has an orthonormal basis of eigenvectors of `PQP`. Its eigenvalues
lie between `0` and `1`. -/
theorem basis_in_subspace (U W : Submodule ℝ E) {k : ℕ} (hk : finrank ℝ U = k) :
    ∃ (u : OrthonormalBasis (Fin k) ℝ U) (c : Fin k → ℝ), (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
      ∀ i, proj U (proj W (proj U (u i))) = c i • (u i : E) := by
  have hT : ((proj U ∘ₗ proj W ∘ₗ proj U).restrict (p := U) (q := U)
      fun x _ => proj_mem U _).IsSymmetric := fun x y => pqp_symmetric U W x y
  have he : ∀ i, proj U (proj W (proj U (hT.eigenvectorBasis hk i))) =
      hT.eigenvalues hk i • (hT.eigenvectorBasis hk i : E) := fun i =>
    congrArg Subtype.val (hT.apply_eigenvectorBasis hk i)
  refine ⟨hT.eigenvectorBasis hk, hT.eigenvalues hk, fun i => ?_, he⟩
  generalize hx : hT.eigenvectorBasis hk i = x at he
  have hn : ⟪(x : E), (x : E)⟫ = 1 := by
    have := (hT.eigenvectorBasis hk).orthonormal.1 i
    rw [hx] at this
    rw [real_inner_self_eq_norm_sq]
    have h2 : ‖(x : E)‖ = 1 := this
    rw [h2]; norm_num
  have h1 : ⟪proj W (x : E), proj W (x : E)⟫ = hT.eigenvalues hk i := by
    have := congrArg (fun y => ⟪y, (x : E)⟫) (hx ▸ he i)
    simp only [real_inner_smul_left, hn, mul_one] at this
    rw [proj_symm, proj_eq_self.2 x.2, ← proj_eq_self.2 (proj_mem W (x : E)), proj_symm] at this
    exact this
  have h2 : ⟪proj W (x : E), proj W (x : E)⟫ ≤ 1 := by
    have h3 : ⟪proj W (x : E), proj W (x : E)⟫ = ⟪(x : E), proj W (x : E)⟫ := by
      rw [proj_symm, proj_eq_self.2 (proj_mem W _)]
    have h4 := real_inner_self_nonneg (x := (x : E) - proj W (x : E))
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hn, real_inner_comm (x : E) (proj W (x : E)), h3] at h4
    rw [h3]
    rw [real_inner_comm] at h4 ⊢
    linarith
  rw [← h1]
  exact ⟨real_inner_self_nonneg, h2⟩

/-- Assignment `two-subspaces`, part 3. Let `u₁` and `u₂` be perpendicular vectors in `U`, and let `PQP u₁ = c u₁`.
Then the projections of `u₁` and `u₂` on `W` are perpendicular, `u₂` is perpendicular to the projection of `u₁`, and
the projection of `u₁` has the length `√c ‖u₁‖`. For the first two statements only one of them has to be an
eigenvector. -/
theorem projections_perpendicular {U W : Submodule ℝ E} {u₁ u₂ : E} (h₁ : u₁ ∈ U) (h₂ : u₂ ∈ U)
    (h : ⟪u₁, u₂⟫ = 0) {c : ℝ} (hc : proj U (proj W (proj U u₁)) = c • u₁) :
    ⟪proj W u₁, proj W u₂⟫ = 0 ∧ ⟪proj W u₁, u₂⟫ = 0 ∧ ‖proj W u₁‖ ^ 2 = c * ‖u₁‖ ^ 2 := by
  have key : ∀ y ∈ U, ⟪proj W u₁, y⟫ = c * ⟪u₁, y⟫ := by
    intro y hy
    rw [← real_inner_smul_left, ← hc, proj_symm U, proj_eq_self.2 hy, proj_eq_self.2 h₁]
  have h3 : ∀ y, ⟪proj W u₁, proj W y⟫ = ⟪proj W u₁, y⟫ := by
    intro y
    rw [← proj_symm, proj_eq_self.2 (proj_mem W u₁)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, key _ h₂, h, mul_zero]
  · rw [key _ h₂, h, mul_zero]
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h3, key _ h₁]

/-- Two perpendicular vectors `x, y` of a plane: there is an orthonormal basis whose first vector is perpendicular to
`y` and whose second vector is perpendicular to `x`. One or both of `x, y` may be `0`. -/
theorem adapted_basis {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {x y : F} (h : ⟪x, y⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ F, ⟪b 0, y⟫ = 0 ∧ ⟪b 1, x⟫ = 0 := by
  have key : ∀ z : F, z ≠ 0 → ∃ b : OrthonormalBasis (Fin 2) ℝ F, ∃ r : ℝ, b 0 = r • z ∧ ⟪b 1, z⟫ = 0 := by
    intro z hz
    have h1 : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm hz
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (ι := Fin 2)
      (by simp [hF]) (v := fun _ => ‖z‖⁻¹ • z) (s := {0})
      ⟨fun i => h1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    refine ⟨b, ‖z‖⁻¹, hb 0 rfl, ?_⟩
    have h2 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
    rw [hb 0 rfl, inner_smul_right] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hz))
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact ⟨(stdOrthonormalBasis ℝ F).reindex (finCongr hF), by simp [hy], by simp [hx]⟩
    · obtain ⟨b, r, -, h1⟩ := key y hy
      exact ⟨b.reindex (Equiv.swap 0 1), by simpa using h1, by simp [hx]⟩
  · obtain ⟨b, r, h0, h1⟩ := key x hx
    exact ⟨b, by rw [h0, real_inner_smul_left, h, mul_zero], h1⟩

/-- Assignment `two-subspaces`, part 4: the bases that it asks for exist, for any two planes in any space, also if the
planes have a line in common or contain perpendicular vectors. The products `⟨u i, w i⟩²` are the eigenvalues of `PQP`
on `U`. -/
theorem principal_bases (U W : Submodule ℝ E) (hU : finrank ℝ U = 2) (hW : finrank ℝ W = 2) :
    ∃ (u : OrthonormalBasis (Fin 2) ℝ U) (w : OrthonormalBasis (Fin 2) ℝ W),
      ⟪(u 0 : E), (w 1 : E)⟫ = 0 ∧ ⟪(u 1 : E), (w 0 : E)⟫ = 0 ∧
      ∀ i, proj U (proj W (proj U (u i))) = ⟪(u i : E), (w i : E)⟫ ^ 2 • (u i : E) := by
  obtain ⟨u, c, -, hc⟩ := basis_in_subspace U W hU
  have h01 : ⟪(u 0 : E), (u 1 : E)⟫ = 0 := u.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hp := (projections_perpendicular (u 0).2 (u 1).2 h01 (hc 0)).1
  obtain ⟨w, h1, h2⟩ := adapted_basis hW (x := ⟨proj W (u 0 : E), proj_mem W _⟩)
    (y := ⟨proj W (u 1 : E), proj_mem W _⟩) hp
  have hq : ∀ i j, ⟪(u i : E), (w j : E)⟫ = ⟪(w j : E), proj W (u i : E)⟫ := fun i j => by
    rw [← proj_symm, proj_eq_self.2 (w j).2, real_inner_comm]
  have e0 : ⟪(u 0 : E), (w 1 : E)⟫ = 0 := (hq 0 1).trans h2
  have e1 : ⟪(u 1 : E), (w 0 : E)⟫ = 0 := (hq 1 0).trans h1
  refine ⟨u, w, e0, e1, fun i => ?_⟩
  have hn : ‖(u i : E)‖ = 1 := u.orthonormal.1 i
  have hl := (projections_perpendicular (u i).2 (U.zero_mem) (inner_zero_right _) (hc i)).2.2
  have hs : ‖proj W (u i : E)‖ ^ 2 = ⟪(u i : E), (w 0 : E)⟫ ^ 2 + ⟪(u i : E), (w 1 : E)⟫ ^ 2 := by
    have := norm_eq w ⟨proj W (u i : E), proj_mem W _⟩
    rw [Fin.sum_univ_two] at this
    rw [hq, hq, ← real_inner_self_eq_norm_sq]
    exact this
  rw [hc i]
  congr 1
  rw [hn, hs] at hl
  fin_cases i
  · simp only [Fin.zero_eta] at hl ⊢; rw [e0] at hl; linarith
  · simp only [Fin.mk_one] at hl ⊢; rw [e1] at hl; linarith

/-- Assignment `two-subspaces`, part 5, for a subspace `S` that `P` and `Q` keep. -/
theorem decomposition_aux (U W : Submodule ℝ E) (k : ℕ) : ∀ S : Submodule ℝ E, finrank ℝ S = k →
    (∀ x ∈ S, proj U x ∈ S) → (∀ x ∈ S, proj W x ∈ S) →
    ∃ s : Finset (Submodule ℝ E), s.sup id = S ∧ (∀ V ∈ s, ∀ V' ∈ s, V ≠ V' → V ⟂ V') ∧
      ∀ V ∈ s, (finrank ℝ V = 1 ∨ finrank ℝ V = 2) ∧ (∀ x ∈ V, proj U x ∈ V) ∧ ∀ x ∈ V, proj W x ∈ V := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hU hW
  by_cases h0 : S = ⊥
  · exact ⟨∅, by simp [h0], by simp, by simp⟩
  -- an eigenvector `x` of `P + Q` in `S`
  have hT : ((proj U + proj W).restrict (p := S) (q := S)
      fun x hx => S.add_mem (hU x hx) (hW x hx)).IsSymmetric := fun x y => by
    change ⟪proj U (x : E) + proj W (x : E), (y : E)⟫ = ⟪(x : E), proj U (y : E) + proj W (y : E)⟫
    rw [inner_add_left, inner_add_right, proj_symm, proj_symm]
  have hpos : 0 < finrank ℝ S := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h => h0 (Submodule.finrank_eq_zero.1 h)
  obtain ⟨x, hx, x0, r, hr⟩ : ∃ x ∈ S, x ≠ 0 ∧ ∃ r : ℝ, proj U x + proj W x = r • x := by
    refine ⟨hT.eigenvectorBasis rfl ⟨0, hpos⟩, Subtype.prop _, ?_, hT.eigenvalues rfl ⟨0, hpos⟩,
      congrArg Subtype.val (hT.apply_eigenvectorBasis rfl ⟨0, hpos⟩)⟩
    simpa using (hT.eigenvectorBasis rfl).orthonormal.ne_zero ⟨0, hpos⟩
  -- the span `V` of `x` and `P x` is kept
  let V : Submodule ℝ E := Submodule.span ℝ {x, proj U x}
  have xV : x ∈ V := Submodule.subset_span (by simp)
  have uV : proj U x ∈ V := Submodule.subset_span (by simp)
  have eW : proj W x = r • x - proj U x := by rw [← hr]; abel
  have wV : proj W x ∈ V := eW ▸ V.sub_mem (V.smul_mem r xV) uV
  have VS : V ≤ S := Submodule.span_le.2 (by rintro y (rfl | rfl); exacts [hx, hU _ hx])
  have VU : ∀ y ∈ V, proj U y ∈ V := fun y hy => by
    have : V ≤ V.comap (proj U) := Submodule.span_le.2 (by
      rintro z (rfl | rfl)
      · exact uV
      · change proj U (proj U x) ∈ V
        rwa [proj_eq_self.2 (proj_mem U x)])
    exact this hy
  have VW : ∀ y ∈ V, proj W y ∈ V := fun y hy => by
    have : V ≤ V.comap (proj W) := Submodule.span_le.2 (by
      rintro z (rfl | rfl)
      · exact wV
      · change proj W (proj U x) ∈ V
        have : proj U x = r • x - proj W x := by rw [← hr]; abel
        rw [this, map_sub, map_smul, proj_eq_self.2 (proj_mem W x)]
        exact V.sub_mem (V.smul_mem r wV) wV)
    exact this hy
  have V1 : 0 < finrank ℝ V := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    have : x ∈ (⊥ : Submodule ℝ E) := Submodule.finrank_eq_zero.1 h ▸ xV
    exact x0 ((Submodule.mem_bot ℝ).1 this)
  have V2 : finrank ℝ V ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x, proj U x} : Finset E)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  -- go on with the vectors of `S` that are perpendicular to `V`
  have hd := Submodule.finrank_add_inf_finrank_orthogonal VS
  obtain ⟨s, h1, h2, h3⟩ := ih (finrank ℝ (Vᗮ ⊓ S : Submodule ℝ E)) (by omega) (Vᗮ ⊓ S) rfl
    (fun y hy => ⟨fun z hz => by rw [← proj_symm]; exact hy.1 _ (VU z hz), hU y hy.2⟩)
    (fun y hy => ⟨fun z hz => by rw [← proj_symm]; exact hy.1 _ (VW z hz), hW y hy.2⟩)
  have hs : ∀ V' ∈ s, V' ≤ Vᗮ := fun V' h => (Finset.le_sup (f := id) h).trans (h1.le.trans inf_le_left)
  refine ⟨insert V s, ?_, ?_, ?_⟩
  · rw [Finset.sup_insert, h1]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection VS
  · intro A hA B hB hne
    rcases Finset.mem_insert.1 hA with rfl | hA <;> rcases Finset.mem_insert.1 hB with rfl | hB
    · exact absurd rfl hne
    · exact (Submodule.isOrtho_iff_le.2 (hs B hB)).symm
    · exact Submodule.isOrtho_iff_le.2 (hs A hA)
    · exact h2 A hA B hB hne
  · intro A hA
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact ⟨by omega, VU, VW⟩
    · exact h3 A hA

/-- Assignment `two-subspaces`, part 5. The whole space is a sum of lines and planes, any two of them are
perpendicular, and `P` and `Q` keep each of them. (The space `0` is the sum of none.) -/
theorem decomposition (U W : Submodule ℝ E) :
    ∃ s : Finset (Submodule ℝ E), s.sup id = ⊤ ∧ (∀ V ∈ s, ∀ V' ∈ s, V ≠ V' → V ⟂ V') ∧
      ∀ V ∈ s, (finrank ℝ V = 1 ∨ finrank ℝ V = 2) ∧ (∀ x ∈ V, proj U x ∈ V) ∧ ∀ x ∈ V, proj W x ∈ V :=
  decomposition_aux U W _ ⊤ rfl (fun _ _ => trivial) fun _ _ => trivial

/-- Assignment `two-subspaces`, part 3: a warning. The whole space can have an orthonormal basis of eigenvectors of
`PQP` that has no vector in `U`. In the plane let `U` be the line of `(1, 0)` and `W` the line of `(0, 1)`. Then
`PQP = 0`, so every orthonormal basis consists of eigenvectors, and some have no vector in `U`. So the eigenvectors
have to be chosen in `U`, as in `basis_in_subspace`. -/
theorem basis_need_not_meet :
    ∃ (U W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))), finrank ℝ U = 1 ∧
      (∀ i, proj U (proj W (proj U (b i))) = (0 : ℝ) • b i) ∧ ∀ i, b i ∉ U := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs : √2 ≠ (0 : ℝ) := by positivity
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1 / √2, 1 / √2], !₂[1 / √2, -(1 / √2)]]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h3 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, h2]; norm_num
    fin_cases i <;> fin_cases j <;> simp [v, PiLp.inner_apply, Fin.sum_univ_two, h3, -inner_self_eq_norm_sq_to_K] <;> norm_num
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  refine ⟨.span ℝ {e 0}, .span ℝ {e 1},
    (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv), ?_, ?_, ?_⟩
  · exact finrank_span_singleton (by intro h; simpa [h] using he 0)
  · intro i
    rw [zero_smul]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (proj_mem (.span ℝ {e 0})
      ((basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv) i))
    have : proj (.span ℝ {e 1}) (e 0) = 0 := by
      refine (Submodule.starProjection_unit_singleton ℝ (he 1) (e 0)).trans ?_
      simp [e, EuclideanSpace.inner_single_left]
    rw [← hr, map_smul, this, smul_zero, map_zero]
  · intro i hi
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hi
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hr
    fin_cases i <;> simp [v, e] at h1
    exact hs h1.symm

/-- Assignment `two-subspaces`, the first check of the note. In `ℝ⁴` let `U` be the span of `e₁, e₂`, and `W` that of
`e₁ + e₃` and `e₂ + √3 e₄`. Then `U` and `W` are planes, and `PQP` multiplies `e₁` by `1/2` and `e₂` by `1/4`. As
`e₁, e₂` is a basis of `U`, these are the eigenvalues of `PQP` on `U`. -/
theorem check_four :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
    let U := Submodule.span ℝ {e 0, e 1}
    let W := Submodule.span ℝ {e 0 + e 2, e 1 + √3 • e 3}
    finrank ℝ U = 2 ∧ finrank ℝ W = 2 ∧
      proj U (proj W (proj U (e 0))) = (1 / 2 : ℝ) • e 0 ∧
      proj U (proj W (proj U (e 1))) = (1 / 4 : ℝ) • e 1 := by
  intro e U W
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have ei : ∀ i j, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => by
    simp [e, EuclideanSpace.inner_single_left]
  have pr : ∀ (a b : EuclideanSpace ℝ (Fin 4)) (x y : EuclideanSpace ℝ (Fin 4)),
      y ∈ Submodule.span ℝ {a, b} → ⟪a, x - y⟫ = 0 → ⟪b, x - y⟫ = 0 → proj (.span ℝ {a, b}) x = y := by
    intro a b x y hy h1 h2
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy fun w hw => ?_
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hw
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, h1, real_inner_comm, h2]
    simp
  have fr : ∀ a b : EuclideanSpace ℝ (Fin 4), a ≠ 0 → b ≠ 0 → ⟪a, b⟫ = 0 →
      finrank ℝ (Submodule.span ℝ {a, b}) = 2 := by
    intro a b ha hb hab
    have : LinearIndependent ℝ ![a, b] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have k1 := congrArg (fun x => ⟪a, x⟫) hst
      have k2 := congrArg (fun x => ⟪b, x⟫) hst
      simp only [inner_add_right, inner_smul_right, inner_zero_right, hab, real_inner_comm a b] at k1 k2
      have a0 := (real_inner_self_pos.2 ha).ne'
      have b0 := (real_inner_self_pos.2 hb).ne'
      simp_all
    have h := finrank_span_eq_card this
    rw [Matrix.range_cons_cons_empty] at h
    simpa using h
  have e0 : proj U (e 0) = e 0 := proj_eq_self.2 (Submodule.subset_span (by simp))
  have e1 : proj U (e 1) = e 1 := proj_eq_self.2 (Submodule.subset_span (by simp))
  have w0 : proj W (e 0) = (1 / 2 : ℝ) • (e 0 + e 2) := by
    refine pr _ _ _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_ ?_ <;>
      simp only [inner_add_left, inner_sub_right, inner_add_right, inner_smul_right, real_inner_smul_left, ei] <;>
      norm_num
  have w1 : proj W (e 1) = (1 / 4 : ℝ) • (e 1 + √3 • e 3) := by
    refine pr _ _ _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_ ?_ <;>
      simp only [inner_add_left, inner_sub_right, inner_add_right, inner_smul_right, real_inner_smul_left, ei] <;>
      norm_num
  have u2 : proj U (e 2) = 0 := by
    refine pr _ _ _ _ (Submodule.zero_mem _) ?_ ?_ <;> simp [ei]
  have u3 : proj U (e 3) = 0 := by
    refine pr _ _ _ _ (Submodule.zero_mem _) ?_ ?_ <;> simp [ei]
  have ne : ∀ i, e i ≠ 0 := fun i h => by simpa [h] using ei i i
  refine ⟨fr _ _ (ne 0) (ne 1) (by simp [ei]), fr _ _ ?_ ?_ ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun x => ⟪e 0, x⟫) h
    simp only [inner_add_right, ei, inner_zero_right] at this
    norm_num at this
  · intro h
    have := congrArg (fun x => ⟪e 1, x⟫) h
    simp only [inner_add_right, inner_smul_right, ei, inner_zero_right] at this
    norm_num at this
  · simp [inner_add_right, inner_add_left, inner_smul_right, ei]
  · rw [e0, w0, map_smul, map_add, e0, u2, add_zero]
  · rw [e1, w1, map_smul, map_add, map_smul, e1, u3, smul_zero, add_zero]

/-- If the vectors `f i` have the same inner products with each other as the vectors `g i`, then an orthogonal map of
the space takes each `f i` to `g i`. -/
theorem exists_isometry {ι : Type*} {f g : ι → E} (h : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫) :
    ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ i, φ (f i) = g i := by
  let F := Finsupp.linearCombination ℝ f
  let G := Finsupp.linearCombination ℝ g
  have hFG : ∀ a, ‖F a‖ = ‖G a‖ := by
    intro a
    have : ⟪F a, F a⟫ = ⟪G a, G a⟫ := by
      simp only [F, G, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
        inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hk : LinearMap.ker F ≤ LinearMap.ker G := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← norm_eq_zero, ← hFG, ha, norm_zero]
  let L : LinearMap.range F →ₗ[ℝ] E := (LinearMap.ker F).liftQ G hk ∘ₗ F.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ a, L ⟨F a, a, rfl⟩ = G a := by
    intro a
    have : F.quotKerEquivRange.symm ⟨F a, a, rfl⟩ = (LinearMap.ker F).mkQ a :=
      F.quotKerEquivRange_symm_apply_image a _
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
    simp
  let I : LinearMap.range F →ₗᵢ[ℝ] E := ⟨L, by
    rintro ⟨_, a, rfl⟩
    rw [hL, ← hFG]
    rfl⟩
  refine ⟨LinearIsometry.toLinearIsometryEquiv I.extend rfl, fun i => ?_⟩
  have h1 : F (Finsupp.single i 1) = f i := by simp [F]
  have h2 : G (Finsupp.single i 1) = g i := by simp [G]
  have h3 := I.extend_apply ⟨F (Finsupp.single i 1), _, rfl⟩
  rw [LinearIsometry.coe_toLinearIsometryEquiv, ← h1, ← h2, ← hL]
  exact h3

/-- What the eigenvectors of `PQP` with an eigenvalue that is not `0` say about `U` and `W`. Here `x` is an
orthonormal basis of the whole space with `PQP x i = c i x i`. -/
theorem pieces (U W : Submodule ℝ E) {k : ℕ} (x : OrthonormalBasis (Fin k) ℝ E) {c : Fin k → ℝ}
    (hx : ∀ i, proj U (proj W (proj U (x i))) = c i • x i) :
    (∀ i, c i ≠ 0 → x i ∈ U) ∧
    (∀ i, c i ≠ 0 → ∀ y ∈ U, ⟪proj W (x i), y⟫ = c i * ⟪x i, y⟫) ∧
    (∀ i, c i ≠ 0 → ∀ y ∈ Wᗮ ⊓ U, ⟪x i, y⟫ = 0) ∧
    (∀ i, c i ≠ 0 → ∀ y ∈ Uᗮ ⊓ W, ⟪proj W (x i), y⟫ = 0) ∧
    Fintype.card {i // c i ≠ 0} + finrank ℝ (Uᗮ ⊓ W : Submodule ℝ E) = finrank ℝ W ∧
    Fintype.card {i // c i ≠ 0} + finrank ℝ (Wᗮ ⊓ U : Submodule ℝ E) = finrank ℝ U ∧
    (Submodule.span ℝ (Set.range fun i : {i // c i ≠ 0} => x i)) ⊔ (Wᗮ ⊓ U) = U ∧
    (Submodule.span ℝ (Set.range fun i : {i // c i ≠ 0} => proj W (x i))) ⊔ (Uᗮ ⊓ W) = W := by
  have mU : ∀ i, c i ≠ 0 → x i ∈ U := by
    intro i hi
    have : x i = (c i)⁻¹ • proj U (proj W (proj U (x i))) := by rw [hx, inv_smul_smul₀ hi]
    rw [this]
    exact U.smul_mem _ (proj_mem U _)
  have hin : ∀ i, c i ≠ 0 → ∀ y ∈ U, ⟪proj W (x i), y⟫ = c i * ⟪x i, y⟫ := by
    intro i hi y hy
    rw [← real_inner_smul_left, ← hx, proj_symm U, proj_eq_self.2 hy, proj_eq_self.2 (mU i hi)]
  have hWW : ∀ a b, ⟪proj W a, proj W b⟫ = ⟪proj W a, b⟫ := by
    intro a b
    rw [← proj_symm, proj_eq_self.2 (proj_mem W a)]
  let X := Submodule.span ℝ (Set.range fun i : {i // c i ≠ 0} => x i)
  let Y := Submodule.span ℝ (Set.range fun i : {i // c i ≠ 0} => proj W (x i))
  have XU : X ≤ U := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact mU i i.2)
  have YW : Y ≤ W := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact proj_mem W _)
  have perp : ∀ {ι : Type} (f : ι → E) (y : E), y ∈ (Submodule.span ℝ (Set.range f))ᗮ ↔ ∀ i, ⟪f i, y⟫ = 0 := by
    intro ι f y
    refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h z hz => ?_⟩
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have eX : Xᗮ ⊓ U = Wᗮ ⊓ U := by
    ext y
    simp only [Submodule.mem_inf]
    refine and_congr_left fun hy => ?_
    rw [perp]
    constructor
    · intro h
      have h0 : proj U (proj W (proj U y)) = 0 := by
        refine InnerProductSpace.ext_inner_left_basis x.toBasis fun i => ?_
        rw [x.coe_toBasis, inner_zero_right, ← proj_symm, ← proj_symm, ← proj_symm, hx, real_inner_smul_left]
        by_cases hi : c i = 0
        · rw [hi, zero_mul]
        · rw [h ⟨i, hi⟩, mul_zero]
      rw [← proj_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), hWW]
      have := congrArg (fun z => ⟪z, y⟫) h0
      simpa only [proj_symm U _ y, proj_eq_self.2 hy, inner_zero_left] using this
    · intro h i
      have h1 := hin i i.2 y hy
      rw [proj_symm, proj_eq_zero.2 h, inner_zero_right] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left i.2
  have eY : Yᗮ ⊓ W = Uᗮ ⊓ W := by
    ext y
    simp only [Submodule.mem_inf]
    refine and_congr_left fun hy => ?_
    rw [perp]
    have h1 : ∀ i, ⟪proj W (x i), y⟫ = ⟪x i, y⟫ := fun i => by rw [proj_symm, proj_eq_self.2 hy]
    constructor
    · intro h
      have h2 : proj U y ∈ Wᗮ ⊓ U := by
        rw [← eX]
        refine ⟨(perp _ _).2 fun i => ?_, proj_mem U y⟩
        rw [← proj_symm, proj_eq_self.2 (mU i i.2), ← h1]
        exact h i
      rw [← proj_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← proj_symm, proj_eq_self.2 (proj_mem U y),
        real_inner_comm]
      exact h2.1 y hy
    · intro h i
      rw [h1]
      exact h _ (mU i i.2)
  have cX : finrank ℝ X = Fintype.card {i // c i ≠ 0} :=
    finrank_span_eq_card (x.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  have cY : finrank ℝ Y = Fintype.card {i // c i ≠ 0} := by
    refine finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i h => ?_) ?_)
    · have h1 := hin i i.2 _ (mU i i.2)
      rw [h, inner_zero_left, real_inner_self_eq_norm_sq, x.orthonormal.1] at h1
      exact i.2 (by simpa using h1.symm)
    · intro i j hij
      change ⟪proj W (x i), proj W (x j)⟫ = 0
      rw [hWW, hin i i.2 _ (mU j j.2), x.orthonormal.2 (fun h => hij (Subtype.ext h)), mul_zero]
  refine ⟨mU, hin, fun i hi y hy => ?_, fun i hi y hy => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eX] at hy
    exact (perp _ _).1 hy.1 ⟨i, hi⟩
  · rw [← eY] at hy
    exact (perp _ _).1 hy.1 ⟨i, hi⟩
  · rw [← eY, ← cY]; exact Submodule.finrank_add_inf_finrank_orthogonal YW
  · rw [← eX, ← cX]; exact Submodule.finrank_add_inf_finrank_orthogonal XU
  · rw [← eX]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection XU
  · rw [← eY]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection YW

/-- Four families of vectors whose inner products with each other are given by the numbers `c i`: this is how the
eigenvectors `a i`, their projections `b i`, and bases `y`, `z` of `U ∩ Wᗮ` and `W ∩ Uᗮ` lie to each other. -/
structure Frame {I : Type} [DecidableEq I] {p q : ℕ} (c : I → ℝ) (a b : I → E) (y : Fin p → E) (z : Fin q → E) :
    Prop where
  aa : ∀ i j, ⟪a i, a j⟫ = if i = j then 1 else 0
  ba : ∀ i j, ⟪b i, a j⟫ = c i * if i = j then 1 else 0
  bb : ∀ i j, ⟪b i, b j⟫ = c i * if i = j then 1 else 0
  yy : ∀ i j, ⟪y i, y j⟫ = if i = j then 1 else 0
  zz : ∀ i j, ⟪z i, z j⟫ = if i = j then 1 else 0
  ay : ∀ i j, ⟪a i, y j⟫ = 0
  az : ∀ i j, ⟪a i, z j⟫ = 0
  bY : ∀ i j, ⟪b i, y j⟫ = 0
  bz : ∀ i j, ⟪b i, z j⟫ = 0
  yz : ∀ i j, ⟪y i, z j⟫ = 0

/-- Two frames with the same numbers are taken to each other by an orthogonal map. -/
theorem Frame.exists_isometry {I : Type} [DecidableEq I] {p q : ℕ} {c : I → ℝ} {a b a' b' : I → E}
    {y y' : Fin p → E} {z z' : Fin q → E} (h : Frame c a b y z) (h' : Frame c a' b' y' z') :
    ∃ φ : E ≃ₗᵢ[ℝ] E, (∀ i, φ (a i) = a' i) ∧ (∀ i, φ (b i) = b' i) ∧ (∀ i, φ (y i) = y' i) ∧
      ∀ i, φ (z i) = z' i := by
  obtain ⟨φ, hφ⟩ := PerpendicularAxes.exists_isometry (f := Sum.elim (Sum.elim a b) (Sum.elim y z))
    (g := Sum.elim (Sum.elim a' b') (Sum.elim y' z')) (by
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [h.aa, h'.aa]
      · rw [real_inner_comm, h.ba, real_inner_comm, h'.ba]
      · rw [h.ay, h'.ay]
      · rw [h.az, h'.az]
      · rw [h.ba, h'.ba]
      · rw [h.bb, h'.bb]
      · rw [h.bY, h'.bY]
      · rw [h.bz, h'.bz]
      · rw [real_inner_comm, h.ay, real_inner_comm, h'.ay]
      · rw [real_inner_comm, h.bY, real_inner_comm, h'.bY]
      · rw [h.yy, h'.yy]
      · rw [h.yz, h'.yz]
      · rw [real_inner_comm, h.az, real_inner_comm, h'.az]
      · rw [real_inner_comm, h.bz, real_inner_comm, h'.bz]
      · rw [real_inner_comm, h.yz, real_inner_comm, h'.yz]
      · rw [h.zz, h'.zz])
  exact ⟨φ, fun i => hφ (.inl (.inl i)), fun i => hφ (.inl (.inr i)), fun i => hφ (.inr (.inl i)),
    fun i => hφ (.inr (.inr i))⟩

theorem frame_of_pieces (U W : Submodule ℝ E) {k : ℕ} (x : OrthonormalBasis (Fin k) ℝ E) {c : Fin k → ℝ}
    (hx : ∀ i, proj U (proj W (proj U (x i))) = c i • x i) {p q : ℕ}
    (y : OrthonormalBasis (Fin p) ℝ (Wᗮ ⊓ U : Submodule ℝ E))
    (z : OrthonormalBasis (Fin q) ℝ (Uᗮ ⊓ W : Submodule ℝ E)) :
    Frame (fun i : {i // c i ≠ 0} => c i) (fun i => x i) (fun i => proj W (x i)) (fun i => (y i : E))
      (fun i => (z i : E)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pieces U W x hx
  have ht := orthonormal_iff_ite.1 x.orthonormal
  have hba : ∀ i j : {i // c i ≠ 0}, ⟪proj W (x i), x j⟫ = c i * if i = j then 1 else 0 := by
    intro i j
    rw [h2 i i.2 _ (h1 j j.2), ht]
    simp only [Subtype.ext_iff]
  constructor
  · intro i j; rw [ht]; simp only [Subtype.ext_iff]
  · exact hba
  · intro i j
    rw [← hba, ← proj_symm, proj_eq_self.2 (proj_mem W _)]
  · exact orthonormal_iff_ite.1 y.orthonormal
  · exact orthonormal_iff_ite.1 z.orthonormal
  · exact fun i j => h3 i i.2 _ (y j).2
  · exact fun i j => (z j).2.1 _ (h1 i i.2)
  · exact fun i j => (y j).2.1 _ (proj_mem W _)
  · exact fun i j => h4 i i.2 _ (z j).2
  · exact fun i j => (z j).2.1 _ (y i).2.2

/-- Assignment `two-subspaces`, part 6. An orthogonal map takes `U` to `U'` and `W` to `W'` exactly if `U` and `U'`
have the same dimension, `W` and `W'` have the same dimension, and `PQP` and `P'Q'P'` have the same eigenvalues, each
occurring equally often. The last is said by the characteristic polynomials on the whole space. -/
theorem pairs_iff (U W U' W' : Submodule ℝ E) :
    (∃ φ : E ≃ₗᵢ[ℝ] E, U.map φ.toLinearEquiv.toLinearMap = U' ∧ W.map φ.toLinearEquiv.toLinearMap = W') ↔
    finrank ℝ U = finrank ℝ U' ∧ finrank ℝ W = finrank ℝ W' ∧
      (proj U ∘ₗ proj W ∘ₗ proj U).charpoly = (proj U' ∘ₗ proj W' ∘ₗ proj U').charpoly := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    refine ⟨(φ.toLinearEquiv.finrank_map_eq U).symm, (φ.toLinearEquiv.finrank_map_eq W).symm, ?_⟩
    have key : ∀ (V : Submodule ℝ E) (y : E),
        proj (V.map φ.toLinearEquiv.toLinearMap) y = φ (proj V (φ.symm y)) := fun V y =>
      Submodule.starProjection_map_apply φ V y
    rw [← LinearEquiv.charpoly_conj φ.toLinearEquiv (proj U ∘ₗ proj W ∘ₗ proj U)]
    congr 1
    ext y
    simp only [LinearMap.comp_apply, key, LinearIsometryEquiv.symm_apply_apply, LinearEquiv.conj_apply]
    rfl
  · rintro ⟨hU, hW, hc⟩
    have hT := pqp_symmetric U W
    have hT' := pqp_symmetric U' W'
    have hx : ∀ i, proj U (proj W (proj U (hT.eigenvectorBasis rfl i))) =
        hT.eigenvalues rfl i • hT.eigenvectorBasis rfl i := hT.apply_eigenvectorBasis rfl
    have hx' : ∀ i, proj U' (proj W' (proj U' (hT'.eigenvectorBasis rfl i))) =
        hT.eigenvalues rfl i • hT'.eigenvectorBasis rfl i := fun i => by
      rw [(hT.eigenvalues_eq_eigenvalues_iff rfl hT' rfl).2 hc]
      exact hT'.apply_eigenvectorBasis rfl i
    generalize hT.eigenvectorBasis rfl = x at hx
    generalize hT'.eigenvectorBasis rfl = x' at hx'
    generalize hT.eigenvalues rfl = c at hx hx'
    have a := pieces U W x hx
    have b := pieces U' W' x' hx'
    obtain ⟨-, -, -, -, a3, a4, a5, a6⟩ := a
    obtain ⟨-, -, -, -, b3, b4, b5, b6⟩ := b
    let y := stdOrthonormalBasis ℝ (Wᗮ ⊓ U : Submodule ℝ E)
    let z := stdOrthonormalBasis ℝ (Uᗮ ⊓ W : Submodule ℝ E)
    let y' := (stdOrthonormalBasis ℝ (W'ᗮ ⊓ U' : Submodule ℝ E)).reindex
      (finCongr (show _ = finrank ℝ (Wᗮ ⊓ U : Submodule ℝ E) by omega))
    let z' := (stdOrthonormalBasis ℝ (U'ᗮ ⊓ W' : Submodule ℝ E)).reindex
      (finCongr (show _ = finrank ℝ (Uᗮ ⊓ W : Submodule ℝ E) by omega))
    obtain ⟨φ, h1, h2, h3, h4⟩ := (frame_of_pieces U W x hx y z).exists_isometry (frame_of_pieces U' W' x' hx' y' z')
    have hs : ∀ {A : Submodule ℝ E} {p : ℕ} (t : OrthonormalBasis (Fin p) ℝ A),
        A = Submodule.span ℝ (Set.range fun i => (t i : E)) := by
      intro A p t
      have h := congrArg (Submodule.map A.subtype) t.toBasis.span_eq
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
      refine h.symm.trans (congrArg _ (congrArg _ ?_))
      ext i
      simp
    have hm : ∀ {ι : Type} (f : ι → E), (Submodule.span ℝ (Set.range f)).map φ.toLinearEquiv.toLinearMap =
        Submodule.span ℝ (Set.range fun i => φ (f i)) := by
      intro ι f
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    refine ⟨φ, ?_, ?_⟩
    · rw [← a5, ← b5, Submodule.map_sup, hs y, hs y', hm, hm]
      simp only [h1, h3]
    · rw [← a6, ← b6, Submodule.map_sup, hs z, hs z', hm, hm]
      simp only [h2, h4]

end TwoSubspaces

end Arche.Drills.Claims.PerpendicularAxes
