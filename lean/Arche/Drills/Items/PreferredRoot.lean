import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.PreferredRoot

open Matrix Polynomial

/-!
Certificates for the drills of
`library/drills/dev.lin.spectral.root.the-preferred-root.yaml`.

A vector of `ℝⁿ` is a function `Fin n → ℝ`, `A *ᵥ v` is the product of the matrix `A` with the column
`v`, and `v ⬝ᵥ w` is the sum of the products `vᵢ wᵢ`. So `⟨Av, v⟩` is `form A v = (A *ᵥ v) ⬝ᵥ v`.
Where a drill says `n ≥ 2`, a wrong option is refuted for every such `n`, and not only for size two.
-/

/-! ### Words of the drills -/

/-- The number `⟨Av, v⟩`. -/
def form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := (A *ᵥ v) ⬝ᵥ v

/-- The real number `μ` is an eigenvalue of `A`: there is a real vector `v ≠ 0` with `Av = μv`. -/
def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v

/-- No eigenvalue of `A` is negative. -/
def NoNegative {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ μ, IsEigenvalue A μ → 0 ≤ μ

/-- `A` is positive: symmetric, and `⟨Av, v⟩ ≥ 0` for all `v`. -/
def Positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := A.IsSymm ∧ ∀ v, 0 ≤ form A v

/-- `A ≤ B`: `⟨Av, v⟩ ≤ ⟨Bv, v⟩` for all `v`. -/
def Below {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ v, form A v ≤ form B v

/-- The reflection that sends `w` to `-w` and keeps every vector perpendicular to `w`. -/
noncomputable def reflect {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

/-! ### Tools -/

section Tools

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

theorem self_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    fun h => hv (dotProduct_self_eq_zero.1 h.symm)

theorem form_eigen {v : Fin n → ℝ} {μ : ℝ} (h : A *ᵥ v = μ • v) : form A v = μ * (v ⬝ᵥ v) := by
  rw [form, h, smul_dotProduct, smul_eq_mul]

theorem isHermitian_iff : A.IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm]

/-- The positive matrices of the drills are the positive semidefinite matrices of Mathlib. -/
theorem positive_iff : Positive A ↔ A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff, Positive]
  simp only [form, star_trivial, dotProduct_comm]

/-- A symmetric matrix is positive exactly if no eigenvalue is negative. -/
theorem positive_iff_noNegative (hA : A.IsSymm) : Positive A ↔ NoNegative A := by
  constructor
  · rintro h μ ⟨v, hv, e⟩
    have := h.2 v
    rw [form_eigen e] at this
    exact nonneg_of_mul_nonneg_left this (self_pos hv)
  · intro h
    have hH := isHermitian_iff.2 hA
    rw [positive_iff, hH.posSemidef_iff_eigenvalues_nonneg]
    intro i
    refine h _ ⟨⇑(hH.eigenvectorBasis i), fun h0 => ?_, hH.mulVec_eigenvectorBasis i⟩
    exact hH.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)

theorem form_sub (v : Fin n → ℝ) : form (A - B) v = form A v - form B v := by
  simp only [form, sub_mulVec, sub_dotProduct]

theorem form_single (i : Fin n) : form A (Pi.single i 1) = A i i := by
  simp [form]

/-- `⟨CᵀACv, v⟩ = ⟨A(Cv), Cv⟩`. -/
theorem form_conj (C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    form (Cᵀ * A * C) v = form A (C *ᵥ v) := by
  rw [form, form, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]

/-- For a symmetric matrix the largest value of `⟨Av, v⟩` on unit vectors is attained at an
eigenvector, and is the largest eigenvalue. -/
theorem largest_exists (hn : 1 ≤ n) (hA : A.IsSymm) :
    ∃ L, IsGreatest {μ | IsEigenvalue A μ} L ∧
      IsGreatest {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ form A v = x} L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH := isHermitian_iff.2 hA
  obtain ⟨i, hi⟩ := Finite.exists_max hH.eigenvalues
  set L := hH.eigenvalues i with hL
  have hne : (⇑(hH.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := fun h0 =>
    hH.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
  have he : IsEigenvalue A L := ⟨_, hne, hH.mulVec_eigenvectorBasis i⟩
  have hS : (L • (1 : Matrix (Fin n) (Fin n) ℝ) - A).IsSymm := by simp [Matrix.IsSymm, hA.eq]
  have key : ∀ v, form A v ≤ L * (v ⬝ᵥ v) := by
    have hp : Positive (L • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
      have hH' := isHermitian_iff.2 hS
      rw [positive_iff, hH'.posSemidef_iff_eigenvalues_nonneg]
      intro j
      have hs : L - hH'.eigenvalues j ∈ spectrum ℝ A := by
        have h1 := hH'.eigenvalues_mem_spectrum_real j
        rw [spectrum.mem_iff] at h1 ⊢
        intro h2
        apply h1
        rw [← IsUnit.neg_iff]
        convert h2 using 1
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      rw [hH.spectrum_real_eq_range_eigenvalues] at hs
      obtain ⟨k, hk⟩ := hs
      have := hi k
      change 0 ≤ hH'.eigenvalues j
      linarith
    intro v
    have := hp.2 v
    rw [form_sub] at this
    have e : form (L • (1 : Matrix (Fin n) (Fin n) ℝ)) v = L * (v ⬝ᵥ v) := by
      simp [form, smul_mulVec]
    linarith
  have hup : ∀ μ, IsEigenvalue A μ → μ ≤ L := by
    rintro μ ⟨v, hv, e⟩
    have := key v
    rw [form_eigen e] at this
    exact le_of_mul_le_mul_right this (self_pos hv)
  refine ⟨L, ⟨he, fun μ h => hup μ h⟩, ?_, ?_⟩
  · obtain ⟨v, hv, e⟩ := he
    have hp := self_pos hv
    have hq : √(v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hu : ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      exact (Real.sq_sqrt hp.le).symm
    refine ⟨_, hu, ?_⟩
    rw [form_eigen (μ := L) (by rw [mulVec_smul, e, smul_comm]), hu, mul_one]
  · rintro x ⟨v, hv, rfl⟩
    simpa [hv] using key v

/-- A symmetric root without negative eigenvalues is a polynomial in the matrix. -/
theorem root_polynomial {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm) (hR0 : NoNegative R)
    (h : R ^ 2 = A) : ∃ p : ℝ[X], aeval A p = R := by
  classical
  have hH := isHermitian_iff.2 hR
  have hp := positive_iff.1 ((positive_iff_noNegative hR).2 hR0)
  let s := Finset.univ.image fun i => hH.eigenvalues i ^ 2
  let p := Lagrange.interpolate s id Real.sqrt
  refine ⟨p, ?_⟩
  have h1 : aeval A p = aeval R (p.comp (X ^ 2)) := by
    rw [aeval_comp, map_pow, aeval_X, h]
  have hsa : IsSelfAdjoint R := hH
  rw [h1, ← cfc_polynomial (p.comp (X ^ 2)) R hsa]
  conv_rhs => rw [← cfc_id ℝ R hsa]
  refine cfc_congr fun x hx => ?_
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hm : hH.eigenvalues i ^ 2 ∈ s := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have := Lagrange.eval_interpolate_at_node Real.sqrt (Set.injOn_id (s : Set ℝ)) hm
  simp only [eval_comp, eval_pow, eval_X, id]
  rw [show p.eval (hH.eigenvalues i ^ 2) = _ from this, Real.sqrt_sq (hp.eigenvalues_nonneg i)]

/-- What commutes with `A` commutes with every polynomial in `A`. -/
theorem commute_aeval {S : Type*} [Ring S] [Algebra ℝ S] {M a : S} (h : M * a = a * M) (p : ℝ[X]) :
    M * aeval a p = aeval a p * M := by
  change Commute M a at h
  change Commute M (aeval a p)
  rw [aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

open scoped MatrixOrder in
/-- There is exactly one positive root. -/
theorem root_unique (hA : A.IsSymm) (hA0 : NoNegative A) :
    ∃! R : Matrix (Fin n) (Fin n) ℝ, R.IsSymm ∧ NoNegative R ∧ R ^ 2 = A := by
  have key : ∀ R : Matrix (Fin n) (Fin n) ℝ, (R.IsSymm ∧ NoNegative R) ↔ 0 ≤ R := by
    intro R
    rw [nonneg_iff_posSemidef, ← positive_iff]
    exact ⟨fun h => (positive_iff_noNegative h.1).2 h.2,
      fun h => ⟨h.1, (positive_iff_noNegative h.1).1 h⟩⟩
  have h0 := (key A).1 ⟨hA, hA0⟩
  have hs := (key _).2 (CFC.sqrt_nonneg A)
  refine ⟨CFC.sqrt A, ⟨hs.1, hs.2, CFC.sq_sqrt A h0⟩, ?_⟩
  rintro R ⟨h1, h2, h3⟩
  exact (CFC.sqrt_unique (by rw [← sq, h3]) ((key R).1 ⟨h1, h2⟩)).symm

/-! Matrices of size two inside larger ones -/

/-- The matrix with the block `M` of size two in the upper left corner, the block `D` in the lower
right one, and `0` elsewhere. -/
def pad {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (2 + m)) (Fin (2 + m)) ℝ :=
  (fromBlocks M 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℝ) (D E : Matrix (Fin m) (Fin m) ℝ)

theorem pad_mul : pad M D * pad N E = pad (M * N) (D * E) := by
  simp [pad, submatrix_mul_equiv, fromBlocks_multiply]

theorem pad_one : pad (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [pad, fromBlocks_one]

theorem pad_apply (i j : Fin 2) : pad M D (Fin.castAdd m i) (Fin.castAdd m j) = M i j := by
  simp [pad]

theorem pad_symm_iff : (pad M D).IsSymm ↔ M.IsSymm ∧ D.IsSymm := by
  constructor
  · intro h
    refine ⟨IsSymm.ext fun i j => ?_, IsSymm.ext fun i j => ?_⟩
    · simpa [pad] using h.apply (Fin.castAdd m i) (Fin.castAdd m j)
    · simpa [pad] using h.apply (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  · rintro ⟨h1, h2⟩
    exact (IsSymm.fromBlocks h1 (by simp) h2).submatrix _

theorem form_pad (x : Fin 2 → ℝ) (y : Fin m → ℝ) :
    form (pad M D) (Fin.append x y) = form M x + form D y := by
  simp [form, dotProduct, mulVec, Fin.sum_univ_add, pad]

theorem form_pad' (v : Fin (2 + m) → ℝ) : form (pad M D) v =
    form M (fun i => v (Fin.castAdd m i)) + form D (fun i => v (Fin.natAdd 2 i)) := by
  rw [← form_pad, Fin.append_castAdd_natAdd]

theorem form_zero (v : Fin n → ℝ) : form 0 v = 0 := by simp [form]

theorem form_two (a b c d : ℝ) (v : Fin 2 → ℝ) :
    form !![a, b; c, d] v = a * v 0 ^ 2 + (b + c) * v 0 * v 1 + d * v 1 ^ 2 := by
  simp [form, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem symm_two (a b d : ℝ) : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- A positive matrix of size two stays positive when it is filled up with zeros. -/
theorem positive_pad (h : Positive M) : Positive (pad M (0 : Matrix (Fin m) (Fin m) ℝ)) := by
  refine ⟨(pad_symm_iff _ _).2 ⟨h.1, by simp [Matrix.IsSymm]⟩, fun v => ?_⟩
  rw [form_pad', form_zero, add_zero]
  exact h.2 _

end Tools

/-- A symmetric matrix of size two is positive exactly if its determinant and the sum of its diagonal
are at least `0`. This is the test in the note of the first pile. -/
theorem positive_two_iff (a b d : ℝ) :
    Positive !![a, b; b, d] ↔ 0 ≤ a * d - b * b ∧ 0 ≤ a + d := by
  constructor
  · rintro ⟨-, h⟩
    have h1 := h ![1, 0]
    have h2 := h ![0, 1]
    have h3 := h ![b, -a]
    have h4 := h ![d, -b]
    simp only [form_two, cons_val_zero, cons_val_one] at h1 h2 h3 h4
    refine ⟨?_, by nlinarith⟩
    by_contra hc
    push Not at hc
    have ha : a = 0 := by
      by_contra h0
      have : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      nlinarith
    have hd : d = 0 := by
      by_contra h0
      have : 0 < d := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      nlinarith
    subst ha hd
    have h5 := h ![1, -b]
    simp only [form_two, cons_val_zero, cons_val_one] at h5
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨symm_two a b d, fun v => ?_⟩
    rw [form_two]
    have ha : 0 ≤ a := by nlinarith [mul_self_nonneg b, mul_self_nonneg a]
    have hd : 0 ≤ d := by nlinarith [mul_self_nonneg b, mul_self_nonneg d]
    rcases ha.eq_or_lt with rfl | ha
    · have hb : b = 0 := by nlinarith
      subst hb
      nlinarith [mul_nonneg hd (sq_nonneg (v 1))]
    · have : 0 ≤ a * (a * v 0 ^ 2 + (b + b) * v 0 * v 1 + d * v 1 ^ 2) := by
        nlinarith [sq_nonneg (a * v 0 + b * v 1), mul_nonneg h1 (sq_nonneg (v 1))]
      exact nonneg_of_mul_nonneg_right this ha

/-! ### Positive or not? -/

/-- Drill `dev.lin.spectral.root.the-preferred-root/which-are-positive`. `⟨Av, v⟩ ≥ 0` holds for all
real vectors `v` for the first, the third and the fourth matrix. For the second the vector `(1, -1)`
gives `-2`, and for the last `(1, 0)` gives `-1`. The first four determinants (the products of the
eigenvalues) are `2`, `-3`, `0`, `5`, the sums of the diagonals of the first, third and fourth are
`5`, `5`, `5`, the second matrix has the eigenvalue `-1`, and the last has exactly the eigenvalues `-1`
and `-2`. -/
theorem which_are_positive :
    ((∀ v, 0 ≤ form !![2, 2; 2, 3] v) ∧ (¬ ∀ v, 0 ≤ form !![1, 2; 2, 1] v) ∧
      (∀ v, 0 ≤ form !![1, -2; -2, 4] v) ∧ (∀ v, 0 ≤ form !![3, -1; -1, 2] v) ∧
      (¬ ∀ v, 0 ≤ form !![-1, 0; 0, -2] v)) ∧
    (det !![(2 : ℝ), 2; 2, 3] = 2 ∧ det !![(1 : ℝ), 2; 2, 1] = -3 ∧
      det !![(1 : ℝ), -2; -2, 4] = 0 ∧ det !![(3 : ℝ), -1; -1, 2] = 5) ∧
    (trace !![(2 : ℝ), 2; 2, 3] = 5 ∧ trace !![(1 : ℝ), -2; -2, 4] = 5 ∧
      trace !![(3 : ℝ), -1; -1, 2] = 5) ∧
    IsEigenvalue !![1, 2; 2, 1] (-1) ∧ form !![1, 2; 2, 1] ![1, -1] = -2 ∧
    (∀ μ, IsEigenvalue !![-1, 0; 0, -2] μ ↔ μ = -1 ∨ μ = -2) ∧
    form !![-1, 0; 0, -2] ![1, 0] = -1 := by
  have e1 : form !![1, 2; 2, 1] ![1, -1] = -2 := by rw [form_two]; norm_num
  have e2 : form !![-1, 0; 0, -2] ![1, 0] = -1 := by rw [form_two]; norm_num
  refine ⟨⟨((positive_two_iff _ _ _).2 (by norm_num)).2, fun h => ?_,
    ((positive_two_iff _ _ _).2 (by norm_num)).2, ((positive_two_iff _ _ _).2 (by norm_num)).2,
    fun h => ?_⟩, ?_, ?_, ⟨![1, -1], ?_, ?_⟩, e1, fun μ => ⟨?_, ?_⟩, e2⟩
  · have := h ![1, -1]; rw [e1] at this; norm_num at this
  · have := h ![1, 0]; rw [e2] at this; norm_num at this
  · simp only [det_fin_two_of]; norm_num
  · simp only [trace_fin_two_of]; norm_num
  · intro h; simpa using congrFun h 0
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val', cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    by_contra hc
    push Not at hc
    apply hv
    have k0 : (μ + 1) * v 0 = 0 := by linarith
    have k1 : (μ + 2) * v 1 = 0 := by linarith
    have a0 := (mul_eq_zero.1 k0).resolve_left fun h => hc.1 (by linarith)
    have a1 := (mul_eq_zero.1 k1).resolve_left fun h => hc.2 (by linarith)
    ext i; fin_cases i <;> assumption
  · rintro (rfl | rfl)
    · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ?_⟩
      ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- Drill `dev.lin.spectral.root.the-preferred-root/the-smallest-entry`. `9` is the smallest real
number `c` with `4x² + 12xy + cy² ≥ 0` for all real `x` and `y`. The form belongs to the matrix with
the rows `(4, 6)` and `(6, c)`, of determinant `4c - 36`. For `c < 9` this is negative, and one
eigenvalue is negative. For `c = 9` the form is `(2x + 3y)²`. -/
theorem the_smallest_entry :
    IsLeast {c : ℝ | ∀ x y : ℝ, 0 ≤ 4 * x ^ 2 + 12 * x * y + c * y ^ 2} 9 ∧
    (∀ c x y : ℝ, form !![4, 6; 6, c] ![x, y] = 4 * x ^ 2 + 12 * x * y + c * y ^ 2) ∧
    (∀ c : ℝ, det !![4, 6; 6, c] = 4 * c - 36) ∧
    (∀ c : ℝ, c < 9 → det !![4, 6; 6, c] < 0 ∧ ∃ μ < 0, IsEigenvalue !![4, 6; 6, c] μ) ∧
    (∀ x y : ℝ, 4 * x ^ 2 + 12 * x * y + 9 * y ^ 2 = (2 * x + 3 * y) ^ 2) := by
  have hd : ∀ c : ℝ, det !![4, 6; 6, c] = 4 * c - 36 := fun c => by
    rw [det_fin_two_of]; ring
  refine ⟨⟨fun x y => by nlinarith [sq_nonneg (2 * x + 3 * y)], fun c h => ?_⟩, fun c x y => ?_, hd,
    fun c hc => ⟨by rw [hd]; linarith, ?_⟩, fun x y => by ring⟩
  · have := h 3 (-2); linarith
  · rw [form_two]; simp only [cons_val_zero, cons_val_one]; ring
  · by_contra hn
    push Not at hn
    have : NoNegative !![4, 6; 6, c] := fun μ h => by
      by_contra h0
      exact hn μ (not_le.1 h0) h
    have := (positive_two_iff _ _ _).1 ((positive_iff_noNegative (symm_two _ _ _)).2 this)
    linarith [this.1]

/-! ### Take the root -/

/-- Drill `dev.lin.spectral.root.the-preferred-root/find-the-root`. The real matrix with the rows
`(a, b)` and `(b, c)` has no negative eigenvalue and the given square exactly if `a = 2`, `b = 1`,
`c = 3`. For such a matrix the determinant is `5` and the sum of the diagonal is `5`. Every real matrix
of size two satisfies `R² = sR - dI`, with the sum `s` of the diagonal and the determinant `d`, and the
sum of the diagonal of `R²` is `s² - 2d`. The condition on the eigenvalues is needed: there is another
symmetric root, of determinant `-5`, that is not the negative of the first. -/
theorem find_the_root :
    (∀ a b c : ℝ, (NoNegative !![a, b; b, c] ∧ !![a, b; b, c] ^ 2 = !![5, 5; 5, 10]) ↔
      a = 2 ∧ b = 1 ∧ c = 3) ∧
    det !![(5 : ℝ), 5; 5, 10] = 25 ∧ trace !![(5 : ℝ), 5; 5, 10] = 15 ∧
    det !![(2 : ℝ), 1; 1, 3] = 5 ∧ trace !![(2 : ℝ), 1; 1, 3] = 5 ∧
    (!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ)
      = (1 / 5 : ℝ) • (!![5, 5; 5, 10] + (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R ^ 2 = R.trace • R - R.det • (1 : Matrix _ _ ℝ) ∧
      (R ^ 2).trace = R.trace ^ 2 - 2 * R.det) ∧
    (!![0, √5; √5, √5] ^ 2 = !![(5 : ℝ), 5; 5, 10] ∧ det !![0, √5; √5, √5] = -5) := by
  have h5 : √(5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsq : ∀ a b c d : ℝ, !![a, b; c, d] ^ 2
      = !![a * a + b * c, a * b + b * d; c * a + d * c, c * b + d * d] := fun a b c d => by
    rw [sq, mul_fin_two]
  refine ⟨fun a b c => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun R => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨h, e⟩
    have hp := (positive_two_iff _ _ _).1 ((positive_iff_noNegative (symm_two _ _ _)).2 h)
    rw [hsq] at e
    have e1 := congrFun (congrFun e 0) 0
    have e2 := congrFun (congrFun e 0) 1
    have e3 := congrFun (congrFun e 1) 1
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one] at e1 e2 e3
    have hd : a * c - b * b = 5 := by
      have : (a * c - b * b) ^ 2 = 5 ^ 2 := by
        linear_combination (b * b + c * c) * e1 + 5 * e3 - (a * b + b * c + 5) * e2
      exact (sq_eq_sq₀ hp.1 (by norm_num)).1 this
    have hs : a + c = 5 := by
      have : (a + c) ^ 2 = 5 ^ 2 := by linear_combination e1 + e3 + 2 * hd
      exact (sq_eq_sq₀ hp.2 (by norm_num)).1 this
    have hb : b = 1 := by linear_combination (1 / 5) * e2 - (b / 5) * hs
    subst hb
    have hc : c = 5 - a := by linarith
    subst hc
    refine ⟨?_, rfl, ?_⟩ <;> nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨(positive_iff_noNegative (symm_two _ _ _)).1 ((positive_two_iff _ _ _).2 (by norm_num)),
      ?_⟩
    rw [hsq]; norm_num
  · rw [det_fin_two_of]; norm_num
  · rw [trace_fin_two_of]; norm_num
  · rw [det_fin_two_of]; norm_num
  · rw [trace_fin_two_of]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two]; ring
  · rw [hsq]; norm_num [h5]
  · rw [det_fin_two_of, h5]; norm_num

/-- Drill `dev.lin.spectral.root.the-preferred-root/how-many-roots`, for every `n ≥ 2`. Options 0, 2
and 3 hold for every real symmetric `A` without negative eigenvalues; options 1 and 4 fail for `A = I`.

The matrices `R` and `A` of option 0 are real. In options 2 and 3 the other matrix may have its entries
in any commutative algebra `K` over the real numbers, for example in `ℝ` or in `ℂ`.
The root is a polynomial in `A`. Every reflection is a symmetric root of `I`, and there are infinitely
many. -/
theorem how_many_roots (n : ℕ) (hn : 2 ≤ n) :
    -- 0: exactly one symmetric root without negative eigenvalues
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → NoNegative A →
      ∃! R : Matrix (Fin n) (Fin n) ℝ, R.IsSymm ∧ NoNegative R ∧ R ^ 2 = A) ∧
    -- 1: not always at most two real roots
    (¬ ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → NoNegative A →
      {R : Matrix (Fin n) (Fin n) ℝ | R ^ 2 = A}.encard ≤ 2) ∧
    -- 2: that root is a polynomial in `A`, and commutes with all that commutes with `A`
    (∀ A R : Matrix (Fin n) (Fin n) ℝ, R.IsSymm → NoNegative R → R ^ 2 = A →
      (∃ p : ℝ[X], aeval A p = R) ∧
      (∀ M : Matrix (Fin n) (Fin n) ℝ, M * A = A * M → M * R = R * M) ∧
      ∀ (K : Type*) [CommRing K] [Algebra ℝ K] (M : Matrix (Fin n) (Fin n) K),
        M * A.map (algebraMap ℝ K) = A.map (algebraMap ℝ K) * M →
        M * R.map (algebraMap ℝ K) = R.map (algebraMap ℝ K) * M) ∧
    -- 3: every root of an invertible matrix is invertible
    ((∀ A R : Matrix (Fin n) (Fin n) ℝ, IsUnit A → R ^ 2 = A →
        R.det ^ 2 = A.det ∧ A.det ≠ 0 ∧ IsUnit R) ∧
      ∀ (K : Type*) [CommRing K] [Algebra ℝ K] (A : Matrix (Fin n) (Fin n) ℝ)
        (R : Matrix (Fin n) (Fin n) K), IsUnit A → R ^ 2 = A.map (algebraMap ℝ K) → IsUnit R) ∧
    -- 4: not every real root is symmetric
    (¬ ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → NoNegative A →
      ∀ R : Matrix (Fin n) (Fin n) ℝ, R ^ 2 = A → R.IsSymm) ∧
    -- the examples of the explanation
    ((∀ w : Fin n → ℝ, w ≠ 0 → (reflect w).IsSymm ∧ reflect w ^ 2 = 1 ∧
        reflect w *ᵥ w = -w ∧ ∀ v, v ⬝ᵥ w = 0 → reflect w *ᵥ v = v) ∧
      {R : Matrix (Fin n) (Fin n) ℝ | ∃ w, w ≠ 0 ∧ R = reflect w}.Infinite) ∧
    ((!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 ∧
      ¬ (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm) := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).IsSymm := isSymm_one
  have hone' : NoNegative (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (positive_iff_noNegative hone).1 (positive_iff.2 PosSemidef.one)
  have hneg : ∀ w : Fin n → ℝ, w ≠ 0 → reflect w *ᵥ w = -w := fun w hw => by
    have := (self_pos hw).ne'
    rw [reflect, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul, Pi.neg_apply]
    field_simp
    ring
  have hrefl : ∀ w : Fin n → ℝ, w ≠ 0 → reflect w ^ 2 = 1 := fun w hw => by
    have h0 := (self_pos hw).ne'
    have h1 : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
      rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rw [reflect, sq, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, h1,
      smul_smul, show 2 / (w ⬝ᵥ w) * (2 / (w ⬝ᵥ w)) * (w ⬝ᵥ w)
        = 2 / (w ⬝ᵥ w) + 2 / (w ⬝ᵥ w) by field_simp; ring, add_smul]
    abel
  have hinf : {R : Matrix (Fin n) (Fin n) ℝ | ∃ w, w ≠ 0 ∧ R = reflect w}.Infinite := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    let w : ℝ → Fin n → ℝ := fun t => Pi.single i0 1 + Pi.single i1 t
    have w0 : ∀ t, w t i0 = 1 := fun t => by simp [w, h01]
    have w1 : ∀ t, w t i1 = t := fun t => by simp [w, h01.symm]
    have hw : ∀ t, w t ≠ 0 := fun t h => by simpa [w0] using congrFun h i0
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => reflect (w t)) ?_
      fun t => ⟨w t, hw t, rfl⟩
    intro s t h
    have a := congrFun (congrFun h i0) i0
    have b := congrFun (congrFun h i1) i0
    simp only [reflect, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, w0, w1, smul_eq_mul,
      mul_one, one_apply_eq, one_apply_ne h01.symm] at a b
    have hs : 2 / (w s ⬝ᵥ w s) ≠ 0 := div_ne_zero two_ne_zero (self_pos (hw s)).ne'
    have e : 2 / (w s ⬝ᵥ w s) = 2 / (w t ⬝ᵥ w t) := by linarith
    rw [← e] at b
    exact mul_left_cancel₀ hs (by linarith)
  have hcomm : ∀ A R : Matrix (Fin n) (Fin n) ℝ, (∃ p : ℝ[X], aeval A p = R) →
      ∀ (K : Type _) [CommRing K] [Algebra ℝ K] (M : Matrix (Fin n) (Fin n) K),
        M * A.map (algebraMap ℝ K) = A.map (algebraMap ℝ K) * M →
        M * R.map (algebraMap ℝ K) = R.map (algebraMap ℝ K) * M := by
    rintro A R ⟨p, rfl⟩ K _ _ M h
    have e : (aeval A p).map (algebraMap ℝ K) = aeval (A.map (algebraMap ℝ K)) p :=
      (aeval_algHom_apply (Algebra.ofId ℝ K).mapMatrix A p).symm
    rw [e]
    exact commute_aeval h p
  refine ⟨fun A h1 h2 => root_unique h1 h2, fun h => ?_, fun A R h1 h2 h3 => ?_, ⟨?_, ?_⟩, fun h => ?_,
    ⟨fun w hw => ⟨?_, hrefl w hw, hneg w hw, fun v hv => ?_⟩, hinf⟩, ?_, fun h => ?_⟩
  · have h1 := h 1 hone hone'
    have h2 : {R : Matrix (Fin n) (Fin n) ℝ | R ^ 2 = 1}.Infinite :=
      hinf.mono (by rintro _ ⟨w, hw, rfl⟩; exact hrefl w hw)
    rw [h2.encard_eq] at h1
    exact absurd h1 (by decide)
  · have hp := root_polynomial h1 h2 h3
    refine ⟨hp, fun M hM => ?_, fun K _ _ M hM => hcomm A R hp K M hM⟩
    obtain ⟨p, rfl⟩ := hp
    exact commute_aeval hM p
  · intro A R hA h
    have hd : R.det ^ 2 = A.det := by rw [← h, det_pow]
    exact ⟨hd, ((isUnit_iff_isUnit_det A).1 hA).ne_zero,
      (isUnit_pow_iff two_ne_zero).1 (h ▸ hA)⟩
  · intro K _ _ A R hA h
    refine (isUnit_pow_iff two_ne_zero).1 ?_
    rw [h]
    exact hA.map (algebraMap ℝ K).mapMatrix
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 := h 1 hone hone' (pad !![1, 1; 0, -1] 1) (by
      rw [sq, pad_mul, mul_fin_two, mul_one, ← pad_one, one_fin_two]; norm_num)
    have := ((pad_symm_iff _ _).1 h2).1.apply 0 1
    norm_num at this
  · simp [Matrix.IsSymm, reflect, transpose_vecMulVec]
  · rw [reflect, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm w v, hv]
    simp
  · rw [sq, mul_fin_two, one_fin_two]; norm_num
  · have := h.apply 0 1
    norm_num at this

/-! ### Products and order -/

/-- Drill `dev.lin.spectral.root.the-preferred-root/which-stay-positive`, for every `n ≥ 2`. `S + T`,
`STS` and `S²` are positive for all positive `S` and `T`. `ST` is not always positive: there are
positive `S` and `T` for which `ST` is not symmetric and `⟨STv, v⟩ < 0` for some `v`. `S - T` is not
always positive: `S = 0` and `T = I` give `-I`. The calculations of the explanation are included. -/
theorem which_stay_positive (n : ℕ) (hn : 2 ≤ n) :
    (∀ S T : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive T → Positive (S + T)) ∧
    (∀ S T : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive T → Positive (S * T * S)) ∧
    (¬ ∀ S T : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive T → Positive (S * T)) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive (S ^ 2)) ∧
    (¬ ∀ S T : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive T → Positive (S - T)) ∧
    -- the reasons
    (∀ (S T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), form (S + T) v = form S v + form T v) ∧
    (∀ (S T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), S.IsSymm →
      form (S * T * S) v = form T (S *ᵥ v)) ∧
    (∃ S T : Matrix (Fin n) (Fin n) ℝ, Positive S ∧ Positive T ∧ ¬ (S * T).IsSymm ∧
      ∃ v, form (S * T) v < 0) ∧
    (Positive (0 : Matrix (Fin n) (Fin n) ℝ) ∧ Positive (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (0 : Matrix (Fin n) (Fin n) ℝ) - 1 = -1 ∧ ¬ Positive (-1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hadd : ∀ (S T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      form (S + T) v = form S v + form T v := fun S T v => by
    simp only [form, add_mulVec, add_dotProduct]
  have hconj : ∀ (S T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), S.IsSymm →
      form (S * T * S) v = form T (S *ᵥ v) := fun S T v hS => by
    rw [← form_conj, hS.eq]
  have hsts : ∀ S T : Matrix (Fin n) (Fin n) ℝ, Positive S → Positive T → Positive (S * T * S) :=
    fun S T hS hT => ⟨by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, hS.1.eq, hT.1.eq, mul_assoc],
      fun v => by rw [hconj S T v hS.1]; exact hT.2 _⟩
  have h0 : Positive (0 : Matrix (Fin n) (Fin n) ℝ) := positive_iff.2 PosSemidef.zero
  have h1 : Positive (1 : Matrix (Fin n) (Fin n) ℝ) := positive_iff.2 PosSemidef.one
  have hm : ¬ Positive (-1 : Matrix (Fin n) (Fin n) ℝ) := fun h => by
    have := h.2 (Pi.single ⟨0, by omega⟩ 1)
    rw [form_single] at this
    norm_num at this
  have hex : ∃ S T : Matrix (Fin n) (Fin n) ℝ, Positive S ∧ Positive T ∧ ¬ (S * T).IsSymm ∧
      ∃ v, form (S * T) v < 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨pad !![2, 1; 1, 1] 0, pad !![1, 0; 0, 0] 0,
      positive_pad _ ((positive_two_iff _ _ _).2 (by norm_num)),
      positive_pad _ ((positive_two_iff _ _ _).2 (by norm_num)), fun h => ?_,
      Fin.append ![1, -3] 0, ?_⟩
    · rw [pad_mul, mul_fin_two] at h
      have := ((pad_symm_iff _ _).1 h).1.apply 0 1
      norm_num at this
    · rw [pad_mul, mul_fin_two, form_pad, form_two]
      norm_num [form_zero]
  refine ⟨fun S T hS hT => ⟨hS.1.add hT.1, fun v => ?_⟩, hsts, fun h => ?_, fun S hS => ?_,
    fun h => hm (by simpa using h 0 1 h0 h1), hadd, hconj, hex, h0, h1, zero_sub _, hm⟩
  · rw [hadd]; exact add_nonneg (hS.2 v) (hT.2 v)
  · obtain ⟨S, T, hS, hT, hST, -⟩ := hex
    exact hST (h S T hS hT).1
  · have := hsts S 1 hS h1
    rwa [mul_one, ← sq] at this

/-- Drill `dev.lin.spectral.root.the-preferred-root/what-follows-from-smaller`, for every `n ≥ 2` and
real symmetric `A` and `B` with `0 ≤ A ≤ B`. The sums of the diagonals, the largest eigenvalues, and
`CᵀAC` and `CᵀBC` are in the same order. The single entries need not be, and neither need the squares.
Every real symmetric matrix has a largest eigenvalue, and it is the largest value of `⟨Av, v⟩` on unit
vectors. The two examples of the explanation, of size two, are filled up with zeros for larger `n`. -/
theorem what_follows_from_smaller (n : ℕ) (hn : 2 ≤ n) :
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → B.IsSymm → Below 0 A → Below A B →
      -- 0
      ((∀ i, A i i ≤ B i i) ∧ A.trace ≤ B.trace) ∧
      -- 1
      (∀ a b, IsGreatest {μ | IsEigenvalue A μ} a → IsGreatest {μ | IsEigenvalue B μ} b → a ≤ b) ∧
      -- 3
      (∀ C : Matrix (Fin n) (Fin n) ℝ, Below (Cᵀ * A * C) (Cᵀ * B * C))) ∧
    -- 2
    (¬ ∀ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → B.IsSymm → Below 0 A → Below A B →
      ∀ i j, A i j ≤ B i j) ∧
    -- 4
    (¬ ∀ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → B.IsSymm → Below 0 A → Below A B →
      Below (A ^ 2) (B ^ 2)) ∧
    -- the reasons
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → ∃ L, IsGreatest {μ | IsEigenvalue A μ} L ∧
      IsGreatest {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ form A v = x} L) ∧
    (∀ (A C : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      form (Cᵀ * A * C) v = form A (C *ᵥ v)) ∧
    (Below 0 !![1, -1; -1, 1] ∧ Below 0 !![1, 0; 0, 0] ∧ Below !![1, 0; 0, 0] !![2, 1; 1, 1] ∧
      det (!![(2 : ℝ), 1; 1, 1] ^ 2 - !![1, 0; 0, 0] ^ 2) = -1) := by
  have b1 : Below 0 !![1, -1; -1, 1] := fun v => by
    rw [form_zero, form_two]; nlinarith [sq_nonneg (v 0 - v 1)]
  have b2 : Below 0 !![1, 0; 0, 0] := fun v => by
    rw [form_zero, form_two]; nlinarith [sq_nonneg (v 0)]
  have b3 : Below !![1, 0; 0, 0] !![2, 1; 1, 1] := fun v => by
    rw [form_two, form_two]; nlinarith [sq_nonneg (v 0 + v 1)]
  refine ⟨fun A B hA hB h0 h => ⟨?_, fun a b ha hb => ?_, fun C v => ?_⟩, fun h => ?_, fun h => ?_,
    fun A hA => largest_exists (by omega) hA, fun A C v => form_conj C v, b1, b2, b3, ?_⟩
  · have hd : ∀ i, A i i ≤ B i i := fun i => by simpa only [form_single] using h (Pi.single i 1)
    exact ⟨hd, Finset.sum_le_sum fun i _ => hd i⟩
  · obtain ⟨L, hL, hL'⟩ := largest_exists (by omega) hA
    obtain ⟨M, hM, hM'⟩ := largest_exists (by omega) hB
    rw [ha.unique hL, hb.unique hM]
    obtain ⟨v, hv, e⟩ := hL'.1
    exact e ▸ (h v).trans (hM'.2 ⟨v, hv, rfl⟩)
  · rw [form_conj, form_conj]; exact h _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := h 0 (pad !![1, -1; -1, 1] 0) (by simp [Matrix.IsSymm])
      ((pad_symm_iff _ _).2 ⟨symm_two _ _ _, by simp [Matrix.IsSymm]⟩) (fun v => le_rfl)
      (fun v => by
        rw [form_pad', form_zero, form_zero, add_zero]
        simpa only [form_zero] using b1 fun i => v (Fin.castAdd m i))
      (Fin.castAdd m 0) (Fin.castAdd m 1)
    rw [pad_apply] at this
    norm_num at this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := h (pad !![1, 0; 0, 0] 0) (pad !![2, 1; 1, 1] 0)
      ((pad_symm_iff _ _).2 ⟨symm_two _ _ _, by simp [Matrix.IsSymm]⟩)
      ((pad_symm_iff _ _).2 ⟨symm_two _ _ _, by simp [Matrix.IsSymm]⟩)
      (fun v => by
        rw [form_pad', form_zero, form_zero, add_zero]
        simpa only [form_zero] using b2 fun i => v (Fin.castAdd m i))
      (fun v => by
        rw [form_pad', form_pad', form_zero, add_zero, add_zero]
        exact b3 _)
      (Fin.append ![2, -3] 0)
    rw [sq, sq, pad_mul, pad_mul, mul_fin_two, mul_fin_two, form_pad, form_pad, form_two,
      form_two] at this
    norm_num [form_zero] at this
  · rw [sq, sq, mul_fin_two, mul_fin_two, det_fin_two]
    norm_num

end Arche.Drills.Items.PreferredRoot
