import Mathlib

/-!
Certificates for claims of the inquiry on singular values (batch P3082B12).

"`A` has the singular values `s`" is read as: there are orthonormal bases `v`, `u` and numbers
`s j ≥ 0` with `A (v j) = s j • u j`. `exists_svd` shows that every real square matrix has such
data, with `s` in falling order, so the hypotheses below can be met.
-/

namespace Arche.Lessons.Claims.P3082B12

open Matrix Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- A singular value decomposition of the square matrix `M`. -/
structure SVD (M : Matrix (Fin n) (Fin n) ℝ) (v u : OrthonormalBasis (Fin n) ℝ (E n))
    (s : Fin n → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ s j
  map : ∀ j, toEuclideanLin M (v j) = s j • u j

theorem exists_svd (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (v u : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ), SVD M v u s ∧ Antitone s := by
  set T := toEuclideanLin M with hT
  have hS : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hfr : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  set v := hS.eigenvectorBasis hfr with hv
  set μ := hS.eigenvalues hfr with hμ
  have hin : ∀ i j, ⟪T (v i), T (v j)⟫ = μ j * ⟪v i, v j⟫ := by
    intro i j
    rw [← LinearMap.adjoint_inner_right T, ← LinearMap.comp_apply, hv, hS.apply_eigenvectorBasis,
      inner_smul_right]
    rfl
  have hμ0 : ∀ j, 0 ≤ μ j := by
    intro j
    have h := hin j j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, v.orthonormal.1 j] at h
    nlinarith [sq_nonneg ‖T (v j)‖]
  set s : Fin n → ℝ := fun j => Real.sqrt (μ j) with hs
  have hss : ∀ j, s j * s j = μ j := fun j => Real.mul_self_sqrt (hμ0 j)
  set w : Fin n → E n := fun j => (s j)⁻¹ • T (v j) with hw
  have hon : Orthonormal ℝ (Set.restrict {j | s j ≠ 0} w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change ⟪(s i)⁻¹ • T (v i), (s j)⁻¹ • T (v j)⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, hin, orthonormal_iff_ite.mp v.orthonormal]
    simp only [Subtype.mk.injEq]
    split
    · next h =>
      subst h
      have : s i ≠ 0 := hi
      rw [← hss i]
      field_simp
    · simp
  obtain ⟨u, hu⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [hfr])
  refine ⟨v, u, s, ⟨fun j => Real.sqrt_nonneg _, fun j => ?_⟩, fun i j h =>
    Real.sqrt_le_sqrt (hS.eigenvalues_antitone hfr h)⟩
  rw [← hT]
  by_cases h : s j = 0
  · have h0 : ⟪T (v j), T (v j)⟫ = 0 := by
      rw [hin, ← hss j, h]; simp
    rw [inner_self_eq_zero.mp h0, h, zero_smul]
  · rw [hu j h]
    simp only [hw, smul_smul]
    rw [mul_inv_cancel₀ h, one_smul]

/-! ### The matrix of an orthogonal map and the trace -/

theorem trace_eq_sum (N : Matrix (Fin n) (Fin n) ℝ) (v : OrthonormalBasis (Fin n) ℝ (E n)) :
    N.trace = ∑ j, ⟪v j, toEuclideanLin N (v j)⟫ := by
  rw [← LinearMap.trace_eq_sum_inner (toEuclideanLin N) v,
    toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

theorem inner_transpose (R : Matrix (Fin n) (Fin n) ℝ) (x y : E n) :
    ⟪x, toEuclideanLin Rᵀ y⟫ = ⟪toEuclideanLin R x, y⟫ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

theorem toEuclideanLin_mul_apply (A B : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  simp [toLpLin_apply, mulVec_mulVec]

theorem norm_orth {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ orthogonalGroup (Fin n) ℝ) (x : E n) :
    ‖toEuclideanLin R x‖ = ‖x‖ := by
  have h : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
  have h2 : ⟪toEuclideanLin R x, toEuclideanLin R x⟫ = ⟪x, x⟫ := by
    rw [← inner_transpose, ← toEuclideanLin_mul_apply, h]
    simp [toLpLin_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem trace_transpose_mul {M R : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) :
    (Rᵀ * M).trace = ∑ j, s j * ⟪toEuclideanLin R (v j), u j⟫ := by
  rw [trace_eq_sum _ v]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toEuclideanLin_mul_apply, inner_transpose, h.map, inner_smul_right]

/-- The orthogonal matrix that takes the basis `v` to the basis `u`. -/
theorem exists_cross (v u : OrthonormalBasis (Fin n) ℝ (E n)) :
    ∃ R ∈ orthogonalGroup (Fin n) ℝ, ∀ j, toEuclideanLin R (v j) = u j := by
  set e := v.equiv u (Equiv.refl _) with he
  set R := (toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).symm e.toLinearEquiv.toLinearMap
    with hR
  have hRx : ∀ x, toEuclideanLin R x = e x := by
    intro x; rw [hR, LinearEquiv.apply_symm_apply]; rfl
  refine ⟨R, ?_, fun j => by rw [hRx, he, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]⟩
  rw [mem_orthogonalGroup_iff']
  change Rᵀ * R = 1
  apply (toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).injective
  refine LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  rw [toEuclideanLin_mul_apply, inner_transpose, hRx, hRx, e.inner_map_map]
  simp [toLpLin_apply]

theorem trace_le {M R : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s)
    (hR : R ∈ orthogonalGroup (Fin n) ℝ) : (Rᵀ * M).trace ≤ ∑ j, s j := by
  rw [trace_transpose_mul h]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := real_inner_le_norm (toEuclideanLin R (v j)) (u j)
  rw [norm_orth hR, v.orthonormal.1, u.orthonormal.1, mul_one] at h1
  exact mul_le_of_le_one_right (h.nonneg j) h1

theorem trace_cross {M R : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s)
    (hR : ∀ j, toEuclideanLin R (v j) = u j) : (Rᵀ * M).trace = ∑ j, s j := by
  rw [trace_transpose_mul h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hR, real_inner_self_eq_norm_sq, u.orthonormal.1]
  simp

/-- Claim `best-fit`. -/
theorem bestFit (_hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (v u : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ) (h : SVD M v u s) :
    IsGreatest ((fun R => (Rᵀ * M).trace) ''
        (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) (∑ j, s j) ∧
      (∀ R : Matrix (Fin n) (Fin n) ℝ, (∀ j, toEuclideanLin R (v j) = u j) →
        (Rᵀ * M).trace = ∑ j, s j) ∧
      ∃ R ∈ orthogonalGroup (Fin n) ℝ, ∀ j, toEuclideanLin R (v j) = u j := by
  refine ⟨⟨?_, ?_⟩, fun R hR => trace_cross h hR, exists_cross v u⟩
  · obtain ⟨R, hR, hc⟩ := exists_cross v u
    exact ⟨R, hR, trace_cross h hc⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact trace_le h hR

/-! ### The nearest orthogonal matrix -/

theorem sum_sq_eq_trace (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, B i j ^ 2 = (Bᵀ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

theorem trace_transpose_self {M : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) :
    (Mᵀ * M).trace = ∑ j, s j ^ 2 := by
  rw [trace_transpose_mul h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.map, real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1]
  ring

/-- Claim `nearest-without-stretching`. -/
theorem nearestWithoutStretching (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v u : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ) (h : SVD A v u s) :
    IsLeast ((fun R : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, (A - R) i j ^ 2) ''
        (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)))
      (∑ j, (s j - 1) ^ 2) := by
  have key : ∀ R ∈ orthogonalGroup (Fin n) ℝ,
      ∑ i, ∑ j, (A - R) i j ^ 2 = ∑ j, s j ^ 2 + n - 2 * (Rᵀ * A).trace := by
    intro R hR
    have hRR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
    have hAR : (Aᵀ * R).trace = (Rᵀ * A).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose]
    rw [sum_sq_eq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, hRR, trace_one, trace_transpose_self h, hAR,
      Fintype.card_fin]
    ring
  have expand : ∑ j, (s j - 1) ^ 2 = ∑ j, s j ^ 2 + n - 2 * ∑ j, s j := by
    simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  constructor
  · obtain ⟨R, hR, hc⟩ := exists_cross v u
    refine ⟨R, hR, ?_⟩
    change ∑ i, ∑ j, (A - R) i j ^ 2 = _
    rw [key R hR, trace_cross h hc, expand]
  · rintro _ ⟨R, hR, rfl⟩
    change _ ≤ ∑ i, ∑ j, (A - R) i j ^ 2
    rw [key R hR, expand]
    have := trace_le h hR
    linarith

/-! ### Turns of the plane -/

theorem det_sq {M : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) :
    M.det ^ 2 = ∏ j, s j ^ 2 := by
  obtain ⟨R, hR, hc⟩ := exists_cross v u
  have hRR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
  have hdR : R.det ^ 2 = 1 := by
    have := congrArg Matrix.det hRR
    rwa [det_mul, det_transpose, det_one, ← sq] at this
  have hN : LinearMap.det (toEuclideanLin (Rᵀ * M)) = ∏ j, s j := by
    have hm : LinearMap.toMatrix v.toBasis v.toBasis (toEuclideanLin (Rᵀ * M))
        = diagonal s := by
      ext i j
      have : toEuclideanLin (Rᵀ * M) (v j) = s j • v j := by
        rw [toEuclideanLin_mul_apply, h.map, map_smul]
        congr 1
        refine ext_inner_left ℝ fun y => ?_
        rw [inner_transpose, ← hc j]
        rw [← inner_transpose, ← toEuclideanLin_mul_apply, hRR]
        simp [toLpLin_apply]
      rw [LinearMap.toMatrix_apply, v.coe_toBasis, this, map_smul, ← v.coe_toBasis,
        v.toBasis.repr_self, diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← LinearMap.det_toMatrix v.toBasis, hm, det_diagonal]
  have hN' : LinearMap.det (toEuclideanLin (Rᵀ * M)) = (Rᵀ * M).det := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [hN', det_mul, det_transpose] at hN
  calc M.det ^ 2 = (R.det * M.det) ^ 2 := by rw [mul_pow, hdR, one_mul]
    _ = ∏ j, s j ^ 2 := by rw [hN, Finset.prod_pow]

/-- The turns of the plane. -/
def turns : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {R | ∃ c t : ℝ, c ^ 2 + t ^ 2 = 1 ∧ R = !![c, -t; t, c]}

theorem turns_eq_special :
    turns = (specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext R
  rw [SetLike.mem_coe, mem_specialOrthogonalGroup_fin_two_iff]
  constructor
  · rintro ⟨c, t, h, rfl⟩
    simp [h]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨R 0 0, R 1 0, by rwa [h2, neg_sq] at h3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem greatest_linear (p q m : ℝ) (hm : 0 ≤ m) (h : p ^ 2 + q ^ 2 = m ^ 2) :
    IsGreatest ((fun R : Matrix (Fin 2) (Fin 2) ℝ => R 0 0 * p + R 1 0 * q) '' turns) m := by
  constructor
  · rcases eq_or_lt_of_le hm with h0 | h0
    · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      refine ⟨!![1, -0; 0, 1], ⟨1, 0, by norm_num, rfl⟩, ?_⟩
      simp [hp, hq, ← h0]
    · refine ⟨!![p / m, -(q / m); q / m, p / m], ⟨p / m, q / m, ?_, rfl⟩, ?_⟩
      · field_simp; linarith
      · simp; field_simp; linarith
  · rintro _ ⟨R, ⟨c, t, hct, rfl⟩, rfl⟩
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    have : (c * p + t * q) ^ 2 ≤ m ^ 2 := by
      have e : (c * p + t * q) ^ 2 + (c * q - t * p) ^ 2 = (c ^ 2 + t ^ 2) * (p ^ 2 + q ^ 2) := by
        ring
      rw [hct, one_mul, h] at e
      nlinarith [sq_nonneg (c * q - t * p)]
    exact le_of_abs_le (abs_le_of_sq_le_sq this hm)

/-- Claim `best-turn-in-the-plane`. -/
theorem bestTurnInThePlane (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v u : OrthonormalBasis (Fin 2) ℝ (E 2)) (s : Fin 2 → ℝ) (h : SVD M v u s) (hs : s 1 ≤ s 0) :
    turns = (specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) ∧
    IsGreatest ((fun R => (Rᵀ * M).trace) '' turns)
      (if 0 ≤ M.det then s 0 + s 1 else s 0 - s 1) := by
  refine ⟨turns_eq_special, ?_⟩
  have hS : M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
    have := trace_transpose_self h
    rw [← sum_sq_eq_trace] at this
    simp only [Fin.sum_univ_two] at this
    linarith
  have hD : M.det ^ 2 = (s 0 * s 1) ^ 2 := by
    rw [det_sq h, Fin.prod_univ_two, mul_pow]
  have habs : |M.det| = s 0 * s 1 :=
    (abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hD)).trans
      (abs_of_nonneg (mul_nonneg (h.nonneg 0) (h.nonneg 1)))
  have himg : (fun R => (Rᵀ * M).trace) '' turns =
      (fun R : Matrix (Fin 2) (Fin 2) ℝ =>
        R 0 0 * (M 0 0 + M 1 1) + R 1 0 * (M 1 0 - M 0 1)) '' turns := by
    refine Set.image_congr ?_
    rintro R ⟨c, t, -, rfl⟩
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [himg]
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := det_fin_two M
  apply greatest_linear
  · split
    · exact add_nonneg (h.nonneg 0) (h.nonneg 1)
    · exact sub_nonneg.mpr hs
  · split
    · next hd =>
      rw [abs_of_nonneg hd] at habs
      linear_combination hS + 2 * habs - 2 * hdet
    · next hd =>
      rw [abs_of_neg (not_le.mp hd)] at habs
      linear_combination hS - 2 * habs - 2 * hdet

/-! ### Lengths under `A` -/

theorem norm_sq_apply {M : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) (x : E n) :
    ‖toEuclideanLin M x‖ ^ 2 = ∑ j, (s j * ⟪v j, x⟫) ^ 2 := by
  have hx : toEuclideanLin M x = ∑ j, (s j * ⟪v j, x⟫) • u j := by
    conv_lhs => rw [← v.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h.map, smul_smul, mul_comm]
  rw [← real_inner_self_eq_norm_sq, hx, u.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [sq]

theorem sum_inner_sq (v : OrthonormalBasis (Fin n) ℝ (E n)) (x : E n) :
    ∑ j, ⟪v j, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  rw [← v.sum_sq_norm_inner_right x]
  simp [sq_abs]

theorem le_norm_apply {M : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) (x : E n)
    (a : ℝ) (ha : 0 ≤ a) (has : ∀ j, a ≤ s j) : a * ‖x‖ ≤ ‖toEuclideanLin M x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_apply h, mul_pow, ← sum_inner_sq v x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (has j) 2) (sq_nonneg _)

theorem norm_apply_le {M : Matrix (Fin n) (Fin n) ℝ}
    {v u : OrthonormalBasis (Fin n) ℝ (E n)} {s : Fin n → ℝ} (h : SVD M v u s) (x : E n)
    (b : ℝ) (hb : 0 ≤ b) (hsb : ∀ j, s j ≤ b) : ‖toEuclideanLin M x‖ ≤ b * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hb (norm_nonneg _))
  rw [norm_sq_apply h, mul_pow, ← sum_inner_sq v x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.nonneg j) (hsb j) 2) (sq_nonneg _)

/-- Claim `errors-backwards`. -/
theorem errorsBackwards (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (v u : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ) (h : SVD A v u s)
    (k : Fin n) (hk : ∀ j, s k ≤ s j) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsGreatest ((fun y => ‖toEuclideanLin A⁻¹ y‖) '' {y : E n | ‖y‖ ≤ δ}) (δ / s k) := by
  have inv1 : ∀ x : E n, toEuclideanLin A⁻¹ (toEuclideanLin A x) = x := by
    intro x
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul A hA]
    simp [toLpLin_apply]
  have inv2 : ∀ y : E n, toEuclideanLin A (toEuclideanLin A⁻¹ y) = y := by
    intro y
    rw [← toEuclideanLin_mul_apply, mul_nonsing_inv A hA]
    simp [toLpLin_apply]
  have hpos : 0 < s k := by
    refine lt_of_le_of_ne (h.nonneg k) fun h0 => ?_
    have h1 := inv1 (v k)
    rw [h.map, ← h0, zero_smul, map_zero] at h1
    have h2 := v.orthonormal.1 k
    rw [← h1, norm_zero] at h2
    exact zero_ne_one h2
  constructor
  · refine ⟨δ • u k, ?_, ?_⟩
    · simp [norm_smul, u.orthonormal.1 k, abs_of_nonneg hδ]
    · have : δ • u k = toEuclideanLin A ((δ / s k) • v k) := by
        rw [map_smul, h.map, smul_smul, div_mul_cancel₀ _ hpos.ne']
      change ‖toEuclideanLin A⁻¹ (δ • u k)‖ = δ / s k
      rw [this, inv1, norm_smul, v.orthonormal.1 k, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hδ hpos.le)]
  · rintro _ ⟨y, hy, rfl⟩
    change ‖toEuclideanLin A⁻¹ y‖ ≤ δ / s k
    rw [le_div_iff₀ hpos, mul_comm]
    have := le_norm_apply h (toEuclideanLin A⁻¹ y) (s k) hpos.le hk
    rw [inv2] at this
    exact this.trans hy

/-- Claim `eigenvalues-between`. -/
theorem eigenvaluesBetween (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v u : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ) (h : SVD A v u s)
    (first last : Fin n) (hfirst : ∀ j, s j ≤ s first) (hlast : ∀ j, s last ≤ s j) :
    (∀ (l : ℝ) (x : E n), x ≠ 0 → toEuclideanLin A x = l • x → s last ≤ |l| ∧ |l| ≤ s first) ∧
    (A.IsSymm → IsGreatest
      {r : ℝ | ∃ (l : ℝ) (x : E n), x ≠ 0 ∧ toEuclideanLin A x = l • x ∧ r = |l|} (s first)) := by
  have _ := hn
  have part1 : ∀ (l : ℝ) (x : E n), x ≠ 0 → toEuclideanLin A x = l • x →
      s last ≤ |l| ∧ |l| ≤ s first := by
    intro l x hx hl
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 := le_norm_apply h x (s last) (h.nonneg _) hlast
    have h2 := norm_apply_le h x (s first) (h.nonneg _) hfirst
    rw [hl, norm_smul, Real.norm_eq_abs] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 hxp, le_of_mul_le_mul_right h2 hxp⟩
  refine ⟨part1, fun hsym => ⟨?_, ?_⟩⟩
  swap
  · rintro _ ⟨l, x, hx, hl, rfl⟩
    exact (part1 l x hx hl).2
  set T := toEuclideanLin A with hT
  set a := s first with ha
  have hTsym : ∀ x y : E n, ⟪T x, y⟫ = ⟪x, T y⟫ := by
    intro x y
    have := inner_transpose A x y
    rw [hsym.eq] at this
    exact this.symm
  have hsq : T (T (v first)) = (a * a) • v first := by
    apply v.repr.injective
    ext j
    rw [v.repr_apply_apply, v.repr_apply_apply, ← hTsym, h.map, h.map, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, orthonormal_iff_ite.mp u.orthonormal,
      orthonormal_iff_ite.mp v.orthonormal]
    split
    · next hj => subst hj; rw [← ha]; ring
    · simp
  have hv0 : v first ≠ 0 := by
    intro h0
    have := v.orthonormal.1 first
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have ha0 : 0 ≤ a := h.nonneg _
  by_cases hw : T (v first) + a • v first = 0
  · refine ⟨-a, v first, hv0, ?_, by rw [abs_neg, abs_of_nonneg ha0]⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hw
  · refine ⟨a, _, hw, ?_, (abs_of_nonneg ha0).symm⟩
    rw [map_add, map_smul, hsq, smul_add, smul_smul, add_comm]

/-! ### The pond -/

/-- Claim `pond`. -/
theorem pond (c : ℝ) (hc : 0 < c) (x y : ℕ → ℝ) (x0 : x 0 = 0) (y0 : y 0 = 1)
    (hx : ∀ n, x (n + 1) = 0.9 * x n + c * y n) (hy : ∀ n, y (n + 1) = 0.8 * y n) :
    (∀ n, x n = 10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n)) ∧ (∀ n, n ≠ 6 → x n < x 6) := by
  have hyn : ∀ n, y n = (0.8 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [y0]
    | succ n ih => rw [hy, ih, pow_succ]; ring
  have hxn : ∀ n, x n = 10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n) := by
    intro n
    induction n with
    | zero => simp [x0]
    | succ n ih => rw [hx, ih, hyn, pow_succ, pow_succ]; ring
  refine ⟨hxn, ?_⟩
  set d : ℕ → ℝ := fun n => (0.9 : ℝ) ^ n - 0.8 ^ n with hd
  have step : ∀ n, d (n + 1) - d n = 0.1 * 0.8 ^ n * (2 - (9 / 8 : ℝ) ^ n) := by
    intro n
    have : (0.9 : ℝ) ^ n = 0.8 ^ n * (9 / 8) ^ n := by
      rw [← mul_pow]; norm_num
    simp only [hd, pow_succ]
    rw [this]; ring
  have up : ∀ n, n < 6 → d n < d (n + 1) := by
    intro n hn
    rw [← sub_pos, step]
    have h1 : (9 / 8 : ℝ) ^ n ≤ (9 / 8) ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (9 / 8 : ℝ) ^ 5 < 2 := by norm_num
    exact mul_pos (by positivity) (by linarith)
  have down : ∀ n, 6 ≤ n → d (n + 1) < d n := by
    intro n hn
    rw [← sub_neg, step]
    have h1 : (9 / 8 : ℝ) ^ 6 ≤ (9 / 8) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2 : (2 : ℝ) < (9 / 8) ^ 6 := by norm_num
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have below : ∀ k, k < 6 → d k < d 6 := by
    intro k hk
    have h0 := up 0 (by norm_num)
    have h1 := up 1 (by norm_num)
    have h2 := up 2 (by norm_num)
    have h3 := up 3 (by norm_num)
    have h4 := up 4 (by norm_num)
    have h5 := up 5 (by norm_num)
    simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
    interval_cases k <;> linarith
  have above : ∀ k, 7 ≤ k → d k < d 6 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact down 6 le_rfl
    | succ k hk ih => exact (down k (by omega)).trans ih
  intro n hn
  rw [hxn n, hxn 6]
  have : d n < d 6 := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact below n h
    · exact above n h
  exact mul_lt_mul_of_pos_left this (by positivity)

/-! ### The long run -/

open scoped Matrix.Norms.L2Operator in
/-- Claim `pond-in-the-long-run`. -/
theorem pondInTheLongRun (c : ℝ) :
    Tendsto (fun n : ℕ => ‖(!![0.9, c; 0, 0.8] : Matrix (Fin 2) (Fin 2) ℝ) ^ n‖ ^ (1 / n : ℝ))
      atTop (𝓝 0.9) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0.9, c; 0, 0.8] with hA
  have hpow : ∀ n : ℕ, A ^ n =
      !![(0.9 : ℝ) ^ n, 10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n); 0, (0.8 : ℝ) ^ n] := by
    intro n
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih, hA]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring
  set K : ℝ := 2 + 10 * |c| with hK
  have hKpos : 0 < K := by positivity
  have lower : ∀ n : ℕ, (0.9 : ℝ) ^ n ≤ ‖A ^ n‖ := by
    intro n
    have h := l2_opNorm_mulVec (A ^ n) (EuclideanSpace.single 0 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ h
    refine le_trans ?_ (PiLp.norm_apply_le _ 0)
    simp [hpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      abs_of_nonneg (show (0 : ℝ) ≤ 0.9 by norm_num)]
  have upper : ∀ n : ℕ, ‖A ^ n‖ ≤ K * (0.9 : ℝ) ^ n := by
    intro n
    have hq : (0.8 : ℝ) ^ n ≤ 0.9 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hq0 : (0 : ℝ) ≤ 0.8 ^ n := by positivity
    have hp0 : (0 : ℝ) ≤ 0.9 ^ n := by positivity
    have split : A ^ n = diagonal ![(0.9 : ℝ) ^ n, 0.8 ^ n]
        + (10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n)) • single 0 1 (1 : ℝ) := by
      rw [hpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single]
    have h1 : ‖diagonal ![(0.9 : ℝ) ^ n, 0.8 ^ n]‖ ≤ 0.9 ^ n := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hp0]
      intro i
      fin_cases i <;> simp [abs_of_nonneg (show (0 : ℝ) ≤ 0.9 by norm_num),
        abs_of_nonneg (show (0 : ℝ) ≤ 0.8 by norm_num), hq]
    have h2 : ‖single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le z 1)
      have : (toEuclideanLin (𝕜 := ℝ) (single (0 : Fin 2) (1 : Fin 2) (1 : ℝ))) z
          = EuclideanSpace.single 0 (z 1) := by
        ext i
        fin_cases i <;> simp [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single]
      change ‖(toEuclideanLin (𝕜 := ℝ) (single (0 : Fin 2) (1 : Fin 2) (1 : ℝ))) z‖ = ‖z 1‖
      rw [this, PiLp.norm_single]
    have h3 : ‖10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n)‖ ≤ 10 * |c| * 0.9 ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq),
        abs_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 := norm_add_le (diagonal ![(0.9 : ℝ) ^ n, 0.8 ^ n])
      ((10 * c * ((0.9 : ℝ) ^ n - 0.8 ^ n)) • single (0 : Fin 2) (1 : Fin 2) (1 : ℝ))
    rw [← split, norm_smul] at h4
    have h5 := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    have : (0 : ℝ) ≤ 0.9 ^ n := hp0
    rw [hK]
    linarith
  have lim : Tendsto (fun n : ℕ => K ^ (1 / n : ℝ) * 0.9) atTop (𝓝 0.9) := by
    have h0 : Tendsto (fun n : ℕ => (1 / n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := K)).rpow h0 (Or.inl hKpos.ne')
    rw [Real.rpow_zero] at this
    simpa using this.mul_const (0.9 : ℝ)
  have root : ∀ n : ℕ, n ≠ 0 → ((0.9 : ℝ) ^ n) ^ (1 / n : ℝ) = 0.9 := by
    intro n hn
    rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have := Real.rpow_le_rpow (by positivity) (lower n) (show (0 : ℝ) ≤ 1 / n by positivity)
    rwa [root n hn] at this
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have := Real.rpow_le_rpow (norm_nonneg _) (upper n) (show (0 : ℝ) ≤ 1 / n by positivity)
    rwa [Real.mul_rpow hKpos.le (by positivity), root n hn] at this

end Arche.Lessons.Claims.P3082B12
