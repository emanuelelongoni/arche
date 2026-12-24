import Arche.Lessons.Manifolds.RegularValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The orthogonal matrices as the preimage of a regular value. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology Matrix
open Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.RegularValue
namespace Arche.Lessons.Manifolds.Orthogonal

/-- The space of the real `n × n` matrices, with the maximum norm. -/
def Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

instance (n : ℕ) : NormedAddCommGroup (Mat n) := Matrix.normedAddCommGroup
instance (n : ℕ) : NormedSpace ℝ (Mat n) := Matrix.normedSpace
instance (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℝ))

variable {n : ℕ}

/-- A point of the space, as a matrix that can be multiplied and transposed. -/
def m (A : Mat n) : Matrix (Fin n) (Fin n) ℝ := A

/-- The space of the symmetric matrices. -/
def Sym (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | (m A)ᵀ = m A}
  add_mem' {A B} hA hB := by
    change (m A + m B)ᵀ = m A + m B
    rw [Matrix.transpose_add, show (m A)ᵀ = m A from hA, show (m B)ᵀ = m B from hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c A hA := by
    change (c • m A)ᵀ = c • m A
    rw [Matrix.transpose_smul, show (m A)ᵀ = m A from hA]

/-- The symmetric matrix with the given entries on and above the diagonal. -/
def fill (a : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩

/-- The entries on and above the diagonal are coordinates of a symmetric matrix. -/
def symEquiv (n : ℕ) : Sym n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) where
  toFun A p := m A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨fill a, by
    ext i j
    change fill a j i = fill a i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [fill, h.le, not_le.2 h]
    · rfl
    · simp [fill, h.le, not_le.2 h]⟩
  left_inv A := by
    apply Subtype.ext
    change fill (fun p => m A.1 p.1.1 p.1.2) = m A.1
    ext i j
    by_cases h : i ≤ j
    · simp [fill, h]
    · simpa [fill, h] using congrFun (congrFun A.2 i) j
  right_inv a := by
    funext ⟨⟨i, j⟩, h⟩
    change fill a i j = _
    simp [fill, show i ≤ j from h]

lemma finrank_sym (n : ℕ) : Module.finrank ℝ (Sym n) = n * (n + 1) / 2 := by
  rw [(symEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2).card
      = ∑ j : Fin n, ((j : ℕ) + 1) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => j + 1) n]
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  rw [Finset.sum_range_succ'] at h2
  simp only [add_zero, Nat.add_sub_cancel] at h2
  rw [mul_comm] at h2
  exact (Nat.div_eq_of_eq_mul_left two_pos (by rw [mul_comm n]; linarith)).symm

lemma finrank_mat (n : ℕ) : Module.finrank ℝ (Mat n) = n * n := by
  change Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = _
  rw [Module.finrank_matrix]; simp

/-- The map `A ↦ AᵀA` into the symmetric matrices. -/
def f (A : Mat n) : Sym n := ⟨(m A)ᵀ * m A, by
  change ((m A)ᵀ * m A)ᵀ = (m A)ᵀ * m A
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]⟩

/-- The unit matrix as a symmetric matrix. -/
def one : Sym n := ⟨(1 : Matrix (Fin n) (Fin n) ℝ), Matrix.transpose_one⟩

/-- The linear map `H ↦ AᵀH + HᵀA`. -/
def D (A : Mat n) : Mat n →L[ℝ] Sym n := LinearMap.toContinuousLinearMap
  { toFun := fun K => ⟨(m A)ᵀ * m K + (m K)ᵀ * m A, by
      change ((m A)ᵀ * m K + (m K)ᵀ * m A)ᵀ = (m A)ᵀ * m K + (m K)ᵀ * m A
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]⟩
    map_add' := fun K L => Subtype.ext (by
      change (m A)ᵀ * (m K + m L) + (m K + m L)ᵀ * m A
        = ((m A)ᵀ * m K + (m K)ᵀ * m A) + ((m A)ᵀ * m L + (m L)ᵀ * m A)
      rw [Matrix.transpose_add, mul_add, add_mul]; abel)
    map_smul' := fun c K => Subtype.ext (by
      change (m A)ᵀ * (c • m K) + (c • m K)ᵀ * m A = c • ((m A)ᵀ * m K + (m K)ᵀ * m A)
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]) }

lemma coe_D (A K : Mat n) : m (D A K : Mat n) = (m A)ᵀ * m K + (m K)ᵀ * m A := rfl

/-- The rest of the expansion is `HᵀH`. -/
lemma expansion (A K : Mat n) : f (A + K) = f A + D A K + f K := Subtype.ext (by
  change (m A + m K)ᵀ * (m A + m K)
    = (m A)ᵀ * m A + ((m A)ᵀ * m K + (m K)ᵀ * m A) + (m K)ᵀ * m K
  rw [Matrix.transpose_add, add_mul, mul_add, mul_add]; abel)

lemma f_smooth : ContDiff ℝ ∞ (f (n := n)) := by
  -- `f` is quadratic: `f A = ½ D A A`, and `D` is linear in `A`
  let L : Mat n →L[ℝ] Mat n →L[ℝ] Sym n := LinearMap.toContinuousLinearMap
    { toFun := D
      map_add' := fun A B => by
        ext1 K; apply Subtype.ext
        change (m A + m B)ᵀ * m K + (m K)ᵀ * (m A + m B)
          = ((m A)ᵀ * m K + (m K)ᵀ * m A) + ((m B)ᵀ * m K + (m K)ᵀ * m B)
        rw [Matrix.transpose_add, mul_add, add_mul]; abel
      map_smul' := fun c A => by
        ext1 K; apply Subtype.ext
        change (c • m A)ᵀ * m K + (m K)ᵀ * (c • m A) = c • ((m A)ᵀ * m K + (m K)ᵀ * m A)
        rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add] }
  have h : (f (n := n)) = fun A => (1 / 2 : ℝ) • L A A := by
    funext A; apply Subtype.ext
    change (m A)ᵀ * m A = (1 / 2 : ℝ) • ((m A)ᵀ * m A + (m A)ᵀ * m A)
    rw [← two_smul ℝ, smul_smul]; norm_num
  rw [h]
  exact (L.contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ)

/-- The derivative, read off from the terms that are linear in `H`. -/
lemma f_deriv (A : Mat n) : HasFDerivAt f (D A) A := by
  have h1 := (f_smooth.differentiable (by simp) A).hasFDerivAt
  suffices h : fderiv ℝ f A = D A from h ▸ h1
  ext1 K
  have hc : HasDerivAt (fun t : ℝ => A + t • K) ((1 : ℝ) • K) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add A
  rw [one_smul] at hc
  have h2 : HasDerivAt (fun t : ℝ => f (A + t • K)) (fderiv ℝ f A K) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => A + t • K) (l := f) 0 (by simpa using h1) hc
  have h3 : (fun t : ℝ => f (A + t • K)) = fun t => f A + t • D A K + (t ^ 2) • f K := by
    funext t
    rw [expansion, map_smul]
    congr 1
    apply Subtype.ext
    change (t • m K)ᵀ * (t • m K) = t ^ 2 • ((m K)ᵀ * m K)
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
  have h4 : HasDerivAt (fun t : ℝ => f A + t • D A K + (t ^ 2) • f K)
      ((1 : ℝ) • D A K + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) • f K) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (D A K)).const_add (f A)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (f K))
  rw [h3] at h2
  simpa using h2.unique h4

lemma f_mfderiv (A K : Mat n) :
    @Eq (Sym n) (mfderiv 𝓘(ℝ, Mat n) 𝓘(ℝ, Sym n) f A K) (D A K) := by
  have h := (f_deriv A).fderiv
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h K

/-- The set of the orthogonal matrices. -/
def O (n : ℕ) : Set (Mat n) := {A | m A ∈ Matrix.orthogonalGroup (Fin n) ℝ}

lemma preimage_one : f ⁻¹' {one} = O n := by
  ext A
  change _ ↔ m A ∈ Matrix.orthogonalGroup (Fin n) ℝ
  rw [Matrix.mem_orthogonalGroup_iff']
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The unit matrix is a regular value: `H = ½AS` is a solution of `Df(A)H = S`. -/
lemma regular : IsRegularValue 𝓘(ℝ, Mat n) 𝓘(ℝ, Sym n) (f (n := n)) one := by
  intro A hA (S : Sym n)
  have hA' : (m A)ᵀ * m A = 1 := congrArg Subtype.val hA
  let K : Mat n := (1 / 2 : ℝ) • (m A * m (S : Mat n))
  refine ⟨K, (f_mfderiv A K).trans ?_⟩
  apply Subtype.ext
  have hS : (m (S : Mat n))ᵀ = m (S : Mat n) := S.2
  change (m A)ᵀ * ((1 / 2 : ℝ) • (m A * m (S : Mat n)))
    + ((1 / 2 : ℝ) • (m A * m (S : Mat n)))ᵀ * m A = m (S : Mat n)
  rw [Matrix.transpose_smul, Matrix.transpose_mul, hS, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_assoc, mul_assoc (m (S : Mat n)), hA', one_mul, mul_one, ← add_smul]
  norm_num

/-- `geo.manifolds.eg-orthogonal`. The orthogonal matrices are the preimage of the regular value
`1` of `A ↦ AᵀA`. They form a compact submanifold of dimension `n(n-1)/2`, and the tangent space
at `1` consists of the skew-symmetric matrices. -/
theorem orthogonal (n : ℕ) :
    Module.finrank ℝ (Mat n) = n ^ 2 ∧ Module.finrank ℝ (Sym n) = n * (n + 1) / 2 ∧
    f ⁻¹' {one} = O n ∧
    (∀ A K : Mat n, m (fderiv ℝ f A K : Mat n) = (m A)ᵀ * m K + (m K)ᵀ * m A) ∧
    IsRegularValue 𝓘(ℝ, Mat n) 𝓘(ℝ, Sym n) (f (n := n)) one ∧
    IsSubmanifold 𝓘(ℝ, Mat n) (n * (n - 1) / 2) (n * (n + 1) / 2) (O n) ∧
    TangentVectors 𝓘(ℝ, Mat n) (O n) (1 : Matrix (Fin n) (Fin n) ℝ) =
      {K : Mat n | (m K)ᵀ = -m K} ∧
    IsCompact (O n) := by
  have hf : ContMDiff 𝓘(ℝ, Mat n) 𝓘(ℝ, Sym n) ∞ f := f_smooth.contMDiff
  let U : Mat n := (1 : Matrix (Fin n) (Fin n) ℝ)
  have hU : m U = 1 := rfl
  have h1 : U ∈ f ⁻¹' {one} := by
    rw [preimage_one]; exact one_mem (Matrix.orthogonalGroup (Fin n) ℝ)
  obtain ⟨-, hL, hcl, hT⟩ := regularValue hf regular ⟨U, h1⟩
  have hk : n * n - n * (n + 1) / 2 = n * (n - 1) / 2 := by
    have a : n * (n + 1) / 2 * 2 = n * (n + 1) :=
      Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
    have b : n * (n - 1) / 2 * 2 = n * (n - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | k
    · rfl
    · simp only [Nat.add_sub_cancel] at *
      have c : (k + 1) * (k + 1) * 2 = (k + 1) * (k + 1 + 1) + (k + 1) * k := by ring
      omega
  rw [finrank_mat, finrank_sym, hk, preimage_one] at hL
  refine ⟨by rw [finrank_mat, sq], finrank_sym n, preimage_one,
    fun A K => by rw [(f_deriv A).fderiv, coe_D], regular, hL, ?_, ?_⟩
  · change TangentVectors 𝓘(ℝ, Mat n) (O n) U = _
    rw [← preimage_one, hT U h1]
    refine Set.ext fun (K : Mat n) => ?_
    change @Eq (Sym n) (mfderiv 𝓘(ℝ, Mat n) 𝓘(ℝ, Sym n) f U K) 0 ↔ (m K)ᵀ = -m K
    rw [f_mfderiv]
    have h3 : m (D U K : Mat n) = m K + (m K)ᵀ := by
      rw [coe_D, hU, Matrix.transpose_one, one_mul, mul_one]
    constructor
    · intro h
      have : m (D U K : Mat n) = 0 := congrArg Subtype.val h
      rw [h3] at this
      exact eq_neg_of_add_eq_zero_right this
    · intro h
      apply Subtype.ext
      exact h3.trans (by rw [h]; exact add_neg_cancel _)
  · -- closed and bounded, since the columns have length one
    rw [preimage_one] at hcl
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Mat n)) (r := 1)).subset fun A hA => ?_)
    rw [mem_closedBall_zero_iff]
    refine (Matrix.norm_le_iff zero_le_one).2 fun i j => ?_
    have hA' : (m A)ᵀ * m A = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hA
    have h4 : ∑ k, m A k j ^ 2 = 1 := by
      have := congrFun (congrFun hA' j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      simpa [Matrix.transpose_apply, sq] using this
    have h5 : m A i j ^ 2 ≤ 1 := h4 ▸
      Finset.single_le_sum (f := fun k => m A k j ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by change m A i j * m A i j ≤ 1; nlinarith)

/-- The dimensions one and three for matrices of size two and three. -/
example : 2 * (2 - 1) / 2 = 1 ∧ 3 * (3 - 1) / 2 = 3 := by decide

end Arche.Lessons.Manifolds.Orthogonal
