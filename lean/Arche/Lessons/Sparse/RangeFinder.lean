import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! The range of a few products `A Ω`: the error of the projection onto it. -/

namespace Arche.Lessons.Sparse.RangeFinder

open Matrix Module WithLp
open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The square of the Frobenius norm: the sum of the squares of the entries. -/
def frobSq (M : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- A column, as a vector of the Euclidean space. -/
def colV (M : Matrix ι κ ℝ) (j : κ) : EuclideanSpace ℝ ι := toLp 2 fun i => M i j

/-- A row, as a vector of the Euclidean space. -/
def rowV (M : Matrix ι κ ℝ) (i : ι) : EuclideanSpace ℝ κ := toLp 2 fun j => M i j

/-- The space spanned by the columns. -/
def colSpan (Y : Matrix ι κ ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range (colV Y))

/-- The matrix, in the standard basis, of the orthogonal projection onto the space spanned by
the columns of `Y`. -/
def rangeProj [DecidableEq ι] (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (colSpan Y).starProjection (EuclideanSpace.single j 1) i

lemma frobSq_nonneg (M : Matrix ι κ ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_row (M : Matrix ι κ ℝ) : frobSq M = ∑ i, ‖rowV M i‖ ^ 2 := by
  simp [frobSq, rowV, EuclideanSpace.real_norm_sq_eq]

lemma frobSq_col (M : Matrix ι κ ℝ) : frobSq M = ∑ j, ‖colV M j‖ ^ 2 := by
  rw [frobSq, Finset.sum_comm]
  simp [colV, EuclideanSpace.real_norm_sq_eq]

lemma colV_sub (M N : Matrix ι κ ℝ) (j : κ) : colV (M - N) j = colV M j - colV N j := by
  ext i; simp [colV]

/-- The columns of `P A` are the projections of the columns of `A`. -/
lemma colV_rangeProj_mul [DecidableEq ι] (Y : Matrix ι κ ℝ) (A : Matrix ι τ ℝ) (j : τ) :
    colV (rangeProj Y * A) j = (colSpan Y).starProjection (colV A j) := by
  have h : colV A j = ∑ i, A i j • EuclideanSpace.single i (1 : ℝ) := by
    ext a
    simp [colV, Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  ext a
  simp [colV, rangeProj, Matrix.mul_apply, mul_comm]

/-- The columns of `Y X` are combinations of the columns of `Y`. -/
lemma colV_mul_mem (Y : Matrix ι κ ℝ) (X : Matrix κ τ ℝ) (j : τ) :
    colV (Y * X) j ∈ colSpan Y := by
  have h : colV (Y * X) j = ∑ b, X b j • colV Y b := by
    ext a
    simp [colV, Matrix.mul_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- Step 1: every combination of the columns gives a bound. -/
lemma every_combination [DecidableEq ι] (A : Matrix ι τ ℝ) (Y : Matrix ι κ ℝ)
    (X : Matrix κ τ ℝ) : frobSq (A - rangeProj Y * A) ≤ frobSq (A - Y * X) := by
  rw [frobSq_col, frobSq_col]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [colV_sub, colV_sub, colV_rangeProj_mul, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    (⟨_, colV_mul_mem Y X j⟩ : colSpan Y)

/-- Pythagoras for each row: the rows of `B` are perpendicular to the columns of `V`. -/
lemma pythagoras (B C : Matrix ι κ ℝ) (h : B * Cᵀ = 0) :
    frobSq (B - C) = frobSq B + frobSq C := by
  unfold frobSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∑ j, B i j * C i j = 0 := by simpa [Matrix.mul_apply] using congrFun (congrFun h i) i
  have : ∑ j, (B - C) i j ^ 2 = ∑ j, B i j ^ 2 + ∑ j, C i j ^ 2 - 2 * ∑ j, B i j * C i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring
  rw [this, h0]; ring

lemma frobSq_trace (M : Matrix ι κ ℝ) : frobSq M = (M * Mᵀ).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, sq]

/-- Multiplication with the transpose of orthonormal columns keeps the norm. -/
lemma frobSq_mul_transpose [DecidableEq τ] (C : Matrix ι τ ℝ) (V : Matrix κ τ ℝ)
    (hV : Vᵀ * V = 1) : frobSq (C * Vᵀ) = frobSq C := by
  rw [frobSq_trace, frobSq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV,
    Matrix.one_mul]

/-- Step 2, part (a) of `ana.sparse.matrix`. -/
theorem partA [DecidableEq ι] [DecidableEq τ] (A : Matrix ι κ ℝ) {l : Type*} [Fintype l]
    (Ω : Matrix κ l ℝ) (V : Matrix κ τ ℝ) (R : Matrix l τ ℝ) (hV : Vᵀ * V = 1)
    (hR : Vᵀ * Ω * R = 1) :
    frobSq (A - rangeProj (A * Ω) * A) ≤
      frobSq (A - A * V * Vᵀ) + frobSq ((A - A * V * Vᵀ) * Ω * R) := by
  set B := A - A * V * Vᵀ with hB
  set C := B * Ω * R with hC
  have hA : A = A * V * Vᵀ + B := by rw [hB]; abel
  have hX : A * Ω * (R * Vᵀ) = A * V * Vᵀ + C * Vᵀ := by
    calc A * Ω * (R * Vᵀ) = (A * V * Vᵀ + B) * Ω * (R * Vᵀ) := by rw [← hA]
      _ = A * V * (Vᵀ * Ω * R) * Vᵀ + C * Vᵀ := by
        rw [hC]; simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one]
  have hBV : B * V = 0 := by
    rw [hB, Matrix.sub_mul, Matrix.mul_assoc (A * V), hV, Matrix.mul_one, sub_self]
  calc frobSq (A - rangeProj (A * Ω) * A) ≤ frobSq (A - A * Ω * (R * Vᵀ)) := every_combination ..
    _ = frobSq (B - C * Vᵀ) := by rw [hX, hB]; congr 1; abel
    _ = frobSq B + frobSq (C * Vᵀ) := pythagoras _ _ (by
        rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hBV, Matrix.zero_mul])
    _ = _ := by rw [frobSq_mul_transpose C V hV]

/-- A singular value decomposition as in `lin.svd.existence`, with `p = min m n`. -/
structure IsSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (σ : Fin (min m n) → ℝ) : Prop where
  anti : Antitone σ
  nonneg : ∀ i, 0 ≤ σ i
  head : ∀ i : Fin (min m n), toLp 2 (A *ᵥ ⇑(v (i.castLE (min_le_right m n)))) =
    σ i • u (i.castLE (min_le_left m n))
  tail : ∀ i : Fin n, min m n ≤ i → A *ᵥ ⇑(v i) = 0

/-- The matrix with the columns `v₁, …, v_k`. -/
def firstCols {n k : ℕ} (hk : k ≤ n)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun a j => v (j.castLE hk) a

lemma orthoSum {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    ∑ a, v i a * v j a = if i = j then 1 else 0 := by
  rw [← v.inner_eq_ite i j]
  simp [PiLp.inner_apply, mul_comm]

lemma firstCols_orthonormal {n k : ℕ} (hk : k ≤ n)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (firstCols hk v)ᵀ * firstCols hk v = 1 := by
  ext i j
  simp [firstCols, Matrix.mul_apply, orthoSum, Matrix.one_apply, Fin.ext_iff]

/-- The length of a row can be computed in the basis `v`. -/
lemma frobSq_basis {n : ℕ} (M : Matrix ι (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    frobSq M = ∑ j, ‖toLp 2 (M *ᵥ ⇑(v j))‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [frobSq_row, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← v.sum_sq_inner_left (rowV M i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowV, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- `V Vᵀ v_j` is `v_j` for `j < k` and `0` otherwise, so `B v_j` is `0` or `A v_j`. -/
lemma rest_mulVec {n k : ℕ} (hk : k ≤ n) (A : Matrix ι (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    (A - A * firstCols hk v * (firstCols hk v)ᵀ) *ᵥ ⇑(v j) =
      if j.val < k then 0 else A *ᵥ ⇑(v j) := by
  have h : (firstCols hk v)ᵀ *ᵥ ⇑(v j) = fun i : Fin k => if i.castLE hk = j then 1 else 0 := by
    ext i
    simp [firstCols, Matrix.mulVec, dotProduct, orthoSum]
  have h2 : (firstCols hk v) *ᵥ (fun i : Fin k => if i.castLE hk = j then (1 : ℝ) else 0) =
      if j.val < k then ⇑(v j) else 0 := by
    ext a
    split_ifs with hj
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨j, hj⟩]
      · simp [firstCols]
      · intro b _ hb
        have : b.castLE hk ≠ j := fun e => hb (Fin.ext (by simp [← e]))
        simp [this]
      · simp
    · have (b : Fin k) : b.castLE hk ≠ j := fun e => hj (by rw [← e]; exact b.isLt)
      simp [Matrix.mulVec, dotProduct, this]
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, h2]
  split_ifs <;> simp

/-- Step 3, the size of the rest. -/
theorem size_rest {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {v u σ} (h : IsSVD A v u σ)
    (hk : k ≤ min m n) :
    frobSq (A - A * firstCols (hk.trans (min_le_right m n)) v *
      (firstCols (hk.trans (min_le_right m n)) v)ᵀ) =
      ∑ i : Fin (min m n) with k ≤ i.val, σ i ^ 2 := by
  rw [frobSq_basis _ v, Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (Fin.castLE (min_le_right m n))
    (fun a _ b _ e => Fin.castLE_injective _ e) (by simp) ?_ ?_
  · intro j _ hj
    have : min m n ≤ j := by
      by_contra hc
      exact hj ⟨⟨j, not_le.mp hc⟩, by simp, rfl⟩
    rw [rest_mulVec, h.tail j this]
    simp
  · intro i _
    rw [rest_mulVec]
    by_cases hi : k ≤ i.val
    · have : ¬ (i.castLE (min_le_right m n)).val < k := by simpa using hi
      rw [ite_eq_left hi, ite_eq_right this, h.head, norm_smul, mul_pow]
      simp
    · have : (i.castLE (min_le_right m n)).val < k := by simpa using hi
      rw [ite_eq_right hi, ite_eq_left this]
      simp

/-- If the rank is at most `k`, the later singular values vanish. -/
lemma sigma_zero {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {v u σ} (h : IsSVD A v u σ)
    (hr : A.rank ≤ k) (i : Fin (min m n)) (hi : k ≤ i.val) : σ i = 0 := by
  by_contra hne
  have pos : 0 < σ i := lt_of_le_of_ne (h.nonneg i) (Ne.symm hne)
  let g : Fin (i.val + 1) → Fin (min m n) := fun j => ⟨j, by omega⟩
  have hg (j) : σ (g j) ≠ 0 := (pos.trans_le (h.anti (Fin.le_def.mpr (by simp [g]; omega)))).ne'
  have li : LinearIndependent ℝ fun j => u ((g j).castLE (min_le_left m n)) :=
    (u.orthonormal.linearIndependent.comp _ (by
      intro a b e; simpa [g, Fin.ext_iff] using e))
  have li2 := li.units_smul fun j => Units.mk0 (σ (g j)) (hg j)
  have li3 : LinearIndependent ℝ fun j : Fin (i.val + 1) =>
      A *ᵥ ⇑(v ((g j).castLE (min_le_right m n))) := by
    have := li2.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j a
    have := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x a) (h.head (g j))
    simpa using this
  let w : Fin (i.val + 1) → LinearMap.range A.mulVecLin := fun j =>
    ⟨A *ᵥ ⇑(v ((g j).castLE (min_le_right m n))), LinearMap.mem_range_self A.mulVecLin _⟩
  have li4 : LinearIndependent ℝ w := LinearIndependent.of_comp (Submodule.subtype _) li3
  have := li4.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin] at hr
  omega

/-- `ana.sparse.matrix.proof`. The conclusions (a) and (b), and the last remark on the rank. -/
theorem range_of_products {m n l k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (R : Matrix (Fin l) (Fin k) ℝ) :
    (∀ V : Matrix (Fin n) (Fin k) ℝ, Vᵀ * V = 1 → Vᵀ * Ω * R = 1 →
      frobSq (A - rangeProj (A * Ω) * A) ≤
        frobSq (A - A * V * Vᵀ) + frobSq ((A - A * V * Vᵀ) * Ω * R)) ∧
    (∀ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (u : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (σ : Fin (min m n) → ℝ),
      IsSVD A v u σ → ∀ hk : k ≤ min m n,
      let V := firstCols (hk.trans (min_le_right m n)) v
      Vᵀ * Ω * R = 1 →
      frobSq (A - A * V * Vᵀ) = ∑ i : Fin (min m n) with k ≤ i.val, σ i ^ 2 ∧
      (A.rank ≤ k → rangeProj (A * Ω) * A = A)) ∧
    (rangeProj (A * Ω) * A).rank ≤ l := by
  refine ⟨fun V => partA A Ω V R, ?_, ?_⟩
  · intro v u σ h hk V hR
    have size := size_rest h hk
    refine ⟨size, fun hr => ?_⟩
    have zero : frobSq (A - A * V * Vᵀ) = 0 := size.trans (Finset.sum_eq_zero fun i hi => by
      rw [sigma_zero h hr i (Finset.mem_filter.mp hi).2]; simp)
    have entry {κ' : Type} [Fintype κ'] {M : Matrix (Fin m) κ' ℝ} (hM : frobSq M = 0) : M = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (M i j)).mp hM i (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (M i j)).mp h1 j (Finset.mem_univ _))
    have a := partA A Ω V R (firstCols_orthonormal _ v) hR
    rw [entry zero, Matrix.zero_mul, Matrix.zero_mul] at a
    have z : frobSq (0 : Matrix (Fin m) (Fin k) ℝ) = 0 := by simp [frobSq]
    have z' : frobSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [frobSq]
    rw [z, z', add_zero] at a
    exact (sub_eq_zero.mp (entry (le_antisymm a (frobSq_nonneg _)))).symm
  · have mem (j : Fin n) : ∃ c : Fin l → ℝ,
        ∑ b, c b • colV (A * Ω) b = colV (rangeProj (A * Ω) * A) j := by
      rw [colV_rangeProj_mul]
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.starProjection_apply_mem _ _)
    choose c hc using mem
    have e : rangeProj (A * Ω) * A = (A * Ω) * Matrix.of fun b j => c j b := by
      ext i j
      have := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x i) (hc j)
      simp only [colV] at this
      rw [Matrix.mul_apply (M := A * Ω)]
      simpa [mul_comm] using this.symm
    rw [e]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

end

end Arche.Lessons.Sparse.RangeFinder
