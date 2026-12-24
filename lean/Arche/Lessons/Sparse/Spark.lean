import Arche.Lessons.Sparse.Shared
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! `ana.sparse.spark`: when a sparse solution is the only one. -/

namespace Arche.Lessons.Sparse.Spark

open Finset Matrix Shared

variable {m n : ℕ}

/-- Condition (a): different `s`-sparse vectors have different measurements. -/
def Determined (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : Prop :=
  ∀ x z, IsSparse s x → IsSparse s z → A *ᵥ x = A *ᵥ z → x = z

/-- Condition (b): the only `2s`-sparse vector in the kernel is zero. -/
def NoSparseKernel (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : Prop :=
  ∀ v, IsSparse (2 * s) v → A *ᵥ v = 0 → v = 0

/-- Condition (c): any at most `2s` columns, taken at different places, are independent. -/
def IndependentColumns (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card ≤ 2 * s → LinearIndependent ℝ fun j : T => fun i => A i j

/-- The difference of two `s`-sparse vectors is `2s`-sparse. -/
lemma sparse_sub {s : ℕ} {x z : Fin n → ℝ} (hx : IsSparse s x) (hz : IsSparse s z) :
    IsSparse (2 * s) (x - z) := by
  have h : supp (x - z) ⊆ supp x ∪ supp z := by
    intro i hi
    rw [mem_union, mem_supp, mem_supp]
    by_contra! h
    exact mem_supp.mp hi (by simp [h.1, h.2])
  have := (card_le_card h).trans (card_union_le _ _)
  unfold IsSparse at *
  omega

/-- Step 1, (b) implies (a). -/
lemma determined {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ} (h : NoSparseKernel A s) :
    Determined A s := fun x z hx hz e =>
  sub_eq_zero.mp (h _ (sparse_sub hx hz) (by rw [mulVec_sub, e, sub_self]))

/-- Step 1, (a) implies (b): divide the support into two halves. -/
lemma noSparseKernel {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ} (h : Determined A s) :
    NoSparseKernel A s := by
  intro v hv hA
  unfold IsSparse at hv
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (min_le_right s (supp v).card)
  let T := supp v \ S
  have hT : T.card ≤ s := by
    have := card_sdiff_add_card_eq_card hS
    change (supp v \ S).card ≤ s
    omega
  have hd : Disjoint S T := disjoint_sdiff
  have hsum : part S v + part T v = v :=
    part_add_part hd (by rw [union_sdiff_of_subset hS])
  have hneg : IsSparse s (-part T v) := by
    have : supp (-part T v) = supp (part T v) := by ext i; simp [mem_supp]
    unfold IsSparse
    rw [this]
    exact isSparse_part hT v
  have e : part S v = -part T v := by
    refine h _ _ (isSparse_part (hc.le.trans (min_le_left _ _)) v) hneg ?_
    rw [mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_add, hsum, hA]
  have hS0 := part_eq_zero hd e
  have hT0 : part T v = 0 := by rw [hS0] at e; exact neg_eq_zero.mp e.symm
  rw [← hsum, hS0, hT0, add_zero]

/-- `Av` is the combination of the columns with the entries of `v`. -/
lemma mulVec_eq_sum (A : Matrix (Fin m) (Fin n) ℝ) {v : Fin n → ℝ} {T : Finset (Fin n)}
    (hv : ∀ j ∉ T, v j = 0) : A *ᵥ v = ∑ j : T, v j • fun i => A i j := by
  rw [Finset.sum_coe_sort T fun j => v j • fun i => A i j]
  funext i
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (subset_univ T) fun j _ hj => by rw [hv j hj, mul_zero]]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- Step 1, (b) and (c) are equivalent: a sparse kernel vector is a relation between columns. -/
lemma kernel_iff_columns (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    NoSparseKernel A s ↔ IndependentColumns A s := by
  constructor
  · intro h T hT
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let v : Fin n → ℝ := fun j => if hj : j ∈ T then g ⟨j, hj⟩ else 0
    have hv : ∀ j ∉ T, v j = 0 := fun j hj => by simp [v, hj]
    have hvg : ∀ j : T, v j = g j := fun j => by simp [v]
    have hs : IsSparse (2 * s) v := by
      refine (card_le_card fun j hj => ?_).trans hT
      by_contra hjT
      exact mem_supp.mp hj (hv j hjT)
    have h0 := h v hs (by rw [mulVec_eq_sum A hv]; simpa only [hvg] using hg)
    intro j
    rw [← hvg, h0]
    rfl
  · intro h v hv hA
    have hz : ∀ j ∉ supp v, v j = 0 := fun j hj => by simpa [mem_supp] using hj
    have := Fintype.linearIndependent_iff.mp (h (supp v) hv) (fun j => v j)
      (by rw [← mulVec_eq_sum A hz, hA])
    funext j
    by_cases hj : j ∈ supp v
    · exact this ⟨j, hj⟩
    · exact hz j hj

/-- Step 2: the first `2s` columns are independent vectors with `m` entries. -/
lemma enough_rows {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ} (h : IndependentColumns A s)
    (hn : 2 * s ≤ n) : 2 * s ≤ m := by
  have hc : (univ.map (Fin.castLEEmb hn)).card = 2 * s := by simp
  have := (h _ hc.le).fintype_card_le_finrank
  rwa [Fintype.card_coe, hc, Module.finrank_fin_fun] at this

/-- Step 3: the first `k` entries of `k` columns of powers form a Vandermonde matrix. -/
lemma powers {s : ℕ} (hm : 2 * s ≤ m) {t : Fin n → ℝ} (ht : Function.Injective t) :
    IndependentColumns (Matrix.of fun (i : Fin m) j => t j ^ (i : ℕ)) s := by
  intro T hT
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let e := T.equivFin.symm
  let V := vandermonde fun p => t (e p)
  have hdet : V.det ≠ 0 := by
    rw [det_vandermonde]
    refine prod_ne_zero_iff.mpr fun p _ => prod_ne_zero_iff.mpr fun q hq => ?_
    rw [sub_ne_zero]
    intro h
    exact (mem_Ioi.mp hq).ne' (e.injective (Subtype.ext (ht h)))
  have h0 : (fun p => g (e p)) ᵥ* V = 0 := by
    funext q
    have hq := congrFun hg ⟨q, by omega⟩
    rw [Finset.sum_apply] at hq
    simp only [Pi.smul_apply, of_apply, smul_eq_mul, Pi.zero_apply] at hq
    refine Eq.trans ?_ hq
    rw [← e.sum_comp]
    rfl
  intro j
  have := congrFun (eq_zero_of_vecMul_eq_zero hdet h0) (e.symm j)
  simpa using this

/-- `ana.sparse.spark.proof`. The three conditions are equivalent; they need `m ≥ 2s` if
`2s ≤ n`; and the matrix of powers of different numbers satisfies them as soon as `2s ≤ m`. -/
theorem spark (s : ℕ) :
    (∀ A : Matrix (Fin m) (Fin n) ℝ,
      (Determined A s ↔ NoSparseKernel A s) ∧ (NoSparseKernel A s ↔ IndependentColumns A s) ∧
      (Determined A s → 2 * s ≤ n → 2 * s ≤ m)) ∧
    (2 * s ≤ m → ∀ t : Fin n → ℝ, Function.Injective t →
      let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => t j ^ (i : ℕ)
      Determined P s ∧ NoSparseKernel P s ∧ IndependentColumns P s) := by
  refine ⟨fun A => ⟨⟨noSparseKernel, determined⟩, kernel_iff_columns A s, fun h hn =>
    enough_rows ((kernel_iff_columns A s).mp (noSparseKernel h)) hn⟩, fun hm t ht => ?_⟩
  have c := powers hm ht
  have b := (kernel_iff_columns _ s).mpr c
  exact ⟨determined b, b, c⟩

end Arche.Lessons.Sparse.Spark
