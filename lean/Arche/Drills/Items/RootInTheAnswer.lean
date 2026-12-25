import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.RootInTheAnswer

/-!
Certificates for the drills of `library/drills/dev.lin.rank.minors.root-in-the-answer.yaml`.

`!![a, b; c, d]` is the matrix with the rows `(a, b)` and `(c, d)`, `A *ᵥ v` is the matrix `A` times the
column `v`, and `A.map Rat.cast` is the rational matrix `A` with its entries read as real or as complex
numbers. A choice of `k` of the `n` rows or columns is an order embedding `Fin k ↪o Fin n`, so
`A.submatrix f g` is the square part where the rows chosen by `f` and the columns chosen by `g` cross.
Rows and columns are counted from `0`.
-/

open Matrix Module

/-! ### The rank found from determinants, and larger fields -/

section General

variable {K : Type*} [Field K] {m n : ℕ}

/-- A matrix of rank at least `k` has `k` independent columns. -/
lemma exists_columns (A : Matrix (Fin m) (Fin n) K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ g : Fin k ↪o Fin n, LinearIndependent K (A.submatrix id g).col := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = A.rank := by
    rw [← finrank_span_range_col, ← hs, finrank_span_eq_card hi]
  obtain ⟨t, ht, htk⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ.image a).card by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hc]
      exact hk)
  let g := t.orderEmbOfFin htk
  have hg (j : Fin k) : ∃ i, a i = g j := by
    have := ht (t.orderEmbOfFin_mem htk j)
    simpa using this
  choose b hb using hg
  have hbi : Function.Injective b := fun i j h => g.injective (by rw [← hb, ← hb, h])
  refine ⟨g, ?_⟩
  have e : (A.submatrix id g).col = (A.col ∘ a) ∘ b := by
    funext j i
    simp [hb]
  rw [e]
  exact hi.comp b hbi

/-- The atom `lin.rank.minors`: a matrix over a field has a square part of size `k` with a determinant
other than `0` exactly if `k` is at most the rank. -/
lemma le_rank_iff (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ (f : Fin k ↪o Fin m) (g : Fin k ↪o Fin n), (A.submatrix f g).det ≠ 0 := by
  constructor
  · intro hk
    obtain ⟨g, hg⟩ := exists_columns A hk
    have hr : (A.submatrix id g)ᵀ.rank = k := by
      rw [LinearIndependent.rank_matrix (M := (A.submatrix id g)ᵀ) hg, Fintype.card_fin]
    obtain ⟨f, hf⟩ := exists_columns (A.submatrix id g)ᵀ hr.ge
    refine ⟨f, g, ?_⟩
    have hu := (Matrix.linearIndependent_row_iff_isUnit (A := A.submatrix f g)).1 hf
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  · rintro ⟨f, g, h⟩
    have := rank_submatrix_le A f g
    rwa [rank_of_det_ne_zero h, Fintype.card_fin] at this

/-- The atom `lin.rank.extension-field`: the rank is the same in a larger field. The determinants of the
square parts are the same numbers. -/
lemma rank_larger {L : Type*} [Field L] (i : K →+* L) (A : Matrix (Fin m) (Fin n) K) :
    (A.map i).rank = A.rank := by
  refine eq_of_forall_le_iff fun k => ?_
  simp only [le_rank_iff, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Ne,
    map_eq_zero]

/-- The columns are independent exactly if the rank is the number of columns. -/
lemma columns_iff (A : Matrix (Fin m) (Fin n) K) : LinearIndependent K A.col ↔ A.rank = n := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    finrank_span_range_col, eq_comm]

/-- `Av = 0` has a solution other than `0` exactly if the rank is not the number of columns. -/
lemma kernel_iff (A : Matrix (Fin m) (Fin n) K) :
    (∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = 0) ↔ A.rank ≠ n := by
  rw [Ne, ← columns_iff, ← mulVec_injective_iff]
  have h := injective_iff_map_eq_zero A.mulVecLin
  simp only [mulVecLin_apply] at h
  rw [show A.mulVec = A.mulVecLin from rfl, h]
  push Not
  exact exists_congr fun x => and_comm

/-- The matrix `A` with the additional column `b` at the end. -/
def withColumn {R : Type*} (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i => Fin.snoc (A i) (b i)

/-- `Av = b` can be solved exactly if the additional column `b` does not change the rank. -/
lemma solvable_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ v : Fin n → K, A *ᵥ v = b) ↔ (withColumn A b).rank = A.rank := by
  have hr : Set.range (withColumn A b).col = insert b (Set.range A.col) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ']
    have h1 (j : Fin n) : (withColumn A b).col j.castSucc = A.col j := by
      funext i; simp [withColumn]
    have h2 : (withColumn A b).col (Fin.last n) = b := by
      funext i; simp [withColumn]
    simp only [h1, h2]
    rw [or_comm, eq_comm (a := b)]
  have hs : (∃ v : Fin n → K, A *ᵥ v = b) ↔ b ∈ Submodule.span K (Set.range A.col) := by
    rw [← range_mulVecLin]
    rfl
  rw [hs, ← finrank_span_range_col, ← finrank_span_range_col, hr]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    have e := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (R := K) (Set.subset_insert b (Set.range A.col))) h.symm
    rw [e]
    exact Submodule.subset_span (Set.mem_insert _ _)

/-- A square matrix with determinant `0` does not have full rank. -/
lemma rank_lt_of_det {A : Matrix (Fin n) (Fin n) K} (h : A.det = 0) : A.rank < n := by
  refine lt_of_le_of_ne A.rank_le_width ((kernel_iff A).1 ?_)
  exact Matrix.exists_mulVec_eq_zero_iff.2 h

/-- A square matrix whose determinant is not `0` has full rank. -/
lemma rank_full {A : Matrix (Fin n) (Fin n) K} (h : A.det ≠ 0) : A.rank = n := by
  rw [rank_of_det_ne_zero h, Fintype.card_fin]

/-- A square matrix of size `n + 1` with determinant `0`, in which some part of size `n` has a determinant
other than `0`, has the rank `n`. -/
lemma rank_one_less {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : A.det = 0)
    (f g : Fin n ↪o Fin (n + 1)) (hp : (A.submatrix f g).det ≠ 0) : A.rank = n :=
  le_antisymm (Nat.lt_succ_iff.1 (rank_lt_of_det h)) ((le_rank_iff A n).2 ⟨f, g, hp⟩)

/-- A matrix with an entry other than `0` has at least the rank `1`. -/
lemma one_le_rank {A : Matrix (Fin m) (Fin n) K} (i : Fin m) (j : Fin n) (hij : A i j ≠ 0) :
    1 ≤ A.rank := by
  by_contra hr
  have h0 : A.rank = 0 := by omega
  have hs : Submodule.span K (Set.range A.col) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, finrank_span_range_col, h0]
  have hc : A.col j ∈ Submodule.span K (Set.range A.col) := Submodule.subset_span ⟨j, rfl⟩
  rw [hs, Submodule.mem_bot] at hc
  exact hij (congrFun hc i)

/-- If each row is a multiple of one row, all parts of size `2` have the determinant `0`. -/
lemma parts_of_multiples {A : Matrix (Fin m) (Fin n) K} (c : Fin m → K) (r : Fin n → K)
    (h : ∀ i j, A i j = c i * r j) (f : Fin 2 ↪o Fin m) (g : Fin 2 ↪o Fin n) :
    (A.submatrix f g).det = 0 := by
  simp only [det_fin_two, submatrix_apply, h]
  ring

/-- If each row is a multiple of one row and some entry is not `0`, the rank is `1`. -/
lemma rank_of_multiples {A : Matrix (Fin m) (Fin n) K} (c : Fin m → K) (r : Fin n → K)
    (h : ∀ i j, A i j = c i * r j) (i : Fin m) (j : Fin n) (hij : A i j ≠ 0) : A.rank = 1 := by
  apply le_antisymm
  · by_contra hr
    obtain ⟨f, g, hp⟩ := (le_rank_iff A 2).1 (by omega)
    exact hp (parts_of_multiples c r h f g)
  · exact one_le_rank i j hij

end General

/-! ### A larger field -/

/-- The rank of a rational matrix is the same over the real numbers. -/
lemma rank_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (A.map Rat.cast : Matrix (Fin m) (Fin n) ℝ).rank = A.rank :=
  rank_larger (Rat.castHom ℝ) A

/-- The rank of a rational matrix is the same over the complex numbers. -/
lemma rank_complex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (A.map Rat.cast : Matrix (Fin m) (Fin n) ℂ).rank = A.rank :=
  rank_larger (Rat.castHom ℂ) A

/-- Drill `dev.lin.rank.minors.root-in-the-answer/which-carry-over`. For all rational matrices `A` and
columns `b` of every size: a complex solution `v ≠ 0` of `Av = 0` gives a rational one; a real solution of
`Av = b` gives a rational one; columns independent over the rational numbers are independent over the real
ones. The third and the fifth conclusion are false; the fifth already for equations given by a polynomial.
The other parts are the explanation: the rank is the same over the three fields; the three questions are
answered by ranks, over every field; `(π, π)` solves `x - y = 0` and `π` is not rational; `x² = 2` has a
real solution and no rational one. -/
theorem which_carry_over :
    ((∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ),
        (∃ v : Fin n → ℂ, v ≠ 0 ∧ A.map Rat.cast *ᵥ v = 0) → ∃ w : Fin n → ℚ, w ≠ 0 ∧ A *ᵥ w = 0) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        (∃ v : Fin n → ℝ, A.map Rat.cast *ᵥ v = fun i => (b i : ℝ)) → ∃ w : Fin n → ℚ, A *ᵥ w = b) ∧
      (¬ ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℝ), A.map Rat.cast *ᵥ v = 0 →
        ∃ w : Fin n → ℚ, v = fun j => (w j : ℝ)) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ), LinearIndependent ℚ A.col →
        LinearIndependent ℝ (A.map Rat.cast : Matrix (Fin m) (Fin n) ℝ).col) ∧
      ¬ ∀ p : Polynomial ℚ, (∃ x : ℝ, p.aeval x = 0) → ∃ q : ℚ, p.eval q = 0) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ),
      (A.map Rat.cast : Matrix (Fin m) (Fin n) ℝ).rank = A.rank ∧
      (A.map Rat.cast : Matrix (Fin m) (Fin n) ℂ).rank = A.rank) ∧
    (∀ {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
      ((∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = 0) ↔ A.rank ≠ n) ∧
      (∀ b : Fin m → K, (∃ v : Fin n → K, A *ᵥ v = b) ↔ (withColumn A b).rank = A.rank) ∧
      (LinearIndependent K A.col ↔ A.rank = n)) ∧
    ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℚ).map Rat.cast *ᵥ ![Real.pi, Real.pi] = 0 ∧
      Irrational Real.pi) ∧
    ((∃ x : ℝ, x ^ 2 = 2) ∧ ¬ ∃ q : ℚ, q ^ 2 = 2) := by
  have hpi : (!![1, -1] : Matrix (Fin 1) (Fin 2) ℚ).map Rat.cast *ᵥ ![Real.pi, Real.pi] = 0 := by
    ext i
    fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hx : ∃ x : ℝ, x ^ 2 = 2 := ⟨√2, Real.sq_sqrt (by norm_num)⟩
  have hq : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
    rintro ⟨q, h⟩
    have h' : ((|q| : ℚ) : ℝ) = √2 := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      rw [← sq_abs, sq] at h
      exact_mod_cast h.symm
    exact irrational_sqrt_two ⟨|q|, h'⟩
  refine ⟨⟨fun A h => ?_, fun A b h => ?_, fun h => ?_, fun A h => ?_, fun h => ?_⟩,
    fun A => ⟨rank_real A, rank_complex A⟩,
    fun A => ⟨kernel_iff A, solvable_iff A, columns_iff A⟩, ⟨hpi, irrational_pi⟩, hx, hq⟩
  · rw [kernel_iff, rank_complex] at h
    exact (kernel_iff A).2 h
  · rw [solvable_iff, rank_real] at h
    rw [solvable_iff, ← h, ← rank_real]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [withColumn]
  · obtain ⟨w, hw⟩ := h _ _ hpi
    exact irrational_pi ⟨w 0, (congrFun hw 0).symm⟩
  · rw [columns_iff] at h ⊢
    rw [rank_real, h]
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨q, h'⟩ := h (.X ^ 2 - .C 2) ⟨x, by simp [hx]⟩
    exact hq ⟨q, by simpa [sub_eq_zero] using h'⟩

/-- The matrix with the rows `(1, 1, 0)`, `(0, 1, 1)` and `(1, 0, 1)`, over any ring. -/
def zerosAndOnes (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R := !![1, 1, 0; 0, 1, 1; 1, 0, 1]

/-- Its determinant is `2` in every commutative ring. -/
lemma det_zerosAndOnes {R : Type*} [CommRing R] : (zerosAndOnes R).det = 2 := by
  rw [zerosAndOnes, det_fin_three]
  simp
  norm_num

/-- Drill `dev.lin.rank.minors.root-in-the-answer/another-arithmetic`. The rank is `3` over the rational
and over the real numbers, and `2` over the field with two elements. The other parts are the explanation:
the determinant is `2` in every commutative ring; it is not `0` in the first two fields and `0` in the
third; there the sum of the rows is `0` and the first two rows are independent; there `1 + 1 = 0`, and
that field is not contained in the real numbers. -/
theorem another_arithmetic :
    ((zerosAndOnes ℚ).rank = 3 ∧ (zerosAndOnes ℝ).rank = 3 ∧ (zerosAndOnes (ZMod 2)).rank = 2) ∧
    (∀ {R : Type*} [CommRing R], (zerosAndOnes R).det = 2) ∧
    ((2 : ℚ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (2 : ZMod 2) = 0) ∧
    (∑ i, (zerosAndOnes (ZMod 2)).row i = 0 ∧
      LinearIndependent (ZMod 2) ![(zerosAndOnes (ZMod 2)).row 0, (zerosAndOnes (ZMod 2)).row 1]) ∧
    ((1 + 1 : ZMod 2) = 0 ∧ IsEmpty (ZMod 2 →+* ℝ)) := by
  refine ⟨⟨rank_full ?_, rank_full ?_, ?_⟩, det_zerosAndOnes, ⟨by norm_num, by norm_num, by decide⟩,
    ⟨by decide, ?_⟩, by decide, ⟨fun i => ?_⟩⟩
  · rw [det_zerosAndOnes]; norm_num
  · rw [det_zerosAndOnes]; norm_num
  · refine rank_one_less (by rw [det_zerosAndOnes]; decide) (Fin.castLEOrderEmb (by norm_num))
      (Fin.castLEOrderEmb (by norm_num)) ?_
    rw [det_fin_two]
    decide
  · rw [LinearIndependent.pair_iff]
    decide
  · have h := congrArg i (show (1 + 1 : ZMod 2) = 0 by decide)
    rw [map_add, map_one, map_zero] at h
    norm_num at h

/-! ### Square parts -/

/-- The first two of three. -/
def firstTwo : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by norm_num)

/-- The first and the third of three. -/
def firstAndThird : Fin 2 ↪o Fin 3 := Fin.succAboveOrderEmb 1

/-- Drill `dev.lin.rank.minors.root-in-the-answer/rank-from-parts`. The ranks are `2`, `1` and `2`. The
other parts are the explanation. First matrix: the last row is the sum of the other two, and the part from
the first two rows and columns has the determinant `-3`. Second: the rows are multiples of `(1, 2, 3)`, and
every part of size `2` has the determinant `0`. Third: the second column is twice the first, and the
columns `1` and `3` give the determinant `3 - 8 = -5`. -/
theorem rank_from_parts :
    ((!![1, 2, 3; 4, 5, 6; 5, 7, 9] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 ∧
      (!![1, 2, 3; 2, 4, 6; 5, 10, 15] : Matrix (Fin 3) (Fin 3) ℝ).rank = 1 ∧
      (!![1, 2, 4; 2, 4, 3] : Matrix (Fin 2) (Fin 3) ℝ).rank = 2) ∧
    ((![5, 7, 9] : Fin 3 → ℝ) = ![1, 2, 3] + ![4, 5, 6] ∧
      ((!![1, 2, 3; 4, 5, 6; 5, 7, 9] : Matrix (Fin 3) (Fin 3) ℝ).submatrix firstTwo firstTwo).det
        = -3) ∧
    ((![2, 4, 6] : Fin 3 → ℝ) = (2 : ℝ) • ![1, 2, 3] ∧ (![5, 10, 15] : Fin 3 → ℝ) = (5 : ℝ) • ![1, 2, 3] ∧
      ∀ f g : Fin 2 ↪o Fin 3,
        ((!![1, 2, 3; 2, 4, 6; 5, 10, 15] : Matrix (Fin 3) (Fin 3) ℝ).submatrix f g).det = 0) ∧
    ((![2, 4] : Fin 2 → ℝ) = (2 : ℝ) • ![1, 2] ∧
      ((!![1, 2, 4; 2, 4, 3] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id firstAndThird).det = 3 - 8 ∧
      (3 - 8 : ℝ) = -5) := by
  have h1 : ((!![1, 2, 3; 4, 5, 6; 5, 7, 9] : Matrix (Fin 3) (Fin 3) ℝ).submatrix
      firstTwo firstTwo).det = -3 := by
    rw [det_fin_two]
    simp [firstTwo]
    norm_num
  have h2 : ∀ i j, (!![1, 2, 3; 2, 4, 6; 5, 10, 15] : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (![1, 2, 5] : Fin 3 → ℝ) i * (![1, 2, 3] : Fin 3 → ℝ) j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h3 : ((!![1, 2, 4; 2, 4, 3] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id firstAndThird).det
      = 3 - 8 := by
    rw [det_fin_two]
    simp [firstAndThird, Fin.succAbove]
    norm_num
  refine ⟨⟨rank_one_less ?_ firstTwo firstTwo (by rw [h1]; norm_num),
    rank_of_multiples _ _ h2 0 0 (by norm_num), le_antisymm (rank_le_height _) ?_⟩, ⟨?_, h1⟩,
    ⟨?_, ?_, parts_of_multiples _ _ h2⟩, ?_, h3, by norm_num⟩
  · rw [det_fin_three]
    simp
    norm_num
  · exact (le_rank_iff _ 2).2 ⟨RelEmbedding.refl _, firstAndThird, by
      change ((!![1, 2, 4; 2, 4, 3] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id firstAndThird).det ≠ 0
      rw [h3]; norm_num⟩
  all_goals
    ext i
    fin_cases i <;> norm_num

/-- The matrix with `4` rows and `5` columns that has `1` at the first `r` places of the diagonal and `0`
everywhere else. -/
def onesThenZeros (r : ℕ) : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- `onesThenZeros r` has the rank `r`, for `r` at most `4`. -/
lemma rank_onesThenZeros {r : ℕ} (hr : r ≤ 4) : (onesThenZeros r).rank = r := by
  apply le_antisymm
  · have e : onesThenZeros r = (Matrix.of fun (i : Fin 4) (l : Fin r) => if i.val = l.val then (1 : ℝ) else 0) *
        (Matrix.of fun (l : Fin r) (j : Fin 5) => if l.val = j.val then (1 : ℝ) else 0) := by
      ext i j
      simp only [onesThenZeros, of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
      by_cases h : i.val = j.val ∧ i.val < r
      · rw [ite_eq_left h, Finset.sum_eq_single ⟨i.val, h.2⟩]
        · simp [h.1]
        · intro l _ hl
          have : i.val ≠ l.val := fun e => hl (Fin.ext e.symm)
          simp [this]
        · simp
      · rw [ite_eq_right h, Finset.sum_eq_zero]
        intro l _
        have := l.isLt
        split_ifs <;> first | rfl | omega
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · refine (le_rank_iff _ r).2 ⟨Fin.castLEOrderEmb hr, Fin.castLEOrderEmb (by omega), ?_⟩
    have e : (onesThenZeros r).submatrix (Fin.castLEOrderEmb hr)
        (Fin.castLEOrderEmb (show r ≤ 5 by omega)) = 1 := by
      ext i j
      simp [onesThenZeros, Matrix.one_apply, Fin.ext_iff]
    rw [e, det_one]
    exact one_ne_zero

/-- A matrix with `4` rows and `5` columns that has a column of zeros has a part of size `3` with the
determinant `0`. -/
lemma part_of_zero_column (A : Matrix (Fin 4) (Fin 5) ℝ) (j : Fin 5) (h : ∀ i, A i j = 0) :
    ∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5), (A.submatrix f g).det = 0 := by
  obtain ⟨t, hj, ht⟩ : ∃ t : Finset (Fin 5), j ∈ t ∧ t.card = 3 := by
    clear h; revert j; decide
  refine ⟨Fin.castLEOrderEmb (by norm_num), t.orderEmbOfFin ht, ?_⟩
  obtain ⟨l, hl⟩ : j ∈ Set.range (t.orderEmbOfFin ht) := by simpa using hj
  exact det_eq_zero_of_column_eq_zero l fun i => by simp [hl, h]

/-- Drill `dev.lin.rank.minors.root-in-the-answer/what-parts-tell`. For real matrices with `4` rows and `5`
columns the first, the third and the fifth conclusion hold for every matrix, the second and the fourth do
not. The other parts are the explanation: for every `k`, the rank is at least `k` exactly if some part of
size `k` has a determinant other than `0`; one part of size `3` with the determinant `0` says nothing about
the rank, since each rank from `0` to `4` occurs with such a part; a column of zeros always gives such a
part, and there is a matrix of rank `3` with a column of zeros. -/
theorem what_parts_tell :
    ((∀ A : Matrix (Fin 4) (Fin 5) ℝ, (∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5),
        (A.submatrix f g).det ≠ 0) → 3 ≤ A.rank) ∧
      (¬ ∀ A : Matrix (Fin 4) (Fin 5) ℝ, (∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5),
        (A.submatrix f g).det = 0) → A.rank < 3) ∧
      (∀ A : Matrix (Fin 4) (Fin 5) ℝ, (∀ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5),
        (A.submatrix f g).det = 0) →
          ∀ (f : Fin 4 ↪o Fin 4) (g : Fin 4 ↪o Fin 5), (A.submatrix f g).det = 0) ∧
      (¬ ∀ A : Matrix (Fin 4) (Fin 5) ℝ, A.rank = 3 →
        ¬ ∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5), (A.submatrix f g).det = 0) ∧
      ∀ A : Matrix (Fin 4) (Fin 5) ℝ, (∀ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5),
        (A.submatrix f g).det = 0) → A.rank ≤ 2) ∧
    (∀ (A : Matrix (Fin 4) (Fin 5) ℝ) (k : ℕ),
      k ≤ A.rank ↔ ∃ (f : Fin k ↪o Fin 4) (g : Fin k ↪o Fin 5), (A.submatrix f g).det ≠ 0) ∧
    (∀ r ≤ 4, ∃ A : Matrix (Fin 4) (Fin 5) ℝ, A.rank = r ∧
      ∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5), (A.submatrix f g).det = 0) ∧
    (∀ (A : Matrix (Fin 4) (Fin 5) ℝ) (j : Fin 5), (∀ i, A i j = 0) →
      ∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5), (A.submatrix f g).det = 0) ∧
    ∃ A : Matrix (Fin 4) (Fin 5) ℝ, A.rank = 3 ∧ ∃ j, ∀ i, A i j = 0 := by
  have small (A : Matrix (Fin 4) (Fin 5) ℝ) (h : ∀ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5),
      (A.submatrix f g).det = 0) : A.rank ≤ 2 := by
    by_contra hr
    obtain ⟨f, g, hp⟩ := (le_rank_iff A 3).1 (by omega)
    exact hp (h f g)
  have zero (r : ℕ) (i : Fin 4) : onesThenZeros r i 4 = 0 := by
    have := i.isLt
    simp only [onesThenZeros, of_apply]
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    change i.val = 4 at h
    omega
  have any (r : ℕ) (hr : r ≤ 4) : ∃ A : Matrix (Fin 4) (Fin 5) ℝ, A.rank = r ∧
      ∃ (f : Fin 3 ↪o Fin 4) (g : Fin 3 ↪o Fin 5), (A.submatrix f g).det = 0 :=
    ⟨_, rank_onesThenZeros hr, part_of_zero_column _ 4 (zero r)⟩
  obtain ⟨B, hB, hp⟩ := any 3 (by norm_num)
  refine ⟨⟨fun A => (le_rank_iff A 3).2, fun h => ?_, fun A h f g => ?_, fun h => h B hB hp, small⟩,
    le_rank_iff, any, part_of_zero_column, _, rank_onesThenZeros (by norm_num), 4, zero 3⟩
  · have := h B hp
    omega
  · by_contra hne
    have h4 := (le_rank_iff A 4).2 ⟨f, g, hne⟩
    have := small A h
    omega

/-! ### When the rank changes -/

/-- The real matrix with the rows `(1, t, t)`, `(t, 1, t)` and `(t, t, 1)`. -/
def family (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, t, t; t, 1, t; t, t, 1]

/-- Drill `dev.lin.rank.minors.root-in-the-answer/ranks-of-a-family`. The ranks for `t = 2`, `t = 1` and
`t = -1/2` are `3`, `1` and `2`. The other parts are the question and the explanation: the determinant is
`(1 - t)²(1 + 2t)` for every `t`; it is `5` for `t = 2`; for `t = 1` all rows are equal; for `t = -1/2` it
is `0`, and the part from the first two rows and columns has the determinant `1 - 1/4 = 3/4`. And the rank
is smaller than `3` only for `t = 1` and `t = -1/2`. -/
theorem ranks_of_a_family :
    ((family 2).rank = 3 ∧ (family 1).rank = 1 ∧ (family (-1 / 2)).rank = 2) ∧
    (∀ t, (family t).det = (1 - t) ^ 2 * (1 + 2 * t)) ∧
    ((family 2).det = 5 ∧ (∀ i j, (family 1).row i = (family 1).row j) ∧ (family (-1 / 2)).det = 0 ∧
      ((family (-1 / 2)).submatrix firstTwo firstTwo).det = 1 - 1 / 4 ∧ (1 - 1 / 4 : ℝ) = 3 / 4) ∧
    ∀ t, (family t).rank < 3 ↔ t = 1 ∨ t = -1 / 2 := by
  have hd (t : ℝ) : (family t).det = (1 - t) ^ 2 * (1 + 2 * t) := by
    rw [family, det_fin_three]
    simp
    ring
  have h1 (i j : Fin 3) : family 1 i j = 1 := by
    fin_cases i <;> fin_cases j <;> rfl
  have hp : ((family (-1 / 2)).submatrix firstTwo firstTwo).det = 1 - 1 / 4 := by
    rw [det_fin_two]
    simp [firstTwo, family]
    norm_num
  refine ⟨⟨rank_full (by rw [hd]; norm_num),
    rank_of_multiples (fun _ => 1) (fun _ => 1) (fun i j => by rw [h1, one_mul]) 0 0
      (by rw [h1]; exact one_ne_zero),
    rank_one_less (by rw [hd]; norm_num) firstTwo firstTwo (by rw [hp]; norm_num)⟩, hd,
    ⟨by rw [hd]; norm_num, fun i j => funext fun l => by simp [h1], by rw [hd]; norm_num, hp,
      by norm_num⟩, fun t => ?_⟩
  have : (family t).rank < 3 ↔ (family t).det = 0 :=
    ⟨fun h => by_contra fun hne => h.ne (rank_full hne), rank_lt_of_det⟩
  rw [this, hd, mul_eq_zero, sq_eq_zero_iff]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- The true matrix `A` can have been measured as `M`: each entry differs by at most `0.01`. -/
def MeasuredAs (M A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∀ i j, |M i j - A i j| ≤ 0.01

/-- The ranks that the true matrix can have if `M` was measured. -/
def possibleRanks (M : Matrix (Fin 2) (Fin 2) ℝ) : Set ℕ := {r | ∃ A, MeasuredAs M A ∧ A.rank = r}

/-- Drill `dev.lin.rank.minors.root-in-the-answer/measured-matrix`. If the matrix with the rows `(1, 2)` and
`(2, 4)` was measured, the smallest possible rank is `1` and the largest is `2`; if the one with the rows
`(1, 2)` and `(3, 4)` was measured, the smallest is `2`, and it is the only one. The other parts are the
explanation: the first measured matrix has the rank `1` and may be the true one; with `4.01` in place of
`4` the determinant is `0.01` and the rank is `2`; the true entries are not `0`; the second measured
determinant is `-2`, and the true one differs from it by at most `0.01 (1 + 2 + 3 + 4) + 2 · 0.0001`, so it
is not `0`. -/
theorem measured_matrix :
    (IsLeast (possibleRanks !![1, 2; 2, 4]) 1 ∧ IsGreatest (possibleRanks !![1, 2; 2, 4]) 2 ∧
      IsLeast (possibleRanks !![1, 2; 3, 4]) 2 ∧ possibleRanks !![1, 2; 3, 4] = {2}) ∧
    ((!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 ∧ MeasuredAs !![1, 2; 2, 4] !![1, 2; 2, 4]) ∧
    (MeasuredAs !![1, 2; 2, 4] !![1, 2; 2, 4.01] ∧
      (!![1, 2; 2, 4.01] : Matrix (Fin 2) (Fin 2) ℝ).det = 0.01 ∧
      (!![1, 2; 2, 4.01] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2) ∧
    (∀ A, MeasuredAs !![1, 2; 2, 4] A → ∀ i j, A i j ≠ 0) ∧
    (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).det = -2 ∧
    ∀ A, MeasuredAs !![1, 2; 3, 4] A →
      |A.det - (-2)| ≤ 0.01 * (1 + 2 + 3 + 4) + 2 * 0.0001 ∧ A.det ≠ 0 := by
  have r1 : (!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 :=
    rank_of_multiples ![1, 2] ![1, 2] (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) 0 0
      (by norm_num)
  have m1 : MeasuredAs !![1, 2; 2, 4] !![1, 2; 2, 4] := fun i j => by norm_num
  have m2 : MeasuredAs !![1, 2; 2, 4] !![1, 2; 2, 4.01] := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [abs_le]
  have d2 : (!![1, 2; 2, 4.01] : Matrix (Fin 2) (Fin 2) ℝ).det = 0.01 := by
    rw [det_fin_two_of]; norm_num
  have r2 : (!![1, 2; 2, 4.01] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 :=
    rank_full (by rw [d2]; norm_num)
  have ne (A : Matrix (Fin 2) (Fin 2) ℝ) (h : MeasuredAs !![1, 2; 2, 4] A) (i j : Fin 2) :
      A i j ≠ 0 := by
    intro h0
    have := h i j
    rw [h0] at this
    fin_cases i <;> fin_cases j <;> norm_num at this
  have near (A : Matrix (Fin 2) (Fin 2) ℝ) (h : MeasuredAs !![1, 2; 3, 4] A) :
      |A.det - (-2)| ≤ 0.01 * (1 + 2 + 3 + 4) + 2 * 0.0001 := by
    have h00 := abs_le.1 (h 0 0)
    have h01 := abs_le.1 (h 0 1)
    have h10 := abs_le.1 (h 1 0)
    have h11 := abs_le.1 (h 1 1)
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h00 h01 h10 h11
    rw [det_fin_two, abs_le]
    constructor <;> nlinarith
  have nz (A : Matrix (Fin 2) (Fin 2) ℝ) (h : MeasuredAs !![1, 2; 3, 4] A) : A.det ≠ 0 := by
    intro h0
    have := near A h
    rw [h0] at this
    norm_num at this
  have only : possibleRanks !![1, 2; 3, 4] = {2} := by
    ext r
    constructor
    · rintro ⟨A, h, rfl⟩
      exact rank_full (nz A h)
    · rintro rfl
      exact ⟨!![1, 2; 3, 4], fun i j => by norm_num, rank_full (nz _ fun i j => by norm_num)⟩
  refine ⟨⟨⟨⟨_, m1, r1⟩, ?_⟩, ⟨⟨_, m2, r2⟩, ?_⟩, only ▸ isLeast_singleton, only⟩, ⟨r1, m1⟩,
    ⟨m2, d2, r2⟩, ne, by rw [det_fin_two_of]; norm_num, fun A h => ⟨near A h, nz A h⟩⟩
  · rintro _ ⟨A, h, rfl⟩
    exact one_le_rank 0 0 (ne A h 0 0)
  · rintro _ ⟨A, -, rfl⟩
    exact A.rank_le_width

end Arche.Drills.Items.RootInTheAnswer
