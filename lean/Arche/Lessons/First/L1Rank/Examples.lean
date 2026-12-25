import Arche.Lessons.Rank.Factorisation
import Arche.Lessons.Rank.Products

/-!
# Tables of sums, and the ranks of powers

The rank is Mathlib's `Matrix.rank`. The indices `1, …, n` of the prose are `i + 1` for `i : Fin n`.
-/

namespace Arche.Lessons.First.L1Rank.Examples

open Matrix Module

universe u

/-! ### Tables of sums -/

/-- A factorisation of width `k` bounds the rank, as `lin.rank.factorisation` says. -/
lemma rank_le_iff {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    A.rank ≤ k ↔ ∃ (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin n) K), A = B * C := by
  rw [Rank.Factorisation.factorisation, Rank.Factorisation.dim, finrank_range_mulVecLin]

/-- The first three rows and columns of the table of the squares have independent columns, by the
elimination in the prose. -/
lemma three_columns {x y z : ℚ} (h₁ : 4 * x + 9 * y + 16 * z = 0)
    (h₂ : 9 * x + 16 * y + 25 * z = 0) (h₃ : 16 * x + 25 * y + 36 * z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have d₁ : 5 * x + 7 * y + 9 * z = 0 := by linear_combination h₂ - h₁
  have d₂ : 7 * x + 9 * y + 11 * z = 0 := by linear_combination h₃ - h₂
  have d : 2 * x + 2 * y + 2 * z = 0 := by linear_combination d₂ - d₁
  have ex : x = -y - z := by linear_combination d / 2
  have e : 2 * y + 4 * z = 0 := by rw [ex] at d₁; linear_combination d₁
  have ey : y = -2 * z := by linear_combination e / 2
  have ex' : x = z := by rw [ex, ey]; ring
  have ez : 2 * z = 0 := by rw [ex', ey] at h₁; linear_combination h₁
  have hz : z = 0 := by linarith
  exact ⟨by rw [ex', hz], by rw [ey, hz]; ring, hz⟩

/-- Certifies `lin.factor.eg-tables`. For `n ≥ 3` and rational entries: the table of the products
is a column times a row and has rank `1`; the table of the sums is the product of the two matrices
of the prose and has rank `2`; the table of the squares of the sums is such a product of width `3`
and has rank `3`. For every table over a field, rank at most `k` means that the table is a sum of
`k` products of a function of `i` and a function of `j`. -/
theorem tables :
    (∀ n : ℕ, 3 ≤ n →
      (
        let P : Matrix (Fin n) (Fin n) ℚ := of fun i j => ((i : ℚ) + 1) * ((j : ℚ) + 1)
        P = vecMulVec (fun i : Fin n => (i : ℚ) + 1) (fun j : Fin n => (j : ℚ) + 1) ∧
          P.rank = 1) ∧
      (
        let S : Matrix (Fin n) (Fin n) ℚ := of fun i j => ((i : ℚ) + 1) + ((j : ℚ) + 1)
        S = (of fun i : Fin n => ![(i : ℚ) + 1, 1]) *
            (of ![fun _ => 1, fun j => (j : ℚ) + 1] : Matrix (Fin 2) (Fin n) ℚ) ∧
          S.rank = 2) ∧
      (
        let Q : Matrix (Fin n) (Fin n) ℚ := of fun i j => (((i : ℚ) + 1) + ((j : ℚ) + 1)) ^ 2
        Q = (of fun i : Fin n => ![((i : ℚ) + 1) ^ 2, 2 * ((i : ℚ) + 1), 1]) *
            (of ![fun _ => 1, fun j => (j : ℚ) + 1, fun j => ((j : ℚ) + 1) ^ 2] :
              Matrix (Fin 3) (Fin n) ℚ) ∧
          (∀ e : Fin 3 → Fin n, (∀ i, (e i : ℕ) = i) →
            Q.submatrix e e = !![4, 9, 16; 9, 16, 25; 16, 25, 36]) ∧
          Q.rank = 3)) ∧
    (∀ (K : Type u) [Field K] (m n k : ℕ) (A : Matrix (Fin m) (Fin n) K),
      A.rank ≤ k ↔ ∃ (f : Fin k → Fin m → K) (g : Fin k → Fin n → K),
        ∀ i j, A i j = ∑ t, f t i * g t j) := by
  refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Products
    intro P
    have hP : P = vecMulVec (fun i : Fin n => (i : ℚ) + 1) (fun j : Fin n => (j : ℚ) + 1) := rfl
    refine ⟨hP, le_antisymm (hP ▸ rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.mpr fun h => ?_)⟩
    have h0 : P = 0 := by
      obtain ⟨B, C, e⟩ := (rank_le_iff P 0).mp h.le
      rw [e]
      exact Rank.Factorisation.emptyProduct B C
    have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [P] at this
  · -- Sums
    intro S
    have hS : S = (of fun i : Fin n => ![(i : ℚ) + 1, 1]) *
        (of ![fun _ => 1, fun j => (j : ℚ) + 1] : Matrix (Fin 2) (Fin n) ℚ) := by
      ext i j
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨hS, le_antisymm ((rank_le_iff S 2).mpr ⟨_, _, hS⟩) ?_⟩
    -- The first two rows are independent.
    let e : Fin 2 → Fin n := Fin.castLE (by omega)
    have ind : LinearIndependent ℚ (S.submatrix e id).row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have c₀ := congrFun ha ⟨0, by omega⟩
      have c₁ := congrFun ha ⟨1, by omega⟩
      simp [S, e, Fin.sum_univ_two, Matrix.row] at c₀ c₁
      have a₀ : a 0 = 0 := by linarith
      have a₁ : a 1 = 0 := by linarith
      intro i
      fin_cases i
      · exact a₀
      · exact a₁
    have r : (S.submatrix e id).rank = 2 := by rw [ind.rank_matrix, Fintype.card_fin]
    exact r ▸ rank_submatrix_le S e id
  · -- Squares of sums
    intro Q
    have hQ : Q = (of fun i : Fin n => ![((i : ℚ) + 1) ^ 2, 2 * ((i : ℚ) + 1), 1]) *
        (of ![fun _ => 1, fun j => (j : ℚ) + 1, fun j => ((j : ℚ) + 1) ^ 2] :
              Matrix (Fin 3) (Fin n) ℚ) := by
      ext i j
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have corner : ∀ e : Fin 3 → Fin n, (∀ i, (e i : ℕ) = i) →
        Q.submatrix e e = !![4, 9, 16; 9, 16, 25; 16, 25, 36] := by
      intro e he
      ext i j
      simp only [Q, submatrix_apply, of_apply, he]
      fin_cases i <;> fin_cases j <;> norm_num
    refine ⟨hQ, corner, le_antisymm ((rank_le_iff Q 3).mpr ⟨_, _, hQ⟩) ?_⟩
    let e : Fin 3 → Fin n := Fin.castLE hn
    have ind : LinearIndependent ℚ (Q.submatrix e e).col := by
      rw [corner e fun i => rfl, Fintype.linearIndependent_iff]
      intro a ha
      have c₀ := congrFun ha 0
      have c₁ := congrFun ha 1
      have c₂ := congrFun ha 2
      simp [Fin.sum_univ_three, Matrix.col] at c₀ c₁ c₂
      obtain ⟨h₀, h₁, h₂⟩ := three_columns (x := a 0) (y := a 1) (z := a 2)
        (by linarith) (by linarith) (by linarith)
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    have r : (Q.submatrix e e).rank = 3 := by
      rw [← rank_transpose]
      have := LinearIndependent.rank_matrix (M := (Q.submatrix e e)ᵀ) ind
      rw [this, Fintype.card_fin]
    exact r ▸ rank_submatrix_le Q e e
  · -- What the rank says
    intro K _ m n k A
    rw [rank_le_iff]
    constructor
    · rintro ⟨B, C, rfl⟩
      exact ⟨fun t i => B i t, C, fun i j => Matrix.mul_apply⟩
    · rintro ⟨f, g, h⟩
      exact ⟨of fun i t => f t i, of g, by ext i j; rw [h, Matrix.mul_apply]; rfl⟩

/-! ### The ranks of powers -/

section Powers

variable {K : Type*} [Field K] {n : ℕ}

/-- Step 1. A further factor does not raise the rank, and Frobenius's inequality for `A · Aᵏ · A`
compares two consecutive drops. -/
lemma drops (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (A ^ (k + 2)).rank ≤ (A ^ (k + 1)).rank ∧
    (A ^ (k + 1)).rank + (A ^ (k + 1)).rank ≤ (A ^ k).rank + (A ^ (k + 2)).rank := by
  constructor
  · rw [pow_succ A (k + 1)]
    exact ((Rank.Products.product _ _).1).trans (min_le_left _ _)
  · have h := Rank.Products.frobenius A (A ^ k) A
    rwa [← pow_succ', ← pow_succ, ← pow_succ] at h

/-- Step 2, the first claim: after a drop `0` all drops are `0`. -/
lemma stable (A : Matrix (Fin n) (Fin n) K) {k : ℕ} (h : (A ^ k).rank = (A ^ (k + 1)).rank)
    {l : ℕ} (hl : k ≤ l) : (A ^ k).rank = (A ^ l).rank := by
  have zero : ∀ d, (A ^ (k + d)).rank = (A ^ (k + d + 1)).rank := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih =>
      have := drops A (k + d)
      change (A ^ (k + d + 1)).rank = (A ^ (k + d + 2)).rank
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction d with
  | zero => rfl
  | succ d ih => exact (ih (by omega)).trans (zero d)

/-- Step 2, the second claim: otherwise the drops `r₀ - r₁, …, rₙ - rₙ₊₁` would all be at least
`1`. -/
lemma last (A : Matrix (Fin n) (Fin n) K) : (A ^ n).rank = (A ^ (n + 1)).rank := by
  by_contra ne
  have drop : ∀ k ≤ n, (A ^ (k + 1)).rank + 1 ≤ (A ^ k).rank := by
    intro k hk
    have hne : (A ^ k).rank ≠ (A ^ (k + 1)).rank := fun h =>
      ne ((stable A h hk).symm.trans (stable A h (by omega)))
    have le : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
      rw [pow_succ]
      exact ((Rank.Products.product _ _).1).trans (min_le_left _ _)
    omega
  have total : ∀ k ≤ n + 1, (A ^ k).rank + k ≤ n := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := drop k (by omega)
      omega
  have := total (n + 1) le_rfl
  omega

/-- The matrix of Step 3, with `e₁ ↦ e₂ ↦ e₃ ↦ 0` and `e₄ ↦ e₅ ↦ 0`. -/
abbrev chains (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 1, 0]

/-- The `i`-th standard vector. -/
abbrev e (K : Type*) [Field K] (i : Fin 5) : Fin 5 → K := Pi.single i 1

lemma chains_mulVec (x : Fin 5 → K) : chains K *ᵥ x = ![0, x 0, x 1, 0, x 3] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

lemma chains_sq_mulVec (x : Fin 5 → K) : chains K ^ 2 *ᵥ x = ![0, 0, x 0, 0, 0] := by
  rw [pow_two, ← mulVec_mulVec, chains_mulVec, chains_mulVec]
  ext i
  fin_cases i <;> rfl

lemma chains_cube : chains K ^ 3 = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [pow_succ', ← mulVec_mulVec, chains_sq_mulVec, chains_mulVec, zero_mulVec]
  ext j
  fin_cases j <;> rfl

/-- The span of different standard vectors has their number as its dimension. -/
lemma finrank_span_e {k : ℕ} (f : Fin k → Fin 5) (hf : Function.Injective f) :
    finrank K (Submodule.span K (Set.range fun i => e K (f i))) = k := by
  have h := (Pi.basisFun K (Fin 5)).linearIndependent.comp f hf
  have h' : LinearIndependent K fun i => e K (f i) := by
    convert h using 2 with i
    simp
  rw [finrank_span_eq_card h', Fintype.card_fin]

/-- Step 3: the images of `A`, `A²` and `A³` for the matrix with the two chains. -/
lemma images :
    LinearMap.range (chains K).mulVecLin =
      Submodule.span K (Set.range fun i => e K (![1, 2, 4] i)) ∧
    LinearMap.range (chains K ^ 2).mulVecLin =
      Submodule.span K (Set.range fun i => e K (![2] i)) ∧
    LinearMap.range (chains K ^ 3).mulVecLin = ⊥ := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, by rw [chains_cube, mulVecLin_zero, LinearMap.range_zero]⟩
  · rintro _ ⟨x, rfl⟩
    have : (chains K).mulVecLin x = ∑ i, ![x 0, x 1, x 3] i • e K (![1, 2, 4] i) := by
      rw [mulVecLin_apply, chains_mulVec]
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three, e]
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨e K (![0, 1, 3] i), ?_⟩
    rw [mulVecLin_apply, chains_mulVec]
    ext j
    fin_cases i <;> fin_cases j <;> simp [e]
  · rintro _ ⟨x, rfl⟩
    have : (chains K ^ 2).mulVecLin x = x 0 • e K (![2] 0) := by
      rw [mulVecLin_apply, chains_sq_mulVec]
      ext j
      fin_cases j <;> simp [e]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨e K 0, ?_⟩
    rw [mulVecLin_apply, chains_sq_mulVec]
    ext j
    fin_cases i
    fin_cases j <;> simp [e]

/-- Certifies `x.lin.factor.falling-ranks.solution`: parts (a), (b) and (c). In (a) the drops are
integers. In (c) the first list is impossible for a square matrix of any size over any field, and
the second is the list of the ranks for the matrix `chains K` over every field; the actions on the
standard vectors (numbered from `0`) and the images are those of the prose. -/
theorem falling_ranks (K : Type*) [Field K] :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (∀ k, ((A ^ k).rank : ℤ) - (A ^ (k + 1)).rank ≥ (A ^ (k + 1)).rank - (A ^ (k + 2)).rank ∧
        ((A ^ (k + 1)).rank : ℤ) - (A ^ (k + 2)).rank ≥ 0) ∧
      (∀ k, (A ^ k).rank = (A ^ (k + 1)).rank → ∀ l ≥ k, (A ^ k).rank = (A ^ l).rank) ∧
      (A ^ n).rank = (A ^ (n + 1)).rank ∧
      ¬ ((A ^ 0).rank = 5 ∧ (A ^ 1).rank = 3 ∧ (A ^ 2).rank = 2 ∧ (A ^ 3).rank = 0 ∧
        (A ^ 4).rank = 0)) ∧
    ((chains K ^ 0).rank = 5 ∧ (chains K ^ 1).rank = 3 ∧ (chains K ^ 2).rank = 1 ∧
      (chains K ^ 3).rank = 0 ∧ (chains K ^ 4).rank = 0) ∧
    (chains K *ᵥ e K 0 = e K 1 ∧ chains K *ᵥ e K 1 = e K 2 ∧ chains K *ᵥ e K 2 = 0 ∧
      chains K *ᵥ e K 3 = e K 4 ∧ chains K *ᵥ e K 4 = 0) ∧
    LinearMap.range (chains K).mulVecLin =
      Submodule.span K (Set.range fun i => e K (![1, 2, 4] i)) ∧
    LinearMap.range (chains K ^ 2).mulVecLin =
      Submodule.span K (Set.range fun i => e K (![2] i)) ∧
    LinearMap.range (chains K ^ 3).mulVecLin = ⊥ := by
  refine ⟨fun n A => ⟨fun k => ?_, fun k h l hl => stable A h hl, last A, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, images⟩
  · have := drops A k
    omega
  · -- The drops `2, 1, 2, 0` contradict the first step.
    rintro ⟨-, h₁, h₂, h₃, -⟩
    have h : (A ^ 2).rank + (A ^ 2).rank ≤ (A ^ 1).rank + (A ^ 3).rank := (drops A 1).2
    omega
  · rw [pow_zero, rank_one, Fintype.card_fin]
  · rw [pow_one, ← finrank_range_mulVecLin, images.1]
    exact finrank_span_e _ (by decide)
  · rw [← finrank_range_mulVecLin, images.2.1]
    exact finrank_span_e _ (by decide)
  · rw [← finrank_range_mulVecLin, images.2.2, finrank_bot]
  · rw [pow_succ, chains_cube, zero_mul, rank_zero]
  all_goals
    rw [chains_mulVec]
    ext j
    fin_cases j <;> simp [e]

end Powers

end Arche.Lessons.First.L1Rank.Examples
