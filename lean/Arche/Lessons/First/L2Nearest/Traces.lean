import Arche.Lessons.First.L2Nearest.Lengths
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Real square matrices with the inner product `⟨A,B⟩ = tr(Bᵀ A)`. -/

namespace Arche.Lessons.First.L2Nearest.Traces
open Matrix Lengths

variable {n : ℕ}

/-- The bracket `⟨A,B⟩ = tr(Bᵀ A)` of the problem. -/
def tb (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ := (Bᵀ * A).trace

/-- The length `√⟨A,A⟩`. -/
noncomputable def len (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := √(tb A A)

/-- Step 1. The bracket is the usual inner product of the lists of the entries. -/
lemma tb_eq (A B : Matrix (Fin n) (Fin n) ℝ) : tb A B = ∑ i, ∑ j, A i j * B i j := by
  -- the diagonal entry at `j`
  have diag (j : Fin n) : (Bᵀ * A) j j = ∑ i, B i j * A i j := by
    simp [Matrix.mul_apply]
  rw [tb, trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (diag j).trans
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)

lemma tb_self (A : Matrix (Fin n) (Fin n) ℝ) : tb A A = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [tb_eq, sq]

/-- Step 1. The bracket is an inner product. Mathlib's order of the arguments is the opposite one. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℝ (Matrix (Fin n) (Fin n) ℝ) where
  inner A B := tb B A
  conj_inner_symm A B := by simp [tb_eq, mul_comm]
  re_inner_nonneg A := by
    simp only [tb_self, RCLike.re_to_real]
    positivity
  add_left A B C := by simp [tb_eq, mul_add, Finset.sum_add_distrib]
  smul_left A B r := by simp [tb_eq, Finset.mul_sum, mul_left_comm]
  definite A h := by
    rw [tb_self, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h
    ext i j
    have row := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity] at row
    exact pow_eq_zero_iff two_ne_zero |>.mp (row j (Finset.mem_univ j))

/-- Pythagoras for the matrices. -/
lemma len_add {A B : Matrix (Fin n) (Fin n) ℝ} (h : tb A B = 0) :
    len (A + B) ^ 2 = len A ^ 2 + len B ^ 2 := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := InnerProductSpace.ofCore core.toCore
  exact pythagoras (V := Matrix (Fin n) (Fin n) ℝ) ℝ (v := A) (w := B) h

/-- The inequality of Cauchy and Schwarz for the matrices, with its case of equality. -/
lemma len_cauchy (A B : Matrix (Fin n) (Fin n) ℝ) :
    |tb A B| ≤ len A * len B ∧ (|tb A B| = len A * len B ↔ ¬ LinearIndependent ℝ ![A, B]) := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := InnerProductSpace.ofCore core.toCore
  exact (cauchy_schwarz ℝ).1 A B

lemma len_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : len A = 0) : A = 0 := by
  refine core.definite A ?_
  refine (Real.sqrt_eq_zero ?_).mp h
  change 0 ≤ tb A A
  rw [tb_self]; positivity

/-- The bracket with the matrix that has a one at `(i,j)` and zeros elsewhere. -/
lemma tb_single (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tb (single i j (1 : ℝ)) B = B i j := by
  rw [tb_eq, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp
  · intro a _ ha; simp [ha.symm]
  · simp

lemma tb_add (A A' B : Matrix (Fin n) (Fin n) ℝ) : tb (A + A') B = tb A B + tb A' B := by
  simp only [tb, mul_add, trace_add]

/-- Step 2. Perpendicular to all symmetric matrices means antisymmetric. -/
lemma perp_iff (B : Matrix (Fin n) (Fin n) ℝ) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A → tb A B = 0) ↔ Bᵀ = -B := by
  constructor
  · intro h
    ext i j
    change B j i = -B i j
    by_cases hij : i = j
    · subst hij
      have := h (single i i 1) (by simp)
      rw [tb_single] at this
      rw [this, neg_zero]
    · have := h (single i j 1 + single j i 1) (by
        rw [transpose_add, transpose_single, transpose_single, add_comm])
      rw [tb_add, tb_single, tb_single] at this
      linarith
  · intro hB A hA
    have hb (i j) : B j i = -B i j := congrFun (congrFun hB i) j
    have ha (i j) : A j i = A i j := congrFun (congrFun hA i) j
    have flip : tb A B = -tb A B := by
      calc tb A B = ∑ i, ∑ j, A j i * B j i := by rw [tb_eq, Finset.sum_comm]
        _ = -tb A B := by
            rw [tb_eq, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by rw [ha i j, hb i j, mul_neg]
    linarith

/-- The symmetric part of a matrix. -/
noncomputable def sym (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

lemma sym_symm (A : Matrix (Fin n) (Fin n) ℝ) : (sym A)ᵀ = sym A := by
  rw [sym, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Step 2. The rest is half the difference with the transpose, and it is antisymmetric. -/
lemma rest (A : Matrix (Fin n) (Fin n) ℝ) :
    A - sym A = (1 / 2 : ℝ) • (A - Aᵀ) ∧ (A - sym A)ᵀ = -(A - sym A) := by
  have h : A - sym A = (1 / 2 : ℝ) • (A - Aᵀ) := by rw [sym]; module
  refine ⟨h, ?_⟩
  rw [h, transpose_smul, transpose_sub, transpose_transpose]; module

/-- Step 2. The squares add, so the symmetric part is the only nearest symmetric matrix. -/
lemma nearest (A S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) :
    len (A - sym A) ≤ len (A - S) ∧ (len (A - S) = len (A - sym A) → S = sym A) := by
  have symm : (sym A - S)ᵀ = sym A - S := by rw [transpose_sub, sym_symm, hS]
  have sum := len_add ((perp_iff _).mpr (rest A).2 _ symm)
  rw [add_comm (sym A - S), sub_add_sub_cancel] at sum
  refine ⟨le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), fun e => ?_⟩
  · rw [sum]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [e] at sum
    have zero : len (sym A - S) ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (len_eq_zero (pow_eq_zero_iff two_ne_zero |>.mp zero))).symm

/-- Step 3. The trace is the bracket with the identity, and the identity has the length `√n`. -/
lemma identity (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace = tb A 1 ∧ len (1 : Matrix (Fin n) (Fin n) ℝ) = √n := by
  constructor <;> simp [len, tb]

/-- x.lin.nearest.traces.solution. For `n ≥ 1`: (a) `tr(Bᵀ A)` is an inner product, and the square of
the length is the sum of the squares of the entries; (b) the matrices perpendicular to all symmetric
ones are the antisymmetric ones, and the symmetric matrix nearest to `A` is `½(A + Aᵀ)`, the only one;
(c) `|tr A| ≤ √n ‖A‖`, with equality exactly for the multiples of the identity. -/
theorem traces (hn : 1 ≤ n) :
    ((∃ c : InnerProductSpace.Core ℝ (Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, c.inner B A = (Bᵀ * A).trace) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, len A ^ 2 = ∑ i, ∑ j, A i j ^ 2) ∧
    ((∀ B : Matrix (Fin n) (Fin n) ℝ,
        (∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ = A → (Bᵀ * A).trace = 0) ↔ Bᵀ = -B) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ) ∧
        ∀ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S →
          len (A - (1 / 2 : ℝ) • (A + Aᵀ)) ≤ len (A - S) ∧
          (len (A - S) = len (A - (1 / 2 : ℝ) • (A + Aᵀ)) → S = (1 / 2 : ℝ) • (A + Aᵀ))) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, |A.trace| ≤ √n * len A ∧
      (|A.trace| = √n * len A ↔ ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  refine ⟨⟨⟨core, fun _ _ => rfl⟩, fun A => ?_⟩, ⟨perp_iff, fun A => ⟨sym_symm A, nearest A⟩⟩,
    fun A => ?_⟩
  · rw [len, Real.sq_sqrt (by rw [tb_self]; positivity), tb_self]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have one : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := one_ne_zero
    have h := len_cauchy A 1
    rwa [← (identity A).1, (identity A).2, mul_comm, dependent_iff ℝ A one] at h

end Arche.Lessons.First.L2Nearest.Traces
