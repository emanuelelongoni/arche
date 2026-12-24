import Arche.Lessons.Sparse.CoherenceRecovery
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum

/-! `ana.sparse.welch`: the lower bound for the coherence and its equality case. -/

namespace Arche.Lessons.Sparse.Welch

open Finset Matrix Shared CoherenceRecovery

variable {m n : ℕ}

/-- The matrix `B = A Aᵀ` is symmetric. -/
lemma symm (A : Matrix (Fin m) (Fin n) ℝ) : (A * Aᵀ).IsHermitian := by
  simpa using isHermitian_mul_conjTranspose_self A

/-- In a basis of eigenvectors the matrix is diagonal, so the trace of the square is the sum of
the squares of the eigenvalues. -/
lemma trace_sq {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) :
    (B * B).trace = ∑ k, hB.eigenvalues k ^ 2 := by
  have h := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  set U : Matrix (Fin m) (Fin m) ℝ := ↑hB.eigenvectorUnitary with hU
  set D : Matrix (Fin m) (Fin m) ℝ := diagonal (RCLike.ofReal ∘ hB.eigenvalues) with hD
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  calc (B * B).trace = (U * D * star U * (U * D * star U)).trace := by rw [← h]
    _ = (U * (D * D) * star U).trace := by
        congr 1
        calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = (D * D).trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    _ = _ := by
        rw [hD, diagonal_mul_diagonal, trace_diagonal]
        exact sum_congr rfl fun k _ => by simp [pow_two]

/-- If all eigenvalues are equal to `c`, the matrix is `c I`. -/
lemma scalar_of_eigenvalues {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ k, hB.eigenvalues k = c) : B = c • 1 := by
  have hs := hB.spectral_theorem
  have e : (RCLike.ofReal ∘ hB.eigenvalues : Fin m → ℝ) = fun _ => c := by
    funext k
    simp [h k]
  rw [e, show (diagonal fun _ : Fin m => c) = c • 1 by rw [smul_one_eq_diagonal], map_smul,
    map_one] at hs
  exact hs

lemma gram (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : (Aᵀ * A) i j = Shared.col A i j := rfl

/-- Step 1: the sum of the eigenvalues, and the sum of their squares. -/
lemma two_traces {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) :
    ∑ k, (symm A).eigenvalues k = n ∧
    ∑ k, (symm A).eigenvalues k ^ 2 = ∑ i, ∑ j, Shared.col A i j ^ 2 := by
  constructor
  · have h := (symm A).trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h, trace_mul_comm]
    have : ∀ i, (Aᵀ * A) i i = 1 := fun i => by
      rw [gram, ← hA i]
      exact sum_congr rfl fun k _ => (pow_two _).symm
    simp [trace, this]
  · rw [← trace_sq]
    calc (A * Aᵀ * (A * Aᵀ)).trace = (Aᵀ * A * (Aᵀ * A)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          simp only [trace, diag_apply]
          refine sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply]
          exact sum_congr rfl fun j _ => by rw [gram, gram, col_comm A j i, pow_two]

/-- Step 2, the second estimate: the `n` terms with `i = j` are `1`, and the others are at most
`μ²`. The sum on the right is what is lost. -/
lemma sum_products {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A) (μ : ℝ) :
    ∑ i, ∑ j, Shared.col A i j ^ 2 + ∑ i, ∑ j ∈ univ.erase i, (μ ^ 2 - Shared.col A i j ^ 2) =
      n + n * (n - 1) * μ ^ 2 := by
  rw [← sum_add_distrib]
  have row : ∀ i : Fin n, ∑ j, Shared.col A i j ^ 2 + ∑ j ∈ univ.erase i, (μ ^ 2 - Shared.col A i j ^ 2) =
      1 + (n - 1) * μ ^ 2 := fun i => by
    have hii : Shared.col A i i = 1 := by rw [← hA i]; exact sum_congr rfl fun k _ => (pow_two _).symm
    have hn : 1 ≤ n := i.pos
    rw [← add_sum_erase _ _ (mem_univ i), hii, add_assoc, ← sum_add_distrib]
    simp [card_erase_of_mem, Nat.cast_sub hn]
  rw [sum_congr rfl fun i _ => row i]
  simp
  ring

lemma sq_le {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hμ : IsCoherence A μ) {i j : Fin n}
    (h : i ≠ j) : Shared.col A i j ^ 2 ≤ μ ^ 2 :=
  sq_le_sq.mpr (by rw [abs_of_nonneg (coherence_nonneg hμ)]; exact hμ.2 ⟨i, j, h, rfl⟩)

lemma loss_nonneg {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hμ : IsCoherence A μ) :
    0 ≤ ∑ i, ∑ j ∈ univ.erase i, (μ ^ 2 - Shared.col A i j ^ 2) :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hj => sub_nonneg.mpr (sq_le hμ (ne_of_mem_erase hj).symm)

/-- Step 2: the bound for the square of the coherence. -/
lemma bound_sq (hm : 1 ≤ m) (hn : 2 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A)
    {μ : ℝ} (hμ : IsCoherence A μ) : ((n : ℝ) - m) / (m * (n - 1)) ≤ μ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t1, t2⟩ := two_traces hA
  have cs : (n : ℝ) ^ 2 ≤ m * ∑ i, ∑ j, Shared.col A i j ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (symm A).eigenvalues
    simpa [t1, t2] using h
  have h1 := sum_products hA μ
  have h2 := loss_nonneg hμ
  have h3 : (n : ℝ) ^ 2 ≤ m * (n + n * (n - 1) * μ ^ 2) :=
    cs.trans (mul_le_mul_of_nonneg_left (by linarith) hm0.le)
  rw [div_le_iff₀ (mul_pos hm0 (by linarith))]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n by linarith)
  linarith

/-- Equality in the inequality of Cauchy and Schwarz with the list `(1, …, 1)`: the loss is the
sum of the squares of the distances from the mean. -/
lemma mean_loss (hm : 1 ≤ m) (l : Fin m → ℝ) {t : ℝ} (ht : ∑ k, l k = t) :
    ∑ k, (l k - t / m) ^ 2 = ∑ k, l k ^ 2 - t ^ 2 / m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have : ∀ k, (l k - t / m) ^ 2 = l k ^ 2 - 2 * (t / m) * l k + (t / m) ^ 2 := fun k => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ht, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Step 3: when equality holds. -/
lemma equality (hm : 1 ≤ m) (hn : 2 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : UnitColumns A)
    {μ : ℝ} (hμ : IsCoherence A μ) : μ ^ 2 = ((n : ℝ) - m) / (m * (n - 1)) ↔
      (∃ c, ∀ i j, i ≠ j → |Shared.col A i j| = c) ∧ A * Aᵀ = ((n : ℝ) / m) • 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨t1, t2⟩ := two_traces hA
  have h1 := sum_products hA μ
  have h2 := loss_nonneg hμ
  have h3 := mean_loss hm (symm A).eigenvalues t1
  have h4 : 0 ≤ ∑ k, ((symm A).eigenvalues k - n / m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [t2] at h3
  -- the square of the coherence is the bound exactly when nothing is lost in both estimates
  have both : μ ^ 2 = ((n : ℝ) - m) / (m * (n - 1)) ↔
      ∑ i, ∑ j ∈ univ.erase i, (μ ^ 2 - Shared.col A i j ^ 2) = 0 ∧
      ∑ k, ((symm A).eigenvalues k - n / m) ^ 2 = 0 := by
    have e : (n : ℝ) * (n - 1) * (((n : ℝ) - m) / (m * (n - 1))) = n ^ 2 / m - n := by
      field_simp
    constructor
    · intro h
      rw [h, e] at h1
      rw [h] at h2 ⊢
      constructor <;> linarith
    · rintro ⟨a, b⟩
      rw [a] at h1
      rw [b] at h3
      refine mul_left_cancel₀ (mul_ne_zero (by linarith : (n : ℝ) ≠ 0) hn1) ?_
      rw [e]
      linarith
  rw [both]
  refine and_congr ⟨fun h => ⟨μ, fun i j hij => ?_⟩, ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · have hi := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j hj =>
      sub_nonneg.mpr (sq_le hμ (ne_of_mem_erase hj).symm)).mp h i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg fun j hj =>
      sub_nonneg.mpr (sq_le hμ (ne_of_mem_erase hj).symm)).mp hi j
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    rw [← abs_of_nonneg (coherence_nonneg hμ)]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.mp (by linarith)
  · rintro ⟨c, hc⟩
    obtain ⟨p, q, hpq, e⟩ := hμ.1
    refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
    rw [e, hc p q hpq, ← hc i j (ne_of_mem_erase hj).symm, sq_abs, sub_self]
  · refine scalar_of_eigenvalues (symm A) fun k => ?_
    have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h k (mem_univ k)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · -- the trace of the square of `(n/m) I` is `n²/m`
    have : ∑ i, ∑ j, Shared.col A i j ^ 2 = (n : ℝ) ^ 2 / m := by
      rw [← t2, ← trace_sq (symm A), h]
      simp [trace_smul]
      field_simp
    rw [h3, this, sub_self]

/-- `⟨Bx, x⟩ = |Aᵀx|²` is the sum of the squares of the products with the columns. -/
lemma form (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = ∑ i, (∑ k, x k * A k i) ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact sum_congr rfl fun i _ => (pow_two _).symm

/-- Step 3, the last remark: a symmetric matrix is `c I` if and only if its form is `c |x|²`. -/
lemma scalar_iff {B : Matrix (Fin m) (Fin m) ℝ} (hB : Bᵀ = B) (c : ℝ) :
    B = c • 1 ↔ ∀ x, x ⬝ᵥ (B *ᵥ x) = c * Shared.sq x := by
  have dot : ∀ x : Fin m → ℝ, x ⬝ᵥ x = Shared.sq x := fun x =>
    sum_congr rfl fun i _ => (pow_two _).symm
  constructor
  · rintro rfl x
    rw [smul_mulVec, one_mulVec, dotProduct_smul, dot, smul_eq_mul]
  · intro h
    have pol : ∀ x y, x ⬝ᵥ (B *ᵥ y) = c * (x ⬝ᵥ y) := fun x y => by
      have h1 := h (x + y)
      have h2 : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hB, dotProduct_comm]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h x, h y, ← dot (x + y),
        add_dotProduct, dotProduct_add, dotProduct_add, dot, dot, dotProduct_comm y x] at h1
      linarith
    ext i j
    have := pol (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- `ana.sparse.welch.proof`. Welch's bound for the coherence of `n` unit vectors in dimension
`m`, the two conditions for equality, and the second form of condition (b). -/
theorem welch (hm : 1 ≤ m) (hn : 2 ≤ n) (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : UnitColumns A) {μ : ℝ} (hμ : IsCoherence A μ) :
    √(((n : ℝ) - m) / (m * (n - 1))) ≤ μ ∧
    (μ = √(((n : ℝ) - m) / (m * (n - 1))) ↔
      (∃ c, ∀ i j, i ≠ j → |Shared.col A i j| = c) ∧ A * Aᵀ = ((n : ℝ) / m) • 1) ∧
    (A * Aᵀ = ((n : ℝ) / m) • 1 ↔
      ∀ x : Fin m → ℝ, ∑ i, (∑ k, x k * A k i) ^ 2 = (n : ℝ) / m * Shared.sq x) := by
  have hμ0 := coherence_nonneg hμ
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 ≤ ((n : ℝ) - m) / (m * (n - 1)) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hmn))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  refine ⟨Real.sqrt_le_iff.mpr ⟨hμ0, bound_sq hm hn hA hμ⟩, ?_, ?_⟩
  · rw [← equality hm hn hA hμ, eq_comm, Real.sqrt_eq_iff_eq_sq hR hμ0, eq_comm]
  · rw [scalar_iff (by rw [transpose_mul, transpose_transpose])]
    simp only [form]

end Arche.Lessons.Sparse.Welch
