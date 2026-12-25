import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
problem "Two ways to compare powers".
-/

namespace Arche.Developments.TwoAltimeters.Claim8

open Finset Filter Topology

/-- `N` is a norm on the square matrices with `N (X Y) ≤ N X * N Y`. Nothing is said about the norm of
the matrix 1. -/
structure IsMatrixNorm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (N : Matrix n n 𝕜 → ℝ) : Prop where
  eq_zero : ∀ X, N X = 0 → X = 0
  smul : ∀ (c : 𝕜) X, N (c • X) = ‖c‖ * N X
  add_le : ∀ X Y, N (X + Y) ≤ N X + N Y
  mul_le : ∀ X Y, N (X * Y) ≤ N X * N Y

/-- The neighbours cancel. -/
theorem telescope {R : Type*} [Ring R] (A B : R) (m : ℕ) :
    A ^ m - B ^ m = ∑ j ∈ range m, A ^ (m - 1 - j) * (A - B) * B ^ j := by
  have h : ∀ j ∈ range m, A ^ (m - 1 - j) * (A - B) * B ^ j =
      A ^ (m - j) * B ^ j - A ^ (m - (j + 1)) * B ^ (j + 1) := by
    intro j hj
    have hj := mem_range.1 hj
    rw [show m - j = m - 1 - j + 1 by omega, show m - (j + 1) = m - 1 - j by omega, pow_succ A,
      pow_succ' B]
    noncomm_ring
  rw [sum_congr rfl h, sum_range_sub' (fun j => A ^ (m - j) * B ^ j)]
  simp

section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {N : Matrix n n 𝕜 → ℝ}

omit [DecidableEq n] in
theorem IsMatrixNorm.zero (h : IsMatrixNorm N) : N 0 = 0 := by simpa using h.smul 0 0

omit [DecidableEq n] in
theorem IsMatrixNorm.nonneg (h : IsMatrixNorm N) (X : Matrix n n 𝕜) : 0 ≤ N X := by
  have h1 := h.add_le X ((-1 : 𝕜) • X)
  rw [h.smul, norm_neg, norm_one, one_mul, neg_one_smul, add_neg_cancel, h.zero] at h1
  linarith

/-- Factors of a norm of at most `r` on the left and on the right. -/
theorem IsMatrixNorm.between (h : IsMatrixNorm N) {r : ℝ} (hr : 0 ≤ r) {X Y : Matrix n n 𝕜}
    (hX : N X ≤ r) (hY : N Y ≤ r) (H : Matrix n n 𝕜) (i j : ℕ) :
    N (X ^ i * H * Y ^ j) ≤ r ^ (i + j) * N H := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one, add_zero]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      calc _ ≤ N X * N (X ^ i * H) := h.mul_le _ _
        _ ≤ r * (r ^ i * N H) := mul_le_mul hX ih (h.nonneg _) hr
        _ = _ := by ring
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    calc _ ≤ N (X ^ i * H * Y ^ j) * N Y := h.mul_le _ _
      _ ≤ r ^ (i + j) * N H * r :=
        mul_le_mul ih hY (h.nonneg _) (mul_nonneg (pow_nonneg hr _) (h.nonneg _))
      _ = _ := by ring

omit [DecidableEq n] in
theorem IsMatrixNorm.sum_le (h : IsMatrixNorm N) (m : ℕ) (F : ℕ → Matrix n n 𝕜) {C : ℝ}
    (hF : ∀ j ∈ range m, N (F j) ≤ C) : N (∑ j ∈ range m, F j) ≤ m * C := by
  induction m with
  | zero => simp [h.zero]
  | succ m ih =>
    rw [sum_range_succ]
    have h1 := ih fun j hj => hF j (mem_range.2 ((mem_range.1 hj).trans (Nat.lt_succ_self m)))
    have h2 := hF m (self_mem_range_succ m)
    push_cast
    linarith [h.add_le (∑ j ∈ range m, F j) (F m)]

end

/-- The quotient for the numbers `r` and `r - s`. -/
theorem quotient (r : ℝ) (m : ℕ) :
    Tendsto (fun s : ℝ => (r ^ m - (r - s) ^ m) / s) (𝓝[>] 0) (𝓝 (m * r ^ (m - 1))) := by
  have h : HasDerivAt (fun s : ℝ => -(r - s) ^ m) (m * r ^ (m - 1)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_sub r).fun_pow m).fun_neg
    simpa using this
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun _ hx => ne_of_gt hx)
  refine h2.congr fun s => ?_
  simp only [zero_add, sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul]
  ring

/-- No smaller factor serves for all numbers. -/
theorem sharp {r : ℝ} (hr : 0 < r) (m : ℕ) {C : ℝ}
    (h : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → |a ^ m - b ^ m| ≤ C * |a - b|) : m * r ^ (m - 1) ≤ C := by
  refine le_of_tendsto (quotient r m) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have h1 := h r (r - s) (abs_of_pos hr).le (by rw [abs_of_nonneg] <;> linarith [hs.1, hs.2])
  rw [sub_sub_cancel, abs_of_pos hs.1] at h1
  rw [div_le_iff₀ hs.1]
  exact (le_abs_self _).trans h1

/-- The claim `m8`, with what is needed for the last part. -/
theorem certificate {m : ℕ} (hm : 1 ≤ m) :
    (∀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (N : Matrix n n 𝕜 → ℝ),
      IsMatrixNorm N → ∀ (r : ℝ) (A B : Matrix n n 𝕜), N A ≤ r → N B ≤ r →
      -- the identity
      A ^ m - B ^ m = ∑ j ∈ range m, A ^ (m - 1 - j) * (A - B) * B ^ j ∧
      -- the length of each term
      (∀ j ∈ range m, N (A ^ (m - 1 - j) * (A - B) * B ^ j) ≤ r ^ (m - 1) * N (A - B)) ∧
      -- the bound
      N (A ^ m - B ^ m) ≤ m * r ^ (m - 1) * N (A - B)) ∧
    -- the quotient for numbers
    (∀ r : ℝ, Tendsto (fun s : ℝ => (r ^ m - (r - s) ^ m) / s) (𝓝[>] 0) (𝓝 (m * r ^ (m - 1)))) ∧
    -- for `r > 0` no smaller factor serves for all numbers
    (∀ r C : ℝ, 0 < r → (∀ a b : ℝ, |a| ≤ r → |b| ≤ r → |a ^ m - b ^ m| ≤ C * |a - b|) →
      m * r ^ (m - 1) ≤ C) ∧
    -- nor for the matrices of a given size, in a norm in which the matrix 1 has the norm 1
    (∀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (N : Matrix n n 𝕜 → ℝ),
      IsMatrixNorm N → N 1 = 1 → ∀ r C : ℝ, 0 < r →
      (∀ A B : Matrix n n 𝕜, N A ≤ r → N B ≤ r → N (A ^ m - B ^ m) ≤ C * N (A - B)) →
      m * r ^ (m - 1) ≤ C) ∧
    -- without `N 1 = 1` this can fail: here the factor 1 serves for `m = 2`, `r = 1`, and not only 2
    (∃ N : Matrix (Fin 1) (Fin 1) ℝ → ℝ, IsMatrixNorm N ∧
      ∀ A B, N A ≤ 1 → N B ≤ 1 → N (A ^ 2 - B ^ 2) ≤ 1 * N (A - B)) := by
  refine ⟨fun N h r A B hA hB => ?_, fun r => quotient r m, fun r C hr h => sharp hr m h,
    fun {𝕜 n} _ _ _ N h h1 r C hr H => sharp hr m fun a b ha hb => ?_, ?_⟩
  · have hr : 0 ≤ r := (h.nonneg A).trans hA
    have term : ∀ j ∈ range m,
        N (A ^ (m - 1 - j) * (A - B) * B ^ j) ≤ r ^ (m - 1) * N (A - B) := by
      intro j hj
      have := h.between hr hA hB (A - B) (m - 1 - j) j
      rwa [show m - 1 - j + j = m - 1 by have := mem_range.1 hj; omega] at this
    refine ⟨telescope A B m, term, ?_⟩
    rw [telescope A B m, mul_assoc]
    exact h.sum_le m _ term
  · have n1 : ∀ c : ℝ, N ((c : 𝕜) • (1 : Matrix n n 𝕜)) = |c| := fun c => by
      rw [h.smul, h1, mul_one, RCLike.norm_ofReal]
    have key := H ((a : 𝕜) • 1) ((b : 𝕜) • 1) ((n1 a).trans_le ha) ((n1 b).trans_le hb)
    rw [smul_pow, smul_pow, one_pow, ← sub_smul, ← sub_smul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub, n1, n1] at key
    exact key
  · refine ⟨fun X => 2 * |X 0 0|, ⟨fun X hX => ?_, fun c X => ?_, fun X Y => ?_, fun X Y => ?_⟩,
      fun A B hA hB => ?_⟩
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa using hX
    · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]; ring
    · simp only [Matrix.add_apply]; linarith [abs_add_le (X 0 0) (Y 0 0)]
    · simp only [Matrix.mul_apply, Fin.sum_univ_one, abs_mul]
      nlinarith [mul_nonneg (abs_nonneg (X 0 0)) (abs_nonneg (Y 0 0))]
    · simp only [Matrix.sub_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_one] at hA hB ⊢
      have e : A 0 0 * A 0 0 - B 0 0 * B 0 0 = (A 0 0 + B 0 0) * (A 0 0 - B 0 0) := by ring
      rw [e, abs_mul]
      have hs : |A 0 0 + B 0 0| ≤ 1 := (abs_add_le _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (A 0 0 - B 0 0))]

end Arche.Developments.TwoAltimeters.Claim8
