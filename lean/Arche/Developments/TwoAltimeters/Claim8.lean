import Arche.Lessons.First.W5Linearise.Basic
import Arche.Lessons.First.W5Linearise.Growth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
problem "Two ways to compare powers".

`IsDerivFor N N U f X L`, from the certificates of the atoms, says in ε and δ that the linear map `L`,
bounded for the norm `N`, is the derivative of `f` at `X`. The derivative of a power is Mathlib's.
-/

namespace Arche.Developments.TwoAltimeters.Claim8

open Finset Filter Topology
open Arche.Lessons.First.W5Linearise.Basic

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

/-- The first way, in a normed algebra. The derivative of `Xᵐ` takes `H` to `∑ XʲHX^(m-1-j)`. -/
theorem power {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] (m : ℕ) (X : E) :
    ∃ L : E →L[𝕜] E, HasFDerivAt (fun X : E => X ^ m) L X ∧
      ∀ H, L H = ∑ j ∈ range m, X ^ j * H * X ^ (m - 1 - j) := by
  refine ⟨_, hasFDerivAt_pow' m, fun H => ?_⟩
  rw [← sum_range_reflect]
  simp only [_root_.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  change X ^ (m.pred - (m - 1 - j)) * H * X ^ (m - 1 - j) = _
  rw [Nat.pred_eq_sub_one, show m - 1 - (m - 1 - j) = j by omega]

/-- The first way, in a normed algebra: a bound for the derivative along the segment is a bound for
the growth. -/
theorem growth {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] (m : ℕ) {A B : E}
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H, ‖∑ j ∈ range m,
      (A + (t : 𝕜) • (B - A)) ^ j * H * (A + (t : 𝕜) • (B - A)) ^ (m - 1 - j)‖ ≤ M * ‖H‖) :
    ‖A ^ m - B ^ m‖ ≤ M * ‖A - B‖ := by
  choose L hL h using power (𝕜 := 𝕜) (E := E) m
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (A ^ m - B ^ m) 0, Subsingleton.elim (A - B) 0]
    simp
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0 (by simp) 1)
    exact nonneg_of_mul_nonneg_left this (norm_pos_iff.2 one_ne_zero)
  rw [norm_sub_rev, norm_sub_rev A B]
  exact Arche.Lessons.First.W5Linearise.Growth.part_a (𝕜 := 𝕜) (U := Set.univ)
    (f := fun X : E => X ^ m) (fun x _ => hL x) (fun _ _ => Set.mem_univ _)
    fun t ht => (L _).opNorm_le_bound hM0 fun H => by rw [h]; exact hM t ht H

/-- The square matrices with the norm `N` are a normed algebra. -/
@[reducible] def IsMatrixNorm.ring (h : IsMatrixNorm N) : NormedRing (Matrix n n 𝕜) :=
  letI : Norm (Matrix n n 𝕜) := ⟨N⟩
  { NormedAddCommGroup.ofCore (𝕜 := 𝕜) (E := Matrix n n 𝕜)
      { norm_nonneg := h.nonneg
        norm_smul := h.smul
        norm_triangle := h.add_le
        norm_eq_zero_iff := fun X => ⟨h.eq_zero X, fun e => by rw [e]; exact h.zero⟩ },
    (inferInstance : Ring (Matrix n n 𝕜)) with
    norm_mul_le := h.mul_le }

/-- The derivative of `Xᵐ` for the norm `N`. -/
theorem IsMatrixNorm.power (h : IsMatrixNorm N) (m : ℕ) (X : Matrix n n 𝕜) :
    ∃ L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜, IsDerivFor N N Set.univ (fun X => X ^ m) X L ∧
      ∀ H, L H = ∑ j ∈ range m, X ^ j * H * X ^ (m - 1 - j) := by
  let := h.ring
  let : NormedAlgebra 𝕜 (Matrix n n 𝕜) := { norm_smul_le := fun c X => (h.smul c X).le }
  obtain ⟨L, hL, e⟩ := Claim8.power (𝕜 := 𝕜) m X
  exact ⟨L, isDerivFor_norm.2
    ⟨L, rfl, (isDerivOn_iff_hasFDerivAt isOpen_univ (Set.mem_univ X)).2 hL⟩, e⟩

/-- The bound along the segment, for the norm `N`. -/
theorem IsMatrixNorm.growth (h : IsMatrixNorm N) (m : ℕ) {A B : Matrix n n 𝕜} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H, N (∑ j ∈ range m,
      (A + (t : 𝕜) • (B - A)) ^ j * H * (A + (t : 𝕜) • (B - A)) ^ (m - 1 - j)) ≤ M * N H) :
    N (A ^ m - B ^ m) ≤ M * N (A - B) := by
  let := h.ring
  let : NormedAlgebra 𝕜 (Matrix n n 𝕜) := { norm_smul_le := fun c X => (h.smul c X).le }
  exact Claim8.growth (𝕜 := 𝕜) m hM

omit [DecidableEq n] in
/-- The segment from `A` to `B` stays among the matrices of a norm of at most `r`. -/
theorem IsMatrixNorm.segment (h : IsMatrixNorm N) {r : ℝ} {A B : Matrix n n 𝕜} (hA : N A ≤ r)
    (hB : N B ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : N (A + (t : 𝕜) • (B - A)) ≤ r := by
  have e : A + (t : 𝕜) • (B - A) = ((1 - t : ℝ) : 𝕜) • A + (t : 𝕜) • B := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  refine (h.add_le _ _).trans ?_
  rw [h.smul, h.smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.2 ht.2)]
  nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hB ht.1]

/-- The length of the derivative at a matrix of a norm of at most `r`. -/
theorem IsMatrixNorm.turns_le (h : IsMatrixNorm N) {r : ℝ} {X : Matrix n n 𝕜} (hX : N X ≤ r)
    (m : ℕ) (H : Matrix n n 𝕜) :
    (∀ j ∈ range m, N (X ^ j * H * X ^ (m - 1 - j)) ≤ r ^ (m - 1) * N H) ∧
    N (∑ j ∈ range m, X ^ j * H * X ^ (m - 1 - j)) ≤ m * r ^ (m - 1) * N H := by
  have term : ∀ j ∈ range m, N (X ^ j * H * X ^ (m - 1 - j)) ≤ r ^ (m - 1) * N H := by
    intro j hj
    have := h.between ((h.nonneg X).trans hX) hX hX H j (m - 1 - j)
    rwa [show j + (m - 1 - j) = m - 1 by have := mem_range.1 hj; omega] at this
  refine ⟨term, ?_⟩
  rw [mul_assoc]
  exact h.sum_le m _ term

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
    -- the first way: the derivative of the power
    (∀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (N : Matrix n n 𝕜 → ℝ),
      IsMatrixNorm N →
      (∀ X : Matrix n n 𝕜, ∃ L : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜,
        IsDerivFor N N Set.univ (fun X => X ^ m) X L ∧
        ∀ H, L H = ∑ j ∈ range m, X ^ j * H * X ^ (m - 1 - j)) ∧
      -- the length of its terms, and its own length, at a matrix of a norm of at most `r`
      (∀ (r : ℝ) (X : Matrix n n 𝕜), N X ≤ r → ∀ H,
        (∀ j ∈ range m, N (X ^ j * H * X ^ (m - 1 - j)) ≤ r ^ (m - 1) * N H) ∧
        N (∑ j ∈ range m, X ^ j * H * X ^ (m - 1 - j)) ≤ m * r ^ (m - 1) * N H) ∧
      ∀ A B : Matrix n n 𝕜,
        -- the segment from `A` to `B`
        (∀ r : ℝ, N A ≤ r → N B ≤ r → ∀ t ∈ Set.Icc (0 : ℝ) 1, N (A + (t : 𝕜) • (B - A)) ≤ r) ∧
        -- a bound for the derivative along this segment is a bound for the growth
        (∀ M : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ H, N (∑ j ∈ range m,
            (A + (t : 𝕜) • (B - A)) ^ j * H * (A + (t : 𝕜) • (B - A)) ^ (m - 1 - j)) ≤ M * N H) →
          N (A ^ m - B ^ m) ≤ M * N (A - B)) ∧
        -- so this way gives the bound
        ∀ r : ℝ, N A ≤ r → N B ≤ r → N (A ^ m - B ^ m) ≤ m * r ^ (m - 1) * N (A - B)) ∧
    -- the second way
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
  refine ⟨fun N h => ⟨h.power m, fun r X hX H => h.turns_le hX m H, fun A B =>
      ⟨fun r hA hB t ht => h.segment hA hB ht, fun M => h.growth m, fun r hA hB =>
        h.growth m fun t ht H => (h.turns_le (h.segment hA hB ht) m H).2⟩⟩,
    fun N h r A B hA hB => ?_, fun r => quotient r m, fun r C hr h => sharp hr m h,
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
