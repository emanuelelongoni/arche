import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Smooth

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

noncomputable def table (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (x i * y j)

theorem entry_to_op (M : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i j, |M i j| ≤ δ) : ‖M‖ ≤ n * δ := by
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm M).trans ?_
  rw [Fintype.card_fin, ← sq, Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hd).mpr
    (by simpa only [Real.norm_eq_abs] using h)) (by positivity)

private theorem remainder (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |Real.exp t - ∑ r ∈ Finset.range k, t ^ r / (r.factorial : ℝ)| ≤
      Real.exp 1 / k.factorial := by
  by_cases hk : k = 0
  · subst k
    simpa [abs_of_pos (Real.exp_pos t)] using Real.exp_le_exp.mpr ht.2
  have hp := Nat.pos_of_ne_zero hk
  have h1 : |t| ≤ 1 := (abs_of_nonneg ht.1).trans_le ht.2
  have hn : (1 : ℝ) ≤ k := by exact_mod_cast hp
  have hf : 0 < (k.factorial : ℝ) := by positivity
  calc
    _ ≤ _ := Real.exp_bound h1 hp
    _ ≤ 1 * ((k.succ : ℝ) / (k.factorial * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) h1) (by positivity)
    _ ≤ Real.exp 1 / k.factorial := by
      rw [one_mul, mul_comm (k.factorial : ℝ), ← div_div]
      gcongr
      rw [div_le_iff₀ (by positivity : 0 < (k : ℝ))]
      push_cast
      nlinarith [Real.exp_one_gt_two]

theorem approximation (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∃ (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ),
      (L * R).rank ≤ k ∧
      (∀ i j, |table x y i j - (L * R) i j| ≤ Real.exp 1 / k.factorial) ∧
      ‖table x y - L * R‖ ≤ n * (Real.exp 1 / k.factorial) := by
  let L : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i r => x i ^ r.val
  let R : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun r j => y j ^ r.val / r.val.factorial
  have h (i j : Fin n) : |table x y i j - (L * R) i j| ≤ Real.exp 1 / k.factorial := by
    have ht : x i * y j ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hx i).1 (hy j).1, (mul_le_of_le_one_left (hy j).1 (hx i).2).trans (hy j).2⟩
    simpa only [table, L, R, Matrix.mul_apply, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range,
      mul_pow, mul_div_assoc] using remainder k ht
  exact ⟨L, R, (Matrix.rank_mul_le_left L R).trans L.rank_le_width, h,
    entry_to_op _ (by positivity) h⟩

theorem identity_bound (B : Matrix (Fin n) (Fin n) ℝ) (h : B.rank < n) :
    1 ≤ ‖1 - B‖ := by
  by_contra! hsmall
  have hu : IsUnit B := by simpa using IsUnit.one_sub_of_norm_lt_one hsmall
  exact h.ne (by simpa using Matrix.rank_of_isUnit B hu)

theorem m3 :
    (∀ (m : ℕ) (x y : Fin m → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → ∀ k : ℕ,
      ∃ (L : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin m) ℝ),
        (L * R).rank ≤ k ∧
        (∀ i j, |table x y i j - (L * R) i j| ≤ Real.exp 1 / k.factorial) ∧
        ‖table x y - L * R‖ ≤ m * (Real.exp 1 / k.factorial)) ∧
    (1000 * (Real.exp 1 / (Nat.factorial 13 : ℝ)) ≤ 1 / 10 ^ 6) ∧
    (1000 * 13 + 13 * 1000 = (26000 : ℕ)) ∧
    ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ), B.rank < m → 1 ≤ ‖1 - B‖ := by
  refine ⟨fun _ => approximation, ?_, by norm_num, fun _ => identity_bound⟩
  norm_num [Nat.factorial]
  linarith [Real.exp_one_lt_three]

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Smooth
