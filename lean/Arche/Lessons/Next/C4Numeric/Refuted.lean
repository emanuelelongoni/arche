import Arche.Lessons.Next.C4Numeric.Distance

/-!
Two claims that fail: a smaller residual does not mean a smaller error
(`lin.numeric.false-residual`), and a small determinant does not mean a large condition number
(`lin.numeric.false-determinant`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Refuted

open Matrix
open scoped Matrix.Norms.L2Operator
open Arche.Lessons.Next.C4Numeric.Nearby
open Arche.Lessons.Next.C4Numeric.Distance

lemma pair_norm (s t : ℝ) :
    ‖(!₂[s, t] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (s ^ 2 + t ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Kahan's matrix. -/
noncomputable def K : Matrix (Fin 2) (Fin 2) ℝ := !![0.780, 0.563; 0.913, 0.659]

lemma act_K (s t : ℝ) :
    act K !₂[s, t] = !₂[0.780 * s + 0.563 * t, 0.913 * s + 0.659 * t] := by
  ext i
  fin_cases i <;> simp [act_apply, K, Fin.sum_univ_two]

lemma det_K : K.det = 0.000001 := by
  rw [K, det_fin_two_of]
  norm_num

lemma unit_K : IsUnit K := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_K]
  norm_num

/-- The numbers of `lin.numeric.false-residual.witness`. -/
theorem kahan :
    K.det = 0.000001 ∧ (∀ x, act K x = !₂[0.217, 0.254] ↔ x = !₂[1, -1]) ∧
    !₂[0.217, 0.254] - act K !₂[0.341, -0.087] = !₂[0.000001, 0] ∧
    !₂[0.217, 0.254] - act K !₂[0.999, -1.001] = !₂[0.001343, 0.001572] ∧
    1000 * ‖!₂[0.217, 0.254] - act K !₂[0.341, -0.087]‖ <
      ‖!₂[0.217, 0.254] - act K !₂[0.999, -1.001]‖ ∧
    ‖(!₂[0.999, -1.001] : EuclideanSpace ℝ (Fin 2)) - !₂[1, -1]‖ < 0.0015 ∧
    1.1 < ‖(!₂[0.341, -0.087] : EuclideanSpace ℝ (Fin 2)) - !₂[1, -1]‖ := by
  have hx : act K !₂[1, -1] = !₂[0.217, 0.254] := by rw [act_K]; norm_num
  have ry : !₂[0.217, 0.254] - act K !₂[0.341, -0.087] = !₂[0.000001, 0] := by
    rw [act_K]; ext i; fin_cases i <;> norm_num
  have rz : !₂[0.217, 0.254] - act K !₂[0.999, -1.001] = !₂[0.001343, 0.001572] := by
    rw [act_K]; ext i; fin_cases i <;> norm_num
  have dz : (!₂[0.999, -1.001] : EuclideanSpace ℝ (Fin 2)) - !₂[1, -1] = !₂[-0.001, -0.001] := by
    ext i; fin_cases i <;> norm_num
  have dy : (!₂[0.341, -0.087] : EuclideanSpace ℝ (Fin 2)) - !₂[1, -1] = !₂[-0.659, 0.913] := by
    ext i; fin_cases i <;> norm_num
  refine ⟨det_K, fun x => ⟨fun h => ?_, fun h => h ▸ hx⟩, ry, rz, ?_, ?_, ?_⟩
  · rw [← inv_act unit_K x, h, ← hx, inv_act unit_K]
  · rw [ry, rz, pair_norm, pair_norm]
    have : Real.sqrt (0.000001 ^ 2 + 0 ^ 2) = 0.000001 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
    rw [this]
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  · rw [dz, pair_norm, Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [dy, pair_norm]
    apply Real.lt_sqrt_of_sq_lt
    norm_num

/-- **`lin.numeric.false-residual.witness`.** The column with the much smaller residual can be
much further from the answer. -/
theorem false_residual :
    ¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x y z b : EuclideanSpace ℝ (Fin n)),
      IsUnit A → act A x = b → ‖b - act A y‖ < ‖b - act A z‖ → ‖y - x‖ < ‖z - x‖ := by
  intro h
  obtain ⟨-, sol, -, -, res, near, far⟩ := kahan
  have := h 2 K !₂[1, -1] !₂[0.341, -0.087] !₂[0.999, -1.001] !₂[0.217, 0.254] unit_K
    ((sol _).mpr rfl)
    (by linarith [norm_nonneg (!₂[0.217, 0.254] - act K !₂[0.341, -0.087])])
  linarith

/-- What is true: `y - x = -A⁻¹ (b - A y)`, so `‖y - x‖ ≤ ‖A⁻¹‖ ‖b - A y‖`. -/
theorem residual_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {x b : EuclideanSpace ℝ (Fin n)} (hx : act A x = b) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - x‖ = ‖act A⁻¹ (b - act A y)‖ ∧ ‖y - x‖ ≤ ‖A⁻¹‖ * ‖b - act A y‖ := by
  have e : ‖y - x‖ = ‖act A⁻¹ (b - act A y)‖ := by
    rw [← hx, ← act_sub_right, inv_act hA, norm_sub_rev]
  exact ⟨e, e ▸ act_le _ _⟩

/-- The condition number `κ(M) = ‖M‖ ‖M⁻¹‖`. -/
noncomputable def κ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖M‖ * ‖M⁻¹‖

lemma norm_one' (k : ℕ) : ‖(1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact norm_one

/-- `1` is the smallest possible value of the condition number. -/
lemma one_le_kappa {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hM : IsUnit M) :
    1 ≤ κ M := by
  rw [← norm_one' k, ← mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)]
  exact l2_opNorm_mul _ _

/-- Multiplying the system by a number changes the determinant and not the condition number. -/
theorem scaling {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) :
    (c • M).det = c ^ n * M.det ∧ κ (c • M) = κ M := by
  refine ⟨by rw [det_smul, Fintype.card_fin], ?_⟩
  have inv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    apply inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), one_smul]
  rw [κ, κ, inv, norm_smul, norm_smul, norm_inv]
  have := norm_ne_zero_iff.mpr hc
  field_simp

/-- `det (c I) = cⁿ` and `κ(c I) = 1` for `c ≠ 0` and `n = k + 1` rows. -/
theorem multiple (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).det = c ^ (k + 1) ∧
      κ (c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) = 1 := by
  obtain ⟨h1, h2⟩ := scaling (isUnit_one (M := Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) hc
  refine ⟨by rw [h1, det_one, mul_one], ?_⟩
  rw [h2, κ, inv_one, norm_one', mul_one]

/-- The matrix with `1000` and `1/1000` on the diagonal. -/
noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1000, 1 / 1000]

lemma pair_sup (s t : ℝ) : ‖![s, t]‖ = max |s| |t| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((abs_nonneg s).trans (le_max_left _ _))).mpr fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm ![s, t] 0) (norm_le_pi_norm ![s, t] 1)

lemma B_values : B.det = 1 ∧ κ B = 1000000 := by
  have inv : B⁻¹ = diagonal ![1 / 1000, 1000] := by
    apply inv_eq_right_inv
    rw [B, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  constructor
  · rw [B, det_diagonal, Fin.prod_univ_two]
    norm_num
  · rw [κ, inv, B, l2_opNorm_diagonal, l2_opNorm_diagonal, pair_sup, pair_sup]
    norm_num

/-- **`lin.numeric.false-determinant.witness`.** For `n = 2` the matrix `I / 1000` has the
determinant one millionth and the condition number `1`, and `B` has the determinant `1` and the
condition number one million. So the claim fails. -/
theorem false_determinant :
    (((1 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 1000000 ∧
      κ ((1 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧ B.det = 1 ∧ κ B = 1000000) ∧
    ¬ ∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℝ), IsUnit M → IsUnit N →
      |M.det| < |N.det| → κ N < κ M := by
  obtain ⟨d, k⟩ := multiple 1 (c := 1 / 1000) (by norm_num)
  have d' : ((1 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 1000000 :=
    d.trans (by norm_num)
  refine ⟨⟨d', k, B_values⟩, fun h => ?_⟩
  have := h 2 ((1 / 1000 : ℝ) • 1) B
    (by rw [isUnit_iff_isUnit_det, d', isUnit_iff_ne_zero]; norm_num)
    (by rw [isUnit_iff_isUnit_det, B_values.1]; exact isUnit_one)
    (by rw [d', B_values.1]; norm_num)
  rw [B_values.2] at this
  have k' : κ ((1 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := k
  linarith

/-- What counts: the smallest relative change of `M` that makes the determinant `0` is
`1 / κ(M)`. -/
theorem relative_change {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hM : IsUnit M) :
    IsLeast {t : ℝ | ∃ E, (M + E).det = 0 ∧ t = ‖E‖ / ‖M‖} (1 / κ M) := by
  obtain ⟨⟨d⟩, h⟩ := distance hM
  simpa only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, κ] using (h d).2.2

end Arche.Lessons.Next.C4Numeric.Refuted
