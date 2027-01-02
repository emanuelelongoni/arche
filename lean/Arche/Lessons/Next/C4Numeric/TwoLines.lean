import Arche.Lessons.Next.C4Numeric.Distance

/-!
The matrix with the rows `(1, 0.99)` and `(0.99, 1)`: two nearly parallel lines
(`lin.numeric.eg-two-lines`), and one step towards an eigenvector (`lin.numeric.eg-bad-matrix`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.TwoLines

open Matrix
open scoped Matrix.Norms.L2Operator
open Arche.Lessons.Next.C4Numeric.Nearby
open Arche.Lessons.Next.C4Numeric.Distance

/-- The symmetric matrix with `a` on the diagonal and `b` beside it. -/
def S (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, a]

lemma act_S (a b s t : ℝ) : act (S a b) !₂[s, t] = !₂[a * s + b * t, b * s + a * t] := by
  ext i
  fin_cases i <;> simp [act_apply, S, Fin.sum_univ_two]

/-- `(1,1)` and `(1,-1)` are eigenvectors with the eigenvalues `a + b` and `a - b`. -/
lemma eigen (a b : ℝ) : act (S a b) !₂[1, 1] = (a + b) • !₂[(1 : ℝ), 1] ∧
    act (S a b) !₂[1, -1] = (a - b) • !₂[(1 : ℝ), -1] := by
  constructor <;> rw [act_S] <;> ext i <;> fin_cases i <;> simp <;> ring

lemma pair_eq (x : EuclideanSpace ℝ (Fin 2)) : x = !₂[x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

lemma pair_sq (s t : ℝ) : ‖(!₂[s, t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The norm is the larger of the absolute values of the two eigenvalues. -/
lemma norm_S (a b : ℝ) : ‖S a b‖ = max |a + b| |a - b| := by
  set M := max |a + b| |a - b| with hM
  have M0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  apply le_antisymm
  · refine norm_le _ M0 fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : (a + b) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (le_max_left _ _)).1
      (abs_le.mp (le_max_left _ _)).2
    have h2 : (a - b) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (le_max_right _ _)).1
      (abs_le.mp (le_max_right _ _)).2
    rw [mul_pow, pair_eq x, act_S, pair_sq, pair_sq]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (x 0 + x 1)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (x 0 - x 1))]
  · have p (t : ℝ) : 0 < ‖(!₂[1, t] : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [norm_pos_iff]
      intro h
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    refine max_le ?_ ?_
    · have := act_le (S a b) !₂[1, 1]
      rw [(eigen a b).1, norm_smul, Real.norm_eq_abs] at this
      exact le_of_mul_le_mul_right this (p 1)
    · have := act_le (S a b) !₂[1, -1]
      rw [(eigen a b).2, norm_smul, Real.norm_eq_abs] at this
      exact le_of_mul_le_mul_right this (p (-1))

/-- The matrix of the two examples. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := S 1 0.99

lemma unit_A : IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, A, S, det_fin_two_of]
  norm_num

lemma inv_A : A⁻¹ = S (1 / 0.0199) (-0.99 / 0.0199) := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, S] <;> norm_num

lemma norm_A : ‖A‖ = 1.99 := by
  rw [A, norm_S]
  norm_num

lemma norm_inv_A : ‖A⁻¹‖ = 100 := by
  rw [inv_A, norm_S]
  norm_num

/-- `A x = b` has exactly one answer. -/
lemma answer {x b : EuclideanSpace ℝ (Fin 2)} (h : act A x = b) (z : EuclideanSpace ℝ (Fin 2)) :
    act A z = b ↔ z = x :=
  ⟨fun hz => by rw [← inv_act unit_A z, hz, ← h, inv_act unit_A], fun hz => hz ▸ h⟩

/-- The bound `‖y - x‖ / ‖x‖ ≤ κ(M) ‖e‖ / ‖b‖` for a change `e` of the right side only. -/
lemma change_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {x y b e : EuclideanSpace ℝ (Fin n)} (hx : act M x = b) (hb : b ≠ 0)
    (hy : act M y = b + e) :
    ‖y - x‖ / ‖x‖ ≤ ‖M‖ * ‖M⁻¹‖ * (‖e‖ / ‖b‖) := by
  have h1 : ‖y - x‖ ≤ ‖M⁻¹‖ * ‖e‖ := by
    have := act_le M⁻¹ (act M (y - x))
    rwa [inv_act hM, act_sub_right, hx, hy, add_sub_cancel_left] at this
  have h2 : ‖b‖ ≤ ‖M‖ * ‖x‖ := hx ▸ act_le M x
  have pb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have px : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hb (by rw [← hx, act_zero]))
  rw [← mul_div_assoc, div_le_div_iff₀ px pb]
  calc ‖y - x‖ * ‖b‖ ≤ ‖M⁻¹‖ * ‖e‖ * (‖M‖ * ‖x‖) := by gcongr
    _ = _ := by ring

lemma length_anti : ‖(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))‖ =
    ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pair_sq, pair_sq]
  norm_num

lemma length_diag : 0 < ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
  have := pair_sq 1 1
  rw [← h] at this
  norm_num at this

/-- The two right sides `b = (1.99, 1.99)` and `b + e = (1.98, 2.00)`. -/
lemma change_length : ‖(!₂[-0.01, 0.01] : EuclideanSpace ℝ (Fin 2))‖ /
    ‖(!₂[1.99, 1.99] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 199 := by
  have h1 : (!₂[-0.01, 0.01] : EuclideanSpace ℝ (Fin 2)) = (0.01 : ℝ) • !₂[-1, 1] := by
    ext i; fin_cases i <;> norm_num
  have h2 : (!₂[1.99, 1.99] : EuclideanSpace ℝ (Fin 2)) = (1.99 : ℝ) • !₂[1, 1] := by
    ext i; fin_cases i <;> norm_num
  have := length_diag
  rw [h1, h2, norm_smul, norm_smul, length_anti, mul_div_mul_right _ _ this.ne']
  norm_num

/-- The projection to the line of `(1, -1)`. -/
noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ := S (1 / 2) (-1 / 2)

/-- **`lin.numeric.eg-two-lines`.** -/
theorem two_lines :
    -- three right sides, each with its only answer
    (∀ x, act A x = !₂[1.99, 1.99] ↔ x = !₂[1, 1]) ∧
    (∀ x, act A x = !₂[1.98, 2.00] ↔ x = !₂[0, 2]) ∧
    (∀ x, act A x = !₂[2.00, 1.98] ↔ x = !₂[2, 0]) ∧
    -- the change of the right side and of the answer
    ((!₂[1.98, 2.00] : EuclideanSpace ℝ (Fin 2)) = !₂[1.99, 1.99] + !₂[-0.01, 0.01]) ∧
    ‖(!₂[-0.01, 0.01] : EuclideanSpace ℝ (Fin 2))‖ /
      ‖(!₂[1.99, 1.99] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 199 ∧
    ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 1] = !₂[-1, 1]) ∧
    ‖(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ ∧
    -- eigenvalues, singular values, condition number
    act A !₂[1, 1] = (1.99 : ℝ) • !₂[1, 1] ∧ act A !₂[1, -1] = (0.01 : ℝ) • !₂[1, -1] ∧
    Aᵀ = A ∧ (∀ d : Dec (k := 1) A, d.σ 0 = 1.99 ∧ d.σ 1 = 0.01) ∧ ‖A‖ * ‖A⁻¹‖ = 199 ∧
    -- equality in the bound by the condition number
    ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 1]‖ / ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ =
      ‖A‖ * ‖A⁻¹‖ * (‖(!₂[-0.01, 0.01] : EuclideanSpace ℝ (Fin 2))‖ /
        ‖(!₂[1.99, 1.99] : EuclideanSpace ℝ (Fin 2))‖) := by
  have hdiff : (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - !₂[1, 1] = !₂[-1, 1] := by
    ext i; fin_cases i <;> norm_num
  refine ⟨answer ?_, answer ?_, answer ?_, ?_, change_length, hdiff, length_anti, ?_, ?_, ?_,
    fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [A, act_S]; norm_num
  · rw [A, act_S]; norm_num
  · rw [A, act_S]; norm_num
  · ext i; fin_cases i <;> norm_num
  · rw [A, (eigen _ _).1]; norm_num
  · rw [A, (eigen _ _).2]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · exact (norm_eq d).symm.trans norm_A
  · have := ((distance (k := 1) unit_A).2 d).1
    rw [norm_inv_A] at this
    exact this.trans (by norm_num)
  · rw [norm_A, norm_inv_A]; norm_num
  · rw [hdiff, length_anti, change_length, norm_A, norm_inv_A, div_self length_diag.ne']
    norm_num

/-- **`lin.numeric.eg-two-lines`, the nearest matrix that cannot be inverted.** `P` is the
orthogonal projection to the line of `(1, -1)`; subtracting `0.01 P` gives the matrix with all
entries `0.995`; it is not invertible, and no change of smaller norm does this. -/
theorem two_lines_nearest :
    (P * P = P ∧ Pᵀ = P ∧ act P !₂[1, 1] = 0 ∧ act P !₂[1, -1] = !₂[1, -1]) ∧
    A - (0.01 : ℝ) • P = !![0.995, 0.995; 0.995, 0.995] ∧
    ¬ IsUnit (A + -((0.01 : ℝ) • P)) ∧ ‖-((0.01 : ℝ) • P)‖ = 0.01 ∧
    IsLeast {t : ℝ | ∃ E, ¬ IsUnit (A + E) ∧ t = ‖E‖} 0.01 := by
  have e : A - (0.01 : ℝ) • P = !![0.995, 0.995; 0.995, 0.995] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, S] <;> norm_num
  have ns : ¬ IsUnit (A + -((0.01 : ℝ) • P)) := by
    rw [← sub_eq_add_neg, e, isUnit_iff_isUnit_det, det_fin_two_of]
    norm_num
  have nn : ‖-((0.01 : ℝ) • P)‖ = 0.01 := by
    rw [norm_neg, norm_smul, P, norm_S]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, e, ns, nn, ⟨_, ns, nn.symm⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, S] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [P, (eigen _ _).1]; norm_num
  · rw [P, (eigen _ _).2]; norm_num
  · obtain ⟨⟨d⟩, h⟩ := distance (k := 1) unit_A
    have := (h d).2.1.2
    rw [(h d).1, norm_inv_A] at this
    norm_num at this ⊢
    exact this

/-- The answers of the repeated step: each step divides the part along `(1, 1)` by `1.99` and
the part along `(1, -1)` by `0.01`. -/
lemma steps (k : ℕ) : (act A⁻¹)^[k] !₂[1, 0] =
    (1 / 2 * (1 / 1.99) ^ k : ℝ) • !₂[1, 1] + (1 / 2 * (1 / 0.01) ^ k : ℝ) • !₂[1, -1] := by
  induction k with
  | zero => ext i; fin_cases i <;> norm_num
  | succ k ih =>
    have h1 : act A⁻¹ !₂[1, 1] = (1 / 1.99 : ℝ) • !₂[1, 1] := by
      rw [inv_A, (eigen _ _).1]; norm_num
    have h2 : act A⁻¹ !₂[1, -1] = (1 / 0.01 : ℝ) • !₂[1, -1] := by
      rw [inv_A, (eigen _ _).2]; norm_num
    have add (x y : EuclideanSpace ℝ (Fin 2)) : act A⁻¹ (x + y) = act A⁻¹ x + act A⁻¹ y := by
      simp [act]
    rw [Function.iterate_succ_apply', ih, add, act_smul, act_smul, h1, h2, smul_smul, smul_smul,
      pow_succ, pow_succ, mul_assoc, mul_assoc]

/-- **`lin.numeric.eg-bad-matrix`.** -/
theorem bad_matrix :
    -- the eigenvalues are `1.99` and `0.01`, and `0.01` belongs to the line of `(1, -1)`
    (∀ t : ℝ, (∃ v, v ≠ 0 ∧ act A v = t • v) ↔ t = 1.99 ∨ t = 0.01) ∧
    (∀ v, act A v = (0.01 : ℝ) • v ↔ ∃ c : ℝ, v = c • !₂[1, -1]) ∧
    -- one step
    (∀ x, act A x = !₂[1, 0] ↔ x = (1 / 0.0199 : ℝ) • !₂[1, -0.99]) ∧
    |(1 / 0.0199 * 1 : ℝ) - 50.25| ≤ 0.005 ∧ |(1 / 0.0199 * (-0.99) : ℝ) - (-49.75)| ≤ 0.005 ∧
    ((1 / 0.0199 * (-0.99)) / (1 / 0.0199 * 1) : ℝ) = -0.99 ∧
    -- the two parts of `(1, 0)` and of the answer
    ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = (1 / 2 : ℝ) • !₂[1, 1] + (1 / 2 : ℝ) • !₂[1, -1]) ∧
    ((1 / 0.0199 : ℝ) • (!₂[1, -0.99] : EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 / 1.99 : ℝ) • !₂[1, 1] + (50 : ℝ) • !₂[1, -1]) ∧
    |(1 / 2 / 1.99 : ℝ) - 1 / 4| ≤ 0.002 ∧ (50 : ℝ) = 199 * (1 / 2 / 1.99) ∧
    -- after `k` steps the second part is `199 ^ k` times the first one
    (∀ k : ℕ, ∃ p : ℝ, 0 < p ∧
      (act A⁻¹)^[k] !₂[1, 0] = p • !₂[1, 1] + (199 ^ k * p) • !₂[1, -1]) := by
  have line (v) : act A v = (0.01 : ℝ) • v ↔ ∃ c : ℝ, v = c • !₂[1, -1] := by
    constructor
    · intro h
      rw [pair_eq v, A, act_S] at h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h0
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨c, rfl⟩
      rw [act_smul, A, (eigen _ _).2, smul_comm]
      norm_num
  have ne (t : ℝ) : (!₂[1, t] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simpa using congrFun (congrArg WithLp.ofLp h) 0
  refine ⟨fun t => ⟨?_, ?_⟩, line, answer ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num, ?_⟩
  · rintro ⟨v, v0, h⟩
    rw [pair_eq v, A, act_S] at h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp at h0 h1
    by_contra hc
    push Not at hc
    have s : v 0 + v 1 = 0 := by
      have : (1.99 - t) * (v 0 + v 1) = 0 := by linear_combination h0 + h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.1.symm)
    have d : v 0 - v 1 = 0 := by
      have : (0.01 - t) * (v 0 - v 1) = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.2.symm)
    apply v0
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  · rintro (rfl | rfl)
    · exact ⟨_, ne 1, by rw [A, (eigen _ _).1]; norm_num⟩
    · exact ⟨_, ne (-1), by rw [A, (eigen _ _).2]; norm_num⟩
  · rw [act_smul, A, act_S]
    ext i; fin_cases i <;> norm_num
  · rw [abs_le]; norm_num
  · rw [abs_le]; norm_num
  · ext i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num
  · rw [abs_le]; norm_num
  · intro k
    refine ⟨1 / 2 * (1 / 1.99) ^ k, by positivity, ?_⟩
    rw [steps]
    congr 2
    rw [mul_left_comm, ← mul_pow]
    norm_num

end Arche.Lessons.Next.C4Numeric.TwoLines
