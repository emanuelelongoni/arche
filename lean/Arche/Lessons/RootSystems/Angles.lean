import Arche.Lessons.RootSystems.Shared
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared InnerProductGeometry Real
namespace Arche.Lessons.RootSystems.Angles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E} (h : IsRootSystem Φ) {α β : E}

omit [InnerProductSpace ℝ E] in
lemma sq_pos' {x : E} (hx : x ≠ 0) : 0 < ‖x‖ := norm_pos_iff.2 hx

/-- `n(α, β) = 2 |α|/|β| cos θ`. -/
lemma n_eq_cos (hα : α ≠ 0) (hβ : β ≠ 0) :
    n α β = 2 * (‖α‖ / ‖β‖) * cos (angle α β) := by
  have h1 := sq_pos' hα
  have h2 := sq_pos' hβ
  rw [cos_angle, n, real_inner_self_eq_norm_sq]
  field_simp

/-- First half of Step 1: the product of the two integers is `4 cos² θ`. -/
lemma product (hα : α ≠ 0) (hβ : β ≠ 0) :
    n α β * n β α = 4 * cos (angle α β) ^ 2 := by
  have h1 := sq_pos' hα
  have h2 := sq_pos' hβ
  rw [n_eq_cos hα hβ, n_eq_cos hβ hα, angle_comm β α]
  field_simp
  ring

include h in
/-- Roots that are not opposite or equal are not on one line, so `cos² θ < 1`. -/
lemma cos_sq_lt (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α) :
    cos (angle α β) ^ 2 < 1 := by
  rw [sq_lt_one_iff_abs_lt_one]
  refine lt_of_le_of_ne (abs_cos_le_one _) fun h3 => ?_
  rw [cos_angle, abs_real_inner_div_norm_mul_norm_eq_one_iff] at h3
  obtain ⟨_, c, _, rfl⟩ := h3
  rcases h.reduced α hα c hβ with rfl | rfl
  · exact h1 (one_smul _ _)
  · exact h2 (by simp)

include h in
/-- Second half of Step 1: the product is one of `0, 1, 2, 3`. -/
lemma product_range (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α) :
    ∃ p q : ℤ, n α β = p ∧ n β α = q ∧ 0 ≤ p * q ∧ p * q ≤ 3 := by
  obtain ⟨p, hp⟩ := h.int β hβ α hα
  obtain ⟨q, hq⟩ := h.int α hα β hβ
  have h3 := product (h.ne_zero hα) (h.ne_zero hβ)
  have h4 := cos_sq_lt h hα hβ h1 h2
  rw [hp, hq] at h3
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · have : (0 : ℝ) ≤ p * q := by rw [h3]; positivity
    exact_mod_cast this
  · have : (p * q : ℝ) < 4 := by rw [h3]; linarith
    have : p * q < 4 := by exact_mod_cast this
    omega

/-- An angle is found from the double of its cosine. -/
lemma angle_of_cos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) (hc : cos (angle α β) = cos t) :
    angle α β = t :=
  injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨h0, h1⟩ hc

/-- One row of the table: the two integers, the angle, the ratio of the squares. -/
def Row (α β : E) (p q : ℝ) (θ : ℝ) (k : ℝ) : Prop :=
  n α β = p ∧ n β α = q ∧ angle α β = θ ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = k

/-- The quotient of the two integers is the quotient of the squares of the lengths. -/
lemma quotient (α β : E) : n α β * ‖β‖ ^ 2 = n β α * ‖α‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, n_mul, n_mul, real_inner_comm]

/-- A row follows from the two integers and the sign: positive case. -/
lemma row_pos (hα : α ≠ 0) (hβ : β ≠ 0) {k t : ℝ} (h1 : n α β = 1) (h2 : n β α = k)
    (h0 : 0 ≤ t) (ht : t ≤ π / 2) (hc : 4 * cos t ^ 2 = k) : Row α β 1 k t k := by
  have a1 := sq_pos' hα
  have b1 := sq_pos' hβ
  have h3 := product hα hβ
  have h4 := quotient α β
  refine ⟨h1, h2, angle_of_cos h0 (by linarith [pi_pos]) ?_, ?_⟩
  · have h5 : 0 < cos (angle α β) := by
      have := n_eq_cos hα hβ
      rw [h1] at this
      by_contra! h6
      have : 0 ≤ 2 * (‖α‖ / ‖β‖) := by positivity
      nlinarith
    have h6 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht⟩
    rw [h1, h2] at h3
    exact (sq_eq_sq₀ h5.le h6).1 (by linarith)
  · rw [h1, h2] at h4
    field_simp; linarith

/-- The rows with a negative sign follow from those for `α` and `-β`. -/
lemma row_neg {k t : ℝ} (hr : Row α (-β) 1 k t k) : Row α β (-1) (-k) (π - t) k := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  rw [n_neg_right] at h1
  rw [n_neg] at h2
  rw [angle_neg_right] at h3
  rw [norm_neg] at h4
  exact ⟨by linarith, by linarith, by linarith, h4⟩

/-- Step 2, the table. -/
theorem table (h : IsRootSystem Φ) (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α)
    (hl : ‖α‖ ≤ ‖β‖) :
    (n α β = 0 ∧ n β α = 0 ∧ angle α β = π / 2) ∨
    Row α β 1 1 (π / 3) 1 ∨ Row α β (-1) (-1) (2 * π / 3) 1 ∨
    Row α β 1 2 (π / 4) 2 ∨ Row α β (-1) (-2) (3 * π / 4) 2 ∨
    Row α β 1 3 (π / 6) 3 ∨ Row α β (-1) (-3) (5 * π / 6) 3 := by
  obtain ⟨p, q, hp, hq, h3, h4⟩ := product_range h hα hβ h1 h2
  have a0 := h.ne_zero hα
  have b0 := h.ne_zero hβ
  have a1 := sq_pos' a0
  have b1 := sq_pos' b0
  have h5 := quotient α β
  have c3 : 4 * cos (π / 3) ^ 2 = 1 := by rw [cos_pi_div_three]; norm_num
  have c4 : 4 * cos (π / 4) ^ 2 = 2 := by
    rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  have c6 : 4 * cos (π / 6) ^ 2 = 3 := by
    rw [cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num
  have pp := pi_pos
  by_cases hp0 : p = 0
  · left
    have h6 : n α β = 0 := by rw [hp, hp0]; norm_num
    have h7 := (n_eq_zero_iff b0).1 h6
    exact ⟨h6, (n_eq_zero_iff a0).2 (by rwa [real_inner_comm]),
      inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 h7⟩
  right
  -- the second integer is not smaller than the first in absolute value
  have h6 : p ^ 2 ≤ p * q := by
    have h7 : (p : ℝ) ^ 2 ≤ p * q := by
      rw [hp, hq] at h5
      have h8 : (0 : ℝ) ≤ p * q := by exact_mod_cast h3
      have h9 : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := by gcongr
      have h10 : (p : ℝ) ^ 2 * ‖β‖ ^ 2 = p * q * ‖α‖ ^ 2 := by linear_combination p * h5
      have h11 : (p : ℝ) ^ 2 * ‖β‖ ^ 2 ≤ p * q * ‖β‖ ^ 2 := by
        rw [h10]; gcongr
      exact le_of_mul_le_mul_right h11 (by positivity)
    exact_mod_cast h7
  have h7 : p = 1 ∨ p = -1 := by
    have : p ≤ 1 := by nlinarith
    have : -1 ≤ p := by nlinarith
    omega
  rcases h7 with rfl | rfl
  · have hq' : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have hp' : n α β = 1 := by rw [hp]; norm_num
    rcases hq' with rfl | rfl | rfl
    · left; exact row_pos a0 b0 hp' (by rw [hq]; norm_num) (by positivity) (by linarith) c3
    · right; right; left
      exact row_pos a0 b0 hp' (by rw [hq]; norm_num) (by positivity) (by linarith) c4
    · right; right; right; right; left
      exact row_pos a0 b0 hp' (by rw [hq]; norm_num) (by positivity) (by linarith) c6
  · have hq' : q = -1 ∨ q = -2 ∨ q = -3 := by omega
    have hp' : n α (-β) = 1 := by rw [n_neg_right, hp]; norm_num
    have b0' := neg_ne_zero.2 b0
    rcases hq' with rfl | rfl | rfl
    · right; left
      have := row_neg (row_pos a0 b0' hp' (by rw [n_neg, hq]; norm_num)
        (by positivity) (by linarith) c3)
      convert this using 1; ring
    · right; right; right; left
      have := row_neg (row_pos a0 b0' hp' (by rw [n_neg, hq]; norm_num)
        (by positivity) (by linarith) c4)
      convert this using 1; ring
    · right; right; right; right; right
      have := row_neg (row_pos a0 b0' hp' (by rw [n_neg, hq]; norm_num)
        (by positivity) (by linarith) c6)
      convert this using 1; ring

include h in
/-- Step 3 with `|α| ≤ |β|`. -/
lemma sub_mem_of_le (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α)
    (hl : ‖α‖ ≤ ‖β‖) (h3 : 0 < ⟪α, β⟫) : α - β ∈ Φ := by
  have h4 := (n_pos_iff (h.ne_zero hβ)).2 h3
  have h5 : n α β = 1 := by
    rcases table h hα hβ h1 h2 hl with h | h | h | h | h | h | h
    · exact absurd h.1 h4.ne'
    all_goals first | exact h.1 | (have := h.1; linarith)
  have h6 := h.refl_mem β hβ α hα
  rwa [s_apply, h5, one_smul] at h6

/-- Part (b), first half, without a condition on the lengths. -/
theorem sub_mem (h : IsRootSystem Φ) (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α)
    (h3 : 0 < ⟪α, β⟫) : α - β ∈ Φ := by
  rcases le_total ‖α‖ ‖β‖ with hl | hl
  · exact sub_mem_of_le h hα hβ h1 h2 hl h3
  · have := sub_mem_of_le h hβ hα h1.symm (fun h4 => h2 (by rw [h4, neg_neg])) hl
      (by rwa [real_inner_comm])
    simpa using h.neg_mem this

/-- Part (b), second half: `s_β α = α + β`, here from the first half for `-β`. -/
theorem add_mem (h : IsRootSystem Φ) (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α)
    (h3 : ⟪α, β⟫ < 0) : α + β ∈ Φ := by
  have := sub_mem h hα (h.neg_mem hβ) (fun h4 => h2 (by rw [← h4, neg_neg]))
    (fun h4 => h1 (neg_injective h4)) (by rw [inner_neg_right]; linarith)
  simpa using this

/-- Certifies grp.root-systems.angles.proof: the table (a) and part (b). -/
theorem angles (h : IsRootSystem Φ) (hα : α ∈ Φ) (hβ : β ∈ Φ) (h1 : β ≠ α) (h2 : β ≠ -α)
    (hl : ‖α‖ ≤ ‖β‖) :
    ((n α β = 0 ∧ n β α = 0 ∧ angle α β = π / 2) ∨
      Row α β 1 1 (π / 3) 1 ∨ Row α β (-1) (-1) (2 * π / 3) 1 ∨
      Row α β 1 2 (π / 4) 2 ∨ Row α β (-1) (-2) (3 * π / 4) 2 ∨
      Row α β 1 3 (π / 6) 3 ∨ Row α β (-1) (-3) (5 * π / 6) 3) ∧
    (0 < ⟪α, β⟫ → α - β ∈ Φ) ∧ (⟪α, β⟫ < 0 → α + β ∈ Φ) :=
  ⟨table h hα hβ h1 h2 hl, sub_mem h hα hβ h1 h2, add_mem h hα hβ h1 h2⟩

end Arche.Lessons.RootSystems.Angles
