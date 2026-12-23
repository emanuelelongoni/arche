import Arche.Lessons.Conics.Reflection

/-!
# Perpendiculars from a focus to the tangents of an ellipse

The foot of the perpendicular is Mathlib's `orthogonalProjection` to the tangent, and the distance from a
line is `Metric.infDist`.
-/

namespace Arche.Lessons.Conics.Feet
open EuclideanGeometry
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.Reflection

/-- Step 1. The foot is the midpoint of `F₁` and its mirror image, and `0` is the midpoint of the foci. -/
lemma step_one {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : Plane} (hP : P ∈ ellipse a b) [Nonempty (tangent a b P)] :
    ‖(orthogonalProjection (tangent a b P) !₂[c, 0] : Plane)‖ = a := by
  obtain ⟨N, hN⟩ : ∃ N : Plane, N = orthogonalProjection (tangent a b P) !₂[c, 0] := ⟨_, rfl⟩
  rw [← hN]
  have opp : (!₂[c, 0] : Plane) = -!₂[-c, 0] := by ext i; fin_cases i <;> simp
  have half : N = (1 / 2 : ℝ) • (reflection (tangent a b P) !₂[c, 0] - !₂[-c, 0]) := by
    rw [reflection_eq, ← hN]
    nth_rw 1 [opp]
    module
  have len := (step_four hb hab hc hc2 hP).2.1
  rw [half, norm_smul, ← dist_eq_norm, dist_comm, len, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The number `k` of the second step. -/
noncomputable def k (a b : ℝ) (P : Plane) : ℝ := P 0 ^ 2 / a ^ 4 + P 1 ^ 2 / b ^ 4

/-- The distance of a point from the tangent. -/
lemma distance {a b : ℝ} {P : Plane} (hk : 0 < k a b P) (X : Plane) :
    Metric.infDist X (tangent a b P) = |h a b P X - 1| / √(k a b P) := by
  let n : Plane := !₂[P 0 / a ^ 2, P 1 / b ^ 2]
  have hn : ‖n‖ = √(k a b P) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [n, k, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp; ring
  have inn (Y : Plane) : inner ℝ n Y = h a b P Y := by
    simp [n, h, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have pos : 0 < √(k a b P) := Real.sqrt_pos.mpr hk
  -- The foot of the perpendicular.
  let Y : Plane := X - ((h a b P X - 1) / k a b P) • n
  have hY : Y ∈ tangent a b P := by
    rw [mem_tangent, ← inn, inner_sub_right, inner_smul_right, inn, real_inner_self_eq_norm_sq, hn,
      Real.sq_sqrt hk.le, div_mul_cancel₀ _ hk.ne']
    ring
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hY).trans (le_of_eq ?_)
    have : X - Y = ((h a b P X - 1) / k a b P) • n := by simp [Y]
    rw [dist_eq_norm, this, norm_smul, hn, Real.norm_eq_abs, abs_div, abs_of_pos hk]
    nth_rw 1 [← Real.sq_sqrt hk.le]
    field_simp
  · refine (Metric.le_infDist ⟨Y, hY⟩).2 fun Z hZ => ?_
    have hZ' : h a b P Z = 1 := hZ
    rw [div_le_iff₀ pos, dist_eq_norm, mul_comm, ← hn, ← hZ', ← inn, ← inn, ← inner_sub_right]
    exact abs_real_inner_le_norm n (X - Z)

/-- Step 2. -/
lemma step_two {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : Plane} (hP : P ∈ ellipse a b) :
    Metric.infDist !₂[c, 0] (tangent a b P) * Metric.infDist !₂[-c, 0] (tangent a b P) = b ^ 2 := by
  have ha : 0 < a := hb.trans_le hab
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have hk : 0 < k a b P := by
    have : P 0 ≠ 0 ∨ P 1 ≠ 0 := by
      by_contra! H
      simp [H.1, H.2] at hP'
    unfold k
    rcases this with n | n <;> positivity
  have h1 : h a b P !₂[c, 0] < 1 := step_three hb hab hc2 rfl hP
  have h2 : h a b P !₂[-c, 0] < 1 := step_three hb hab hc2 (by ring) hP
  rw [distance hk, distance hk, abs_of_neg (by linarith), abs_of_neg (by linarith),
    div_mul_div_comm, Real.mul_self_sqrt hk.le]
  have prod : -(h a b P !₂[c, 0] - 1) * -(h a b P !₂[-c, 0] - 1) = 1 - c ^ 2 * P 0 ^ 2 / a ^ 4 := by
    simp [h]; ring
  have key : b ^ 2 * k a b P = 1 - c ^ 2 * P 0 ^ 2 / a ^ 4 := by
    have y : P 1 ^ 2 / b ^ 2 = 1 - P 0 ^ 2 / a ^ 2 := by linarith
    calc b ^ 2 * k a b P = b ^ 2 * P 0 ^ 2 / a ^ 4 + P 1 ^ 2 / b ^ 2 := by
          unfold k; field_simp
      _ = b ^ 2 * P 0 ^ 2 / a ^ 4 + 1 - P 0 ^ 2 / a ^ 2 := by rw [y]; ring
      _ = 1 - c ^ 2 * P 0 ^ 2 / a ^ 4 := by rw [hc2]; field_simp; ring
  rw [prod, ← key, mul_div_cancel_right₀ _ hk.ne']

/-- x.geo.conics.feet.solution. Both parts. -/
theorem feet {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {P : Plane}
    (hP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1) :
    let c := √(a ^ 2 - b ^ 2)
    (∃ _ : Nonempty (tangent a b P),
      (orthogonalProjection (tangent a b P) !₂[c, 0] : Plane) ∈ Metric.sphere (0 : Plane) a) ∧
    Metric.infDist !₂[c, 0] (tangent a b P) * Metric.infDist !₂[-c, 0] (tangent a b P) = b ^ 2 := by
  intro c
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨⟨⟨⟨P, self_mem hP⟩⟩, ?_⟩, step_two hb hab hc2 hP⟩
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP⟩⟩
  rw [mem_sphere_zero_iff_norm]
  exact step_one hb hab hc hc2 hP

end Arche.Lessons.Conics.Feet
