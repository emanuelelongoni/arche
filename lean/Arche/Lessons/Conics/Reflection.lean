import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic
import Arche.Lessons.Conics.Focal

/-!
# A ray from one focus of an ellipse goes to the other

The mirror image is Mathlib's `EuclideanGeometry.reflection` in the tangent, and angles are Mathlib's
unoriented angles.
-/

namespace Arche.Lessons.Conics.Reflection
open EuclideanGeometry
open Arche.Lessons.Conics.Focal (Plane ellipse)

/-- The left side of the equation of the tangent at `P`. -/
noncomputable def h (a b : ℝ) (P X : Plane) : ℝ := P 0 * X 0 / a ^ 2 + P 1 * X 1 / b ^ 2

/-- The tangent at `P`. -/
noncomputable def tangent (a b : ℝ) (P : Plane) : AffineSubspace ℝ Plane where
  carrier := {X | P 0 * X 0 / a ^ 2 + P 1 * X 1 / b ^ 2 = 1}
  smul_vsub_vadd_mem' := by
    intro c X Y Z (hX : _ = _) (hY : _ = _) (hZ : _ = _)
    change _ = _
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination c * hX - c * hY + hZ

lemma mem_tangent {a b : ℝ} {P X : Plane} : X ∈ tangent a b P ↔ h a b P X = 1 := Iff.rfl

lemma self_mem {a b : ℝ} {P : Plane} (hP : P ∈ ellipse a b) : P ∈ tangent a b P := by
  have : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  rw [mem_tangent, h]
  linear_combination this

/-- The function `q`. -/
noncomputable def q (a b : ℝ) (X : Plane) : ℝ := X 0 ^ 2 / a ^ 2 + X 1 ^ 2 / b ^ 2

/-- Step 1. Every other point of the tangent has `q X > 1`. -/
lemma step_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P X : Plane} (hP : P ∈ ellipse a b)
    (hX : X ∈ tangent a b P) (ne : X ≠ P) : 1 < q a b X := by
  have h1 : q a b P = 1 := hP
  have h2 : h a b P P = 1 := self_mem hP
  have h3 : h a b P X = 1 := hX
  have expand : q a b X = q a b P + q a b (X - P) := by
    have : q a b X = q a b P + q a b (X - P) + 2 * (h a b P X - h a b P P) := by
      simp only [q, h, PiLp.sub_apply]; ring
    rw [this, h2, h3]; ring
  have pos : 0 < q a b (X - P) := by
    have : X 0 - P 0 ≠ 0 ∨ X 1 - P 1 ≠ 0 := by
      by_contra! H
      exact ne (by ext i; fin_cases i <;> simp <;> linarith [H.1, H.2])
    simp only [q, PiLp.sub_apply]
    rcases this with n | n <;> positivity
  linarith

/-- The distance between the centre and a focus. -/
lemma norm_focus {c x : ℝ} (hc : 0 ≤ c) (hx : x ^ 2 = c ^ 2) : ‖(!₂[x, 0] : Plane)‖ = c := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, hx, Real.sqrt_sq hc]

/-- The sum of the two distances. -/
noncomputable def σ (c : ℝ) (X : Plane) : ℝ := dist X !₂[c, 0] + dist X !₂[-c, 0]

/-- Step 2. Every point with `q X > 1` has a sum of distances larger than `2a`. -/
lemma step_two {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {X : Plane} (hX : 1 < q a b X) : 2 * a < σ c X := by
  have ha : 0 < a := hb.trans_le hab
  have hca : c < a := by nlinarith [mul_pos hb hb]
  have h0 : 0 < q a b X := by linarith
  set t : ℝ := (√(q a b X))⁻¹ with ht
  have s1 : 1 < √(q a b X) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := inv_lt_one_of_one_lt₀ s1
  have on : t • X ∈ ellipse a b := by
    have t2 : t ^ 2 * q a b X = 1 := by
      rw [ht, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    change _ = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← t2, q]; ring
  have sum : σ c (t • X) = 2 * a := (Focal.step_one hb hab hc hc2 on).2.2
  -- The function `σ` is convex along the segment from `0` to `X`.
  have conv (F : Plane) : dist (t • X) F ≤ (1 - t) * ‖F‖ + t * dist X F := by
    have e : t • X - F = t • (X - F) - (1 - t) • F := by module
    rw [dist_eq_norm, dist_eq_norm, e]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg (by linarith)]
    ring
  have c1 := conv !₂[c, 0]
  have c2 := conv !₂[-c, 0]
  rw [norm_focus hc rfl] at c1
  rw [norm_focus hc (by ring)] at c2
  have bound : 2 * a ≤ (1 - t) * (2 * c) + t * σ c X := by
    rw [← sum]; unfold σ; linarith
  have : (1 - t) * (2 * c) < (1 - t) * (2 * a) := by
    apply mul_lt_mul_of_pos_left <;> linarith
  exact lt_of_mul_lt_mul_left (by linarith : t * (2 * a) < t * σ c X) t0.le

/-- Step 3. For both foci the left side of the equation of the tangent is less than `1`. -/
lemma step_three {a b c x : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    (hx : x ^ 2 = c ^ 2) {P : Plane} (hP : P ∈ ellipse a b) : h a b P !₂[x, 0] < 1 := by
  have ha : 0 < a := hb.trans_le hab
  have cauchy (X : Plane) : h a b P X ^ 2 ≤ q a b P * q a b X := by
    have : q a b P * q a b X - h a b P X ^ 2 = ((P 0 * X 1 - P 1 * X 0) / (a * b)) ^ 2 := by
      simp only [q, h]; field_simp; ring
    linarith [sq_nonneg ((P 0 * X 1 - P 1 * X 0) / (a * b))]
  have hq : q a b !₂[x, 0] < 1 := by
    have : q a b !₂[x, 0] = c ^ 2 / a ^ 2 := by simp [q, hx]
    rw [this, div_lt_one (by positivity)]
    nlinarith [mul_pos hb hb]
  have h1 : q a b P = 1 := hP
  have := cauchy !₂[x, 0]
  rw [h1, one_mul] at this
  nlinarith

/-- The function `h` is affine on a segment. -/
lemma h_lineMap (a b : ℝ) (P X Y : Plane) (s : ℝ) :
    h a b P (AffineMap.lineMap X Y s) = (1 - s) * h a b P X + s * h a b P Y := by
  simp only [h, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The point of the tangent halfway between `X` and its mirror image is the foot of the perpendicular. -/
lemma reflection_eq (l : AffineSubspace ℝ Plane) [Nonempty l] (X : Plane) :
    reflection l X = (2 : ℝ) • (orthogonalProjection l X : Plane) - X := by
  rw [reflection_apply', vsub_eq_sub, vadd_eq_add]; module

/-- Step 4. -/
lemma step_four {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : Plane} (hP : P ∈ ellipse a b) [Nonempty (tangent a b P)] :
    P ∈ segment ℝ (!₂[-c, 0] : Plane) (reflection (tangent a b P) !₂[c, 0]) ∧
    dist (!₂[-c, 0] : Plane) (reflection (tangent a b P) !₂[c, 0]) = 2 * a ∧
    1 < h a b P (reflection (tangent a b P) !₂[c, 0]) := by
  have ha : 0 < a := hb.trans_le hab
  set F₁ : Plane := !₂[c, 0]
  set F₂ : Plane := !₂[-c, 0]
  set F' := reflection (tangent a b P) F₁ with hF'
  have h1 : h a b P F₁ < 1 := step_three hb hab hc2 rfl hP
  have h2 : h a b P F₂ < 1 := step_three hb hab hc2 (by ring) hP
  have mid : h a b P F' = 2 - h a b P F₁ := by
    have on : h a b P (orthogonalProjection (tangent a b P) F₁) = 1 :=
      mem_tangent.mp (orthogonalProjection_mem (s := tangent a b P) F₁)
    rw [hF', reflection_eq]
    simp only [h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at on ⊢
    linear_combination 2 * on
  have h3 : 1 < h a b P F' := by linarith
  -- The segment meets the tangent.
  let s := (1 - h a b P F₂) / (h a b P F' - h a b P F₂)
  have den : 0 < h a b P F' - h a b P F₂ := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith) den.le
  have s1 : s ≤ 1 := by rw [div_le_one den]; linarith
  let X₀ : Plane := AffineMap.lineMap F₂ F' s
  have on₀ : X₀ ∈ tangent a b P := by
    rw [mem_tangent, h_lineMap]
    have : s * (h a b P F' - h a b P F₂) = 1 - h a b P F₂ := div_mul_cancel₀ _ den.ne'
    linear_combination this
  have seg : X₀ ∈ segment ℝ F₂ F' := by
    rw [segment_eq_image_lineMap]; exact ⟨s, ⟨s0, s1⟩, rfl⟩
  have mirror {X : Plane} (hX : X ∈ tangent a b P) : dist X F' = dist X F₁ :=
    dist_reflection_eq_of_mem _ hX _
  have e₀ : σ c X₀ = dist F₂ F' := by
    change dist X₀ F₁ + dist X₀ F₂ = _
    rw [← mirror on₀, ← dist_add_dist_of_mem_segment seg, dist_comm F₂, add_comm]
  have eP : dist P F₁ + dist P F₂ = 2 * a := (Focal.step_one hb hab hc hc2 hP).2.2
  have le : dist F₂ F' ≤ 2 * a := by
    rw [← eP, ← mirror (self_mem hP)]
    linarith [dist_triangle F₂ P F', dist_comm F₂ P]
  -- By (a) the meeting point is `P`.
  have eq : X₀ = P := by
    by_contra n
    have := step_two hb hab hc hc2 (step_one ha hb hP on₀ n)
    linarith
  refine ⟨eq ▸ seg, ?_, h3⟩
  rw [← e₀, eq]; exact eP

/-- Vertical angles: if `P` is between `A` and `B`, then `PA` has the same angle with one direction of a line
through `P` as `PB` has with the other. -/
lemma opposite {A B P : Plane} (hp : ∠ A P B = Real.pi) (X : Plane) :
    ∠ A P X = ∠ B P ((2 : ℝ) • P - X) := by
  by_cases ne : X = P
  · have : (2 : ℝ) • P - P = P := by module
    rw [ne, this, angle_self_right, angle_self_right]
  · refine angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hp (Sbtw.angle₁₂₃_eq_pi ⟨?_, ?_, ?_⟩)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
    · exact fun e => ne e.symm
    · intro e
      apply ne
      have : X = (2 : ℝ) • P - ((2 : ℝ) • P - X) := by module
      rw [this, ← e]; module

/-- A reflection in a line through `P` keeps the angle with the line. -/
lemma mirror_angle (l : AffineSubspace ℝ Plane) [Nonempty l] {P X : Plane} (hP : P ∈ l) (hX : X ∈ l)
    (A : Plane) : ∠ (reflection l A) P X = ∠ A P X := by
  have h := (reflection l).toAffineIsometry.angle_map A P X
  change ∠ (reflection l A) (reflection l P) (reflection l X) = _ at h
  rwa [(reflection_eq_self_iff P).mpr hP, (reflection_eq_self_iff X).mpr hX] at h

/-- geo.conics.reflection.proof. Part (a), both assertions of (b), and the equal angles: `X` and `2P - X` are
the two directions of the tangent at `P`. -/
theorem reflection_ellipse {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {P : Plane}
    (hP : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1) :
    let c := √(a ^ 2 - b ^ 2)
    let F₁ : Plane := !₂[c, 0]
    let F₂ : Plane := !₂[-c, 0]
    (∀ X ∈ tangent a b P, X ≠ P → 2 * a < dist X F₁ + dist X F₂) ∧
    ∃ _ : Nonempty (tangent a b P),
      P ∈ segment ℝ F₂ (reflection (tangent a b P) F₁) ∧
      dist F₂ (reflection (tangent a b P) F₁) = 2 * a ∧
      ∀ X ∈ tangent a b P, ∠ F₁ P X = ∠ F₂ P ((2 : ℝ) • P - X) := by
  intro c F₁ F₂
  have ha : 0 < a := hb.trans_le hab
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hP' : P ∈ ellipse a b := hP
  refine ⟨fun X hX ne => step_two hb hab hc hc2 (step_one ha hb hP' hX ne), ⟨⟨P, self_mem hP'⟩⟩, ?_⟩
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP'⟩⟩
  obtain ⟨seg, len, side⟩ := step_four hb hab hc hc2 hP'
  refine ⟨seg, len, fun X hX => ?_⟩
  have on : h a b P P = 1 := self_mem hP'
  have between : Sbtw ℝ F₂ P (reflection (tangent a b P) F₁) := by
    refine ⟨mem_segment_iff_wbtw.mp seg, fun e => ?_, fun e => ?_⟩
    · have h2 : h a b P F₂ < 1 := step_three hb hab hc2 (by ring) hP'
      rw [← e, on] at h2; exact lt_irrefl _ h2
    · rw [← e, on] at side; exact lt_irrefl _ side
  rw [← mirror_angle _ (self_mem hP') hX F₁]
  exact opposite (by rw [angle_comm]; exact between.angle₁₂₃_eq_pi) X

end Arche.Lessons.Conics.Reflection
