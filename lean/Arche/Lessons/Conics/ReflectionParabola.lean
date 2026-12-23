import Mathlib.Geometry.Euclidean.PerpBisector
import Arche.Lessons.Conics.Reflection

/-!
# Parallel rays meet in the focus of a parabola
-/

namespace Arche.Lessons.Conics.ReflectionParabola
open EuclideanGeometry
open Arche.Lessons.Conics.Focal (Plane dist_sq infDist_line)
open Arche.Lessons.Conics.Reflection (opposite mirror_angle)

/-- The tangent `y₀y = 2f(x + x₀)` of the parabola at `P = (x₀, y₀)`. -/
def tangent (f : ℝ) (P : Plane) : AffineSubspace ℝ Plane where
  carrier := {X | P 1 * X 1 = 2 * f * (X 0 + P 0)}
  smul_vsub_vadd_mem' := by
    intro c X Y Z (hX : _ = _) (hY : _ = _) (hZ : _ = _)
    change _ = _
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination c * hX - c * hY + hZ

lemma mem_tangent {f : ℝ} {P X : Plane} : X ∈ tangent f P ↔ P 1 * X 1 = 2 * f * (X 0 + P 0) := Iff.rfl

/-- Step 1. The points with equal distances from `F` and `G` are those of the tangent. -/
lemma step_one {f : ℝ} {P : Plane} (hP : P 1 ^ 2 = 4 * f * P 0) (X : Plane) :
    dist X !₂[f, 0] = dist X !₂[-f, P 1] ↔ X ∈ tangent f P := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq, mem_tangent]
  constructor <;> intro e
  · linear_combination (1 / 2) * e + (1 / 2) * hP
  · linear_combination 2 * e - hP

/-- So the tangent is the perpendicular bisector of `F` and `G`, -/
lemma tangent_eq {f : ℝ} {P : Plane} (hP : P 1 ^ 2 = 4 * f * P 0) :
    tangent f P = AffineSubspace.perpBisector !₂[f, 0] !₂[-f, P 1] := by
  ext X
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq, step_one hP]

/-- and the reflection in it exchanges the two points. -/
lemma reflection_focus {f : ℝ} {P : Plane} (hP : P 1 ^ 2 = 4 * f * P 0) [Nonempty (tangent f P)] :
    reflection (tangent f P) !₂[f, 0] = !₂[-f, P 1] := by
  set F : Plane := !₂[f, 0]
  set G : Plane := !₂[-f, P 1]
  have hm : midpoint ℝ F G ∈ tangent f P := by
    rw [tangent_eq hP]; exact AffineSubspace.midpoint_mem_perpBisector F G
  have hv : (1 / 2 : ℝ) • (F - G) ∈ (tangent f P).directionᗮ := by
    apply Submodule.smul_mem
    rw [tangent_eq hP, AffineSubspace.direction_perpBisector, Submodule.orthogonal_orthogonal,
      ← neg_sub]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  have e : midpoint ℝ F G = (1 / 2 : ℝ) • (F + G) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  have r := reflection_orthogonal_vadd hm hv
  rw [e, vadd_eq_add, vadd_eq_add] at r
  convert r using 2 <;> module

/-- Step 2. Every other point of the tangent is nearer to the directrix than to `F`. -/
lemma step_two {f : ℝ} (hf : 0 < f) {P X : Plane} (hP : P 1 ^ 2 = 4 * f * P 0)
    (hX : X ∈ tangent f P) (ne : X ≠ P) :
    Metric.infDist X {Q : Plane | Q 0 = -f} < dist X !₂[f, 0] := by
  rw [(step_one hP X).mpr hX, infDist_line]
  have hX' := mem_tangent.mp hX
  have ny : X 1 - P 1 ≠ 0 := by
    intro y
    have y' : X 1 = P 1 := sub_eq_zero.mp y
    have x : X 0 = P 0 := by
      rw [y'] at hX'
      exact mul_left_cancel₀ (by positivity : 2 * f ≠ 0) (by linear_combination hP - hX')
    exact ne (by ext i; fin_cases i <;> simp [x, y'])
  rw [← abs_of_nonneg (dist_nonneg (x := X) (y := !₂[-f, P 1])), ← sq_lt_sq, dist_sq]
  have : 0 < (X 1 - P 1) ^ 2 := by positivity
  linarith

/-- geo.conics.reflection-parabola.proof. `G = (-f, y₀)` is the nearest point of the directrix to `P`. The
first clauses are (a), then comes (b). In the last clause `D = P + (s, 0)` is a point of the ray that comes in
parallel to the axis, and `X`, `2P - X` are the two directions of the tangent at `P`. -/
theorem reflection_parabola {f : ℝ} (hf : 0 < f) {P : Plane} (hP : P 1 ^ 2 = 4 * f * P 0) :
    let F : Plane := !₂[f, 0]
    let G : Plane := !₂[-f, P 1]
    let directrix : Set Plane := {Q | Q 0 = -f}
    (G ∈ directrix ∧ dist P G = Metric.infDist P directrix) ∧
    P ∈ tangent f P ∧
    (tangent f P : Set Plane) = {X | dist X F = dist X G} ∧
    (∃ _ : Nonempty (tangent f P), F ≠ G ∧ reflection (tangent f P) F = G ∧
      reflection (tangent f P) G = F) ∧
    (∀ X ∈ tangent f P, X ≠ P → Metric.infDist X directrix < dist X F) ∧
    ∀ X ∈ tangent f P, ∠ F P X = ∠ G P X ∧
      ∀ s : ℝ, 0 < s → ∠ F P X = ∠ (P + !₂[s, 0]) P ((2 : ℝ) • P - X) := by
  intro F G directrix
  have hPt : P ∈ tangent f P := by rw [mem_tangent]; linear_combination hP
  have inst : Nonempty (tangent f P) := ⟨⟨P, hPt⟩⟩
  have hr : reflection (tangent f P) F = G := reflection_focus hP
  have x0 : 0 ≤ P 0 := by
    by_contra! n
    nlinarith [sq_nonneg (P 1), mul_pos hf (neg_pos.mpr n)]
  refine ⟨⟨by simp [G, directrix], ?_⟩, hPt, ?_, ⟨inst, ?_, hr, ?_⟩, fun X hX ne => step_two hf hP hX ne,
    fun X hX => ?_⟩
  · rw [infDist_line, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq, sq_abs]; ring
  · ext X; exact (step_one hP X).symm
  · intro e
    have : f = -f := by simpa [F, G] using congrArg (· 0) e
    linarith
  · rw [← hr, reflection_reflection]
  · have eq : ∠ F P X = ∠ G P X := by rw [← hr, mirror_angle _ hPt hX]
    refine ⟨eq, fun s hs => ?_⟩
    rw [eq]
    apply opposite
    have pos : 0 < P 0 + f := by linarith
    -- `P` is between `G` and `D`.
    have g : G - P = !₂[-(P 0 + f), 0] := by ext i; fin_cases i <;> simp [G]; ring
    rw [angle, InnerProductGeometry.angle_eq_pi_iff, vsub_eq_sub, vsub_eq_sub, g, add_sub_cancel_left]
    refine ⟨fun z => ?_, -(s / (P 0 + f)), neg_neg_of_pos (by positivity), ?_⟩
    · have : -(P 0 + f) = 0 := by simpa using congrArg (· 0) z
      linarith
    · ext i; fin_cases i
      · simp; field_simp; ring
      · simp

end Arche.Lessons.Conics.ReflectionParabola
