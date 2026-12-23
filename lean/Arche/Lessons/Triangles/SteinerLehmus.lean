import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Triangles.SteinerLehmus
open EuclideanGeometry RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The bisector of the angle at `A` ends in the point `W` of the side `BC`. -/
def EndsIn (A B C W : V) : Prop := W ∈ segment ℝ B C ∧ ∠ B A W = ∠ W A C

/-- In a triangle the two vectors from `A` are not parallel. -/
lemma inner_lt {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) :
    ⟪B - A, C - A⟫ < ‖B - A‖ * ‖C - A‖ := by
  refine lt_of_le_of_ne (real_inner_le_norm _ _) fun e => ?_
  have n : B - A ≠ 0 := by
    intro h
    apply tri
    rw [sub_eq_zero.mp h]
    simpa using collinear_pair ℝ A C
  rw [inner_eq_norm_mul_iff_real] at e
  apply tri
  rw [collinear_iff_of_mem (p₀ := A) (by simp)]
  refine ⟨B - A, ?_⟩
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨‖p - A‖ / ‖B - A‖, ?_⟩
    have h : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr n
    rw [vadd_eq_add, ← sub_eq_iff_eq_add]
    apply smul_right_injective V h
    simp only
    rw [smul_smul, mul_div_cancel₀ _ h, e]

lemma ne_left {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) : 0 < ‖B - A‖ ∧ 0 < ‖C - A‖ := by
  constructor <;> rw [norm_pos_iff, sub_ne_zero] <;> rintro rfl <;> apply tri
  · simpa using collinear_pair ℝ B C
  · rw [Set.pair_comm]; simpa using collinear_pair ℝ C B

/-- The sum `bU + cV` of two vectors of the same length, seen from `A`. -/
def diagonal (A B C : V) : V := ‖C - A‖ • (B - A) + ‖B - A‖ • (C - A)

/-- Step 1. The square of the length of the diagonal. -/
lemma diagonal_sq (A B C : V) : ‖diagonal A B C‖^2 =
    ‖B - A‖ * ‖C - A‖ * ((‖C - A‖ + ‖B - A‖)^2 - ‖C - B‖^2) := by
  have cosine : ‖C - B‖^2 = ‖C - A‖^2 - 2 * ⟪C - A, B - A⟫ + ‖B - A‖^2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  rw [cosine, diagonal, norm_add_sq_real, norm_smul, norm_smul, norm_norm, norm_norm,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  ring

/-- Equal angles with `Y`, in terms of inner products. -/
lemma equal_angles {u v : V} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (y : V) :
    InnerProductGeometry.angle u y = InnerProductGeometry.angle y v ↔
      ‖v‖ * ⟪u, y⟫ = ‖u‖ * ⟪v, y⟫ := by
  rw [InnerProductGeometry.angle_comm y v]
  by_cases h : y = 0
  · simp [h]
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr h
  have r : InnerProductGeometry.angle u y = InnerProductGeometry.angle v y ↔
      ⟪u, y⟫ / (‖u‖ * ‖y‖) = ⟪v, y⟫ / (‖v‖ * ‖y‖) := by
    rw [← InnerProductGeometry.cos_angle, ← InnerProductGeometry.cos_angle]
    exact ⟨fun e => by rw [e], fun e => Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ e⟩
  rw [r, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro e
    apply mul_right_cancel₀ hy.ne'
    linear_combination e
  · intro e
    linear_combination ‖y‖ * e

/-- The point `(bB + cC)/(b + c)` as a point of the segment. -/
lemma diagonal_point (A B C : V) (s : ‖C - A‖ + ‖B - A‖ ≠ 0) :
    A + (‖C - A‖ + ‖B - A‖)⁻¹ • diagonal A B C =
      (‖C - A‖ / (‖C - A‖ + ‖B - A‖)) • B + (‖B - A‖ / (‖C - A‖ + ‖B - A‖)) • C := by
  unfold diagonal
  match_scalars <;> field_simp
  ring

/-- Step 1. The bisector ends exactly in the point `(bB + cC)/(b + c)`: the diagonal `bU + cV`
of the rhombus makes equal angles with `U` and `V`, and no other point of the side does. -/
lemma endsIn_iff {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) (W : V) :
    EndsIn A B C W ↔ W = A + (‖C - A‖ + ‖B - A‖)⁻¹ • diagonal A B C := by
  obtain ⟨hc, hb⟩ := ne_left tri
  have g := inner_lt tri
  have s : 0 < ‖C - A‖ + ‖B - A‖ := by positivity
  -- The condition for the point with the weights `x`, `y`.
  have key (x y : ℝ) (h : x + y = 1) :
      ∠ B A (x • B + y • C) = ∠ (x • B + y • C) A C ↔ x * ‖B - A‖ = y * ‖C - A‖ := by
    have e : x • B + y • C - A = x • (B - A) + y • (C - A) := by
      obtain rfl : x = 1 - y := by linarith
      module
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, equal_angles hc hb, e, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (B - A) (C - A), ← sub_eq_zero, ← sub_eq_zero (a := x * _)]
    rw [show ∀ p q r : ℝ, q * (x * p^2 + y * r) - p * (x * r + y * q^2) =
      (x * p - y * q) * (p * q - r) by intros; ring, mul_eq_zero,
      or_iff_left (sub_pos.mpr g).ne']
  rw [diagonal_point A B C s.ne']
  constructor
  · rintro ⟨⟨x, y, hx, hy, h, rfl⟩, a⟩
    have k := (key x y h).mp a
    have ey : y = ‖B - A‖ / (‖C - A‖ + ‖B - A‖) := by
      rw [eq_div_iff s.ne']; linear_combination ‖B - A‖ * h - k
    have ex : x = ‖C - A‖ / (‖C - A‖ + ‖B - A‖) := by
      rw [eq_div_iff s.ne']; linear_combination ‖C - A‖ * h + k
    rw [← ex, ← ey]
  · rintro rfl
    have h : ‖C - A‖ / (‖C - A‖ + ‖B - A‖) + ‖B - A‖ / (‖C - A‖ + ‖B - A‖) = 1 := by
      rw [← add_div, div_self s.ne']
    exact ⟨⟨_, _, by positivity, by positivity, h, rfl⟩, (key _ _ h).mpr (by ring)⟩

/-- (a) -/
lemma length_sq {A B C W : V} (tri : ¬ Collinear ℝ {A, B, C}) (h : EndsIn A B C W) :
    dist A W ^ 2 = dist C A * dist A B -
      dist B C ^ 2 * (dist C A * dist A B) / (dist C A + dist A B)^2 := by
  obtain ⟨hc, hb⟩ := ne_left tri
  have s : 0 < ‖C - A‖ + ‖B - A‖ := by positivity
  rw [(endsIn_iff tri W).mp h, dist_self_add_right, norm_smul, mul_pow, diagonal_sq,
    norm_inv, Real.norm_of_nonneg s.le, dist_eq_norm C A, dist_comm A B, dist_eq_norm B A,
    dist_comm B C, dist_eq_norm C B]
  field_simp

lemma rotate {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) : ¬ Collinear ℝ {B, C, A} := by
  intro h; apply tri
  convert h using 1
  ext x; simp; tauto

/-- (b), from the squares: from the larger product less is subtracted. -/
lemma compare {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a < b) :
    c * a - b^2 * (c * a) / (c + a)^2 < b * c - a^2 * (b * c) / (b + c)^2 := by
  have e1 : b^2 * (c * a) / (c + a)^2 = a * b * c * (b / (a + c)^2) := by
    rw [add_comm a c]; ring
  have e2 : a^2 * (b * c) / (b + c)^2 = a * b * c * (a / (b + c)^2) := by ring
  have q : a / (b + c)^2 < b / (a + c)^2 := by
    apply div_lt_div₀ h _ hb.le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have m : c * a < b * c := by nlinarith
  rw [e1, e2]
  have := mul_lt_mul_of_pos_left q (show 0 < a * b * c by positivity)
  linarith

/-- (b) for the triangle: `U` is the end of the bisector at `A` and `W` that of the one at `B`. -/
lemma longer {A B C U W : V} (tri : ¬ Collinear ℝ {A, B, C}) (hU : EndsIn A B C U)
    (hW : EndsIn B C A W) (h : dist B C < dist C A) : dist B W < dist A U := by
  have t2 := rotate tri
  have ha : 0 < dist B C := by rw [dist_comm, dist_eq_norm]; exact (ne_left t2).1
  have hc : 0 < dist A B := by rw [dist_comm, dist_eq_norm]; exact (ne_left tri).1
  have hb : 0 < dist C A := by rw [dist_eq_norm]; exact (ne_left tri).2
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [length_sq tri hU, length_sq t2 hW]
  exact compare ha hb hc h

/-- geo.triangles.steiner-lehmus.proof. In every inner product space, so in the plane. -/
theorem steiner_lehmus (A B C : V) (tri : ¬ Collinear ℝ {A, B, C}) :
    (∃! U, EndsIn A B C U) ∧ (∃! W, EndsIn B C A W) ∧
    ∀ U W, EndsIn A B C U → EndsIn B C A W →
      dist A U ^ 2 = dist C A * dist A B -
        dist B C ^ 2 * (dist C A * dist A B) / (dist C A + dist A B)^2 ∧
      (dist B C < dist C A → dist B W < dist A U) ∧
      (dist A U = dist B W → dist B C = dist C A) := by
  have t2 := rotate tri
  refine ⟨⟨_, (endsIn_iff tri _).mpr rfl, fun X h => (endsIn_iff tri X).mp h⟩,
    ⟨_, (endsIn_iff t2 _).mpr rfl, fun X h => (endsIn_iff t2 X).mp h⟩, fun U W hU hW => ?_⟩
  refine ⟨length_sq tri hU, longer tri hU hW, fun e => ?_⟩
  rcases lt_trichotomy (dist B C) (dist C A) with h | h | h
  · exact absurd e (longer tri hU hW h).ne'
  · exact h
  · -- Exchange the letters `A` and `B`.
    have swap {X Y Z T : V} (k : EndsIn X Y Z T) : EndsIn X Z Y T :=
      ⟨segment_symm ℝ Y Z ▸ k.1, by rw [angle_comm Z X T, angle_comm T X Y]; exact k.2.symm⟩
    have t3 : ¬ Collinear ℝ {B, A, C} := by rwa [Set.insert_comm]
    have := longer t3 (swap hW) (swap hU) (by rwa [dist_comm A C, dist_comm C B])
    exact absurd e this.ne

end Arche.Lessons.Triangles.SteinerLehmus
