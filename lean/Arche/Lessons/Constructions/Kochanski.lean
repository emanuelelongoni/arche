import Arche.Lessons.Constructions.Fold
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Analysis.Real.Pi.Bounds

/-! The construction of Kochański: a segment of nearly the length π. -/

noncomputable section
namespace Arche.Lessons.Constructions.Kochanski

open Fold EuclideanGeometry
open scoped InnerProductSpace

/-- The figure: a circle of radius 1 with centre `O` and diameter `AB`, a point `C` of the tangent
at `A` with `∠ AOC = 30°`, and `D` on the ray from `C` through `A` with `CD = 3`. -/
structure Figure (O A B C D : Plane) : Prop where
  radius : dist O A = 1
  diameter : midpoint ℝ A B = O
  tangent : ⟪C - A, O - A⟫_ℝ = 0
  angle : ∠ A O C = Real.pi / 6
  ray : ∃ r : ℝ, 0 ≤ r ∧ D = C + r • (A - C)
  length : dist C D = 3

variable {O A B C D : Plane}

lemma three : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)

/-- The leg `AC` of the right triangle `OAC`. -/
lemma leg (h : Figure O A B C D) : ‖A - C‖ = 1 / √3 := by
  have n : ‖A - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact h.radius
  have o : ⟪A - O, C - A⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub O A, inner_neg_right, h.tangent, neg_zero]
  have t := InnerProductGeometry.tan_angle_add_mul_norm_of_inner_eq_zero o
    (.inl (by rw [← norm_ne_zero_iff, n]; norm_num))
  have a : InnerProductGeometry.angle (A - O) (A - O + (C - A)) = Real.pi / 6 := by
    rw [show A - O + (C - A) = C - O by abel]
    exact h.angle
  rw [a, n, mul_one, Real.tan_pi_div_six] at t
  rw [norm_sub_rev, ← t]

/-- `A` lies between `C` and `D`, and `AD = 3 - 1/√3`. -/
lemma other_leg (h : Figure O A B C D) :
    ∃ s : ℝ, 0 < s ∧ D - A = s • (A - C) ∧ ‖D - A‖ = 3 - 1 / √3 := by
  obtain ⟨r, r0, hD⟩ := h.ray
  have pos : 0 < √3 := by positivity
  have small : 1 / √3 < 3 := by
    rw [div_lt_iff₀ pos]; nlinarith [three]
  have l : r * (1 / √3) = 3 := by
    have := h.length
    rwa [dist_eq_norm, hD, sub_add_cancel_left, norm_neg, norm_smul, leg h,
      Real.norm_of_nonneg r0] at this
  have big : 1 < r := by
    by_contra! r1
    have : r * (1 / √3) ≤ 1 * (1 / √3) := by gcongr
    linarith
  have e : D - A = (r - 1) • (A - C) := by rw [hD]; module
  refine ⟨r - 1, by linarith, e, ?_⟩
  rw [e, norm_smul, leg h, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Step 1. The square of the length. -/
lemma square (h : Figure O A B C D) : dist B D ^ 2 = 40 / 3 - 2 * √3 := by
  obtain ⟨s, -, e, n⟩ := other_leg h
  have hB : A - B = (-2 : ℝ) • (O - A) := by
    rw [← h.diameter, midpoint_eq_smul_add, invOf_eq_inv]; module
  have two : ‖A - B‖ = 2 := by
    rw [hB, norm_smul, ← dist_eq_norm, h.radius]; norm_num
  have o : ⟪D - A, A - B⟫_ℝ = 0 := by
    rw [e, hB, ← neg_sub C A, inner_smul_left, inner_smul_right, inner_neg_left, h.tangent]
    simp
  have pyth : dist B D ^ 2 = ‖D - A‖^2 + ‖A - B‖^2 := by
    rw [dist_comm, dist_eq_norm, show D - B = (D - A) + (A - B) by abel,
      norm_add_sq_real, o]
    ring
  rw [pyth, n, two]
  field_simp
  linear_combination (6 * √3 - 1) * three

/-- Step 2. The bounds, by the decimals of the text. -/
lemma bounds {d : ℝ} (d0 : 0 ≤ d) (h : d^2 = 40 / 3 - 2 * √3) :
    3.141533 < d ∧ d < 3.141534 := by
  have lo : 1.73205 < √3 := by rw [Real.lt_sqrt] <;> norm_num
  have hi : √3 < 1.732051 := by rw [Real.sqrt_lt'] <;> norm_num
  have l : 9.869231 < d^2 := by rw [h]; linarith
  have u : d^2 < 9.869234 := by rw [h]; linarith
  constructor
  · by_contra! k
    have : d^2 ≤ 3.141533^2 := by gcongr
    norm_num at this l
    linarith
  · by_contra! k
    have : (3.141534 : ℝ)^2 ≤ d^2 := by gcongr
    norm_num at this u
    linarith

/-- The figure exists: the points in coordinates. -/
lemma figure_exists : Figure !₂[0, 0] !₂[0, -1] !₂[0, 1] !₂[1 / √3, -1] !₂[1 / √3 - 3, -1] := by
  have pos : 0 < √3 := by positivity
  have norm (z : Plane) : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  constructor
  · rw [dist_eq_norm, norm]; simp
  · rw [midpoint_eq_smul_add]; apply plane_ext <;> simp
  · rw [inner_eq]; simp
  · have n1 : ‖(!₂[0, -1] - !₂[0, 0] : Plane)‖ = 1 := by rw [norm]; simp
    have n2 : ‖(!₂[1 / √3, -1] - !₂[0, 0] : Plane)‖ = 2 / √3 := by
      rw [norm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      simp
      field_simp
      linear_combination 4 * three
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle, n1, n2,
      inner_eq]
    rw [show ((!₂[0, -1] - !₂[0, 0] : Plane) 0 * (!₂[1 / √3, -1] - !₂[0, 0] : Plane) 0 +
      (!₂[0, -1] - !₂[0, 0] : Plane) 1 * (!₂[1 / √3, -1] - !₂[0, 0] : Plane) 1) /
      (1 * (2 / √3)) = √3 / 2 by simp, ← Real.cos_pi_div_six]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  · refine ⟨3 * √3, by positivity, ?_⟩
    apply plane_ext <;> simp
    field_simp
    ring
  · rw [dist_eq_norm, norm]; simp

/-- geo.constructions.approximate.proof. The length of `BD` and the error, for every such figure,
and a figure in coordinates. -/
theorem kochanski :
    (∀ O A B C D : Plane, Figure O A B C D →
      dist B D = √(40 / 3 - 2 * √3) ∧ 0 < Real.pi - dist B D ∧
        Real.pi - dist B D < 6 * 10^(-5 : ℤ)) ∧
    Figure !₂[0, 0] !₂[0, -1] !₂[0, 1] !₂[1 / √3, -1] !₂[1 / √3 - 3, -1] := by
  refine ⟨fun O A B C D h => ?_, figure_exists⟩
  have s := square h
  obtain ⟨lo, hi⟩ := bounds dist_nonneg s
  have p := Real.pi_gt_d6
  have q := Real.pi_lt_d6
  refine ⟨by rw [← s, Real.sqrt_sq dist_nonneg], by linarith, ?_⟩
  norm_num at *
  linarith

end Arche.Lessons.Constructions.Kochanski
