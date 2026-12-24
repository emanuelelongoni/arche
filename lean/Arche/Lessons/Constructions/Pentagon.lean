import Arche.Lessons.Constructions.Carlyle
import Arche.Lessons.Constructions.CosineSums

/-! The regular pentagon, and the regular polygon with 15 sides. -/

noncomputable section
namespace Arche.Lessons.Constructions.Pentagon

open Fold Carlyle EuclideanGeometry

/-- `2 cos (2πk/5)`. -/
abbrev c (k : ℤ) : ℝ := CosineSums.c 5 k

/-- Step 1. The sum and the product of the two numbers. -/
lemma sum_prod : c 1 + c 2 = -1 ∧ c 1 * c 2 = -1 := by
  have e3 : c 3 = c 2 := CosineSums.c_eq 5 3 2 1 (by norm_num)
  have e4 : c 4 = c 1 := CosineSums.c_eq 5 4 1 1 (by norm_num)
  have s : c 1 + c 2 = -1 := by
    have h := CosineSums.c_sum 5 (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have z : CosineSums.c 5 ((0 : ℕ) : ℤ) = 2 := by simp [CosineSums.c]
    rw [z] at h
    push_cast at h
    linarith
  refine ⟨s, ?_⟩
  rw [CosineSums.c_mul 5 1 2]
  norm_num only
  rw [CosineSums.c_neg 5 1]
  change c 3 + c 1 = -1
  linarith

lemma first : c 1 = 2 * Real.cos (2 * Real.pi / 5) := by simp [c, CosineSums.c]

lemma first_pos : 0 < c 1 := by
  have pos := Real.pi_pos
  rw [first]
  have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 5) ⟨by linarith, by linarith⟩
  linarith

lemma second_neg : c 2 < 0 := by
  by_contra! h
  linarith [mul_nonneg first_pos.le h, sum_prod.2]

lemma roots (y : ℝ) : y^2 + y - 1 = 0 ↔ y = c 1 ∨ y = c 2 := by
  rw [← sub_eq_zero (b := c 1), ← sub_eq_zero (b := c 2), ← mul_eq_zero,
    show (y - c 1) * (y - c 2) = y^2 - (c 1 + c 2) * y + c 1 * c 2 by ring,
    sum_prod.1, sum_prod.2]
  constructor <;> intro h <;> linarith

/-- The circle around `(-1/2, 0)` through `(0,1)`. -/
def around : Sphere Plane := ⟨!₂[-1/2, 0], dist (!₂[0, 1] : Plane) !₂[-1/2, 0]⟩

/-- Step 2. It is the circle of Carlyle for `s = q = -1`. -/
lemma around_eq : around = circle (-1) (-1) := by
  have h : (circle (-1) (-1)).center = !₂[-1/2, 0] := by
    rw [carlyle.2.1]; norm_num
  have m : (!₂[0, 1] : Plane) ∈ circle (-1) (-1) := by
    rw [circle, thales]; simp
  ext1
  · exact h.symm
  · rw [mem_sphere, h] at m
    exact m

/-- The vertex of the regular polygon with `n` sides at the angle `2πk/n`. -/
def vertex (n : ℕ) (k : ℤ) : Plane :=
  !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

lemma dist_sq (z w : Plane) : dist z w ^ 2 = (z 0 - w 0)^2 + (z 1 - w 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The distance of neighbouring vertices, carried around the circle. -/
lemma carry (θ δ : ℝ) (z : Plane) :
    (dist z 0 = 1 ∧ dist z !₂[Real.cos θ, Real.sin θ] ^ 2 = 2 - 2 * Real.cos δ) ↔
      z = !₂[Real.cos (θ + δ), Real.sin (θ + δ)] ∨ z = !₂[Real.cos (θ - δ), Real.sin (θ - δ)] := by
  have t := Real.sin_sq_add_cos_sq θ
  have d := Real.sin_sq_add_cos_sq δ
  have unit : dist z 0 = 1 ↔ z 0 ^ 2 + z 1 ^ 2 = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq]; simp
  rw [unit, dist_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨u, h⟩
    have p : z 0 * Real.cos θ + z 1 * Real.sin θ = Real.cos δ := by
      linear_combination (u + t - h) / 2
    have q : (z 1 * Real.cos θ - z 0 * Real.sin θ - Real.sin δ) *
        (z 1 * Real.cos θ - z 0 * Real.sin θ + Real.sin δ) = 0 := by
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * t + u - d -
        (z 0 * Real.cos θ + z 1 * Real.sin θ + Real.cos δ) * p
    obtain q | q := mul_eq_zero.mp q
    · left
      apply plane_ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.cos_add, Real.sin_add]
      · linear_combination Real.cos θ * p - Real.sin θ * q - z 0 * t
      · linear_combination Real.sin θ * p + Real.cos θ * q - z 1 * t
    · right
      apply plane_ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.cos_sub, Real.sin_sub]
      · linear_combination Real.cos θ * p - Real.sin θ * q - z 0 * t
      · linear_combination Real.sin θ * p + Real.cos θ * q - z 1 * t
  · rintro (rfl | rfl) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;>
      constructor <;> grobner

/-- x.geo.constructions.pentagon.solution. (a) The equation, its only positive root and the circle.
(b) The two neighbouring vertices, and all vertices by carrying their distance around. -/
theorem pentagon :
    ((2 * Real.cos (2 * Real.pi / 5))^2 + 2 * Real.cos (2 * Real.pi / 5) - 1 = 0 ∧
      (∀ y : ℝ, y^2 + y - 1 = 0 ∧ 0 < y ↔ y = 2 * Real.cos (2 * Real.pi / 5)) ∧
      around = circle (-1) (-1) ∧
      ∀ y : ℝ, !₂[y, 0] ∈ around ∧ 0 < y ↔ y = 2 * Real.cos (2 * Real.pi / 5)) ∧
    (vertex 3 0 = !₂[1, 0] ∧ vertex 5 0 = !₂[1, 0] ∧
      2 * Real.pi * 2 / 5 - 2 * Real.pi / 3 = 2 * Real.pi / 15 ∧
      vertex 5 2 = vertex 15 6 ∧ vertex 3 1 = vertex 15 5 ∧
      ∀ (k : ℤ) (z : Plane),
        (dist z 0 = 1 ∧ dist z (vertex 15 k) = dist (vertex 5 2) (vertex 3 1)) ↔
          z = vertex 15 (k + 1) ∨ z = vertex 15 (k - 1)) := by
  have pick (y : ℝ) : y^2 + y - 1 = 0 ∧ 0 < y ↔ y = 2 * Real.cos (2 * Real.pi / 5) := by
    rw [roots, ← first]
    constructor
    · rintro ⟨h | h, pos⟩
      · exact h
      · linarith [second_neg]
    · rintro rfl
      exact ⟨.inl rfl, first_pos⟩
  have five : vertex 5 2 = vertex 15 6 := by
    have h : 2 * Real.pi * ((2 : ℤ) : ℝ) / (5 : ℕ) = 2 * Real.pi * ((6 : ℤ) : ℝ) / (15 : ℕ) := by
      push_cast; ring
    simp only [vertex, h]
  have three : vertex 3 1 = vertex 15 5 := by
    have h : 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) = 2 * Real.pi * ((5 : ℤ) : ℝ) / (15 : ℕ) := by
      push_cast; ring
    simp only [vertex, h]
  refine ⟨⟨((pick _).mpr rfl).1, pick, around_eq, fun y => ?_⟩,
    by simp [vertex], by simp [vertex], by ring, five, three, fun k z => ?_⟩
  · rw [around_eq, mem_circle, ← pick]
    simp only [neg_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  · have next (j : ℤ) : vertex 15 (j + 1) =
        !₂[Real.cos (2 * Real.pi * j / (15 : ℕ) + 2 * Real.pi / 15),
          Real.sin (2 * Real.pi * j / (15 : ℕ) + 2 * Real.pi / 15)] := by
      unfold vertex; congr 4 <;> (push_cast; ring_nf)
    have prev : vertex 15 (k - 1) =
        !₂[Real.cos (2 * Real.pi * k / (15 : ℕ) - 2 * Real.pi / 15),
          Real.sin (2 * Real.pi * k / (15 : ℕ) - 2 * Real.pi / 15)] := by
      unfold vertex; congr 4 <;> (push_cast; ring_nf)
    have len : dist (vertex 5 2) (vertex 3 1) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / 15) := by
      rw [five, three]
      exact ((carry _ _ _).mpr (.inl (next 5))).2
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, len, next, prev]
    exact carry _ _ z

end Arche.Lessons.Constructions.Pentagon
