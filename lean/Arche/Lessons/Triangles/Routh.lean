import Arche.Lessons.Triangles.TriangleArea
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Arche.Lessons.Triangles.Routh
open Complex
open Arche.Lessons.Triangles.Centres (line det mem_line Triangle triangle_iff det_rot)
open Arche.Lessons.Triangles.TriangleArea (area area_eq)

/-! ### Step 1. Areas from weights -/

/-- The rows `(1, x₁, x₂)` of three points. -/
def rows (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a.re, a.im; 1, b.re, b.im; 1, c.re, c.im]

lemma det_rows (a b c : ℂ) : (rows a b c).det = det a b c := by
  simp [rows, det, Matrix.det_fin_three]; ring

/-- The mean of the vertices with the weights in the row `i` of `M`. -/
def mean (M : Matrix (Fin 3) (Fin 3) ℝ) (A B C : ℂ) (i : Fin 3) : ℂ :=
  M i 0 * A + M i 1 * B + M i 2 * C

/-- Step 1. For weights of sum `1` the determinant of the weights is the ratio of the areas. -/
lemma area_mean (M : Matrix (Fin 3) (Fin 3) ℝ) (A B C : ℂ)
    (h : ∀ i, M i 0 + M i 1 + M i 2 = 1) :
    area (mean M A B C 0) (mean M A B C 1) (mean M A B C 2) = |M.det| * area A B C := by
  have product : rows (mean M A B C 0) (mean M A B C 1) (mean M A B C 2) = M * rows A B C := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j
    · have := h i
      fin_cases i <;> simpa [rows] using this.symm
    · fin_cases i <;> simp [rows, mean]
    · fin_cases i <;> simp [rows, mean]
  rw [area_eq, area_eq, ← det_rows, product, Matrix.det_mul, abs_mul, det_rows]
  ring

/-! ### Step 2. The three points -/

/-- A point inside a side, from the ratio in which it divides the side. -/
lemma side_point {B C D : ℂ} (n : B ≠ C) {l : ℝ} (h : D ∈ openSegment ℝ B C)
    (r : dist B D / dist D C = l) : 0 < l ∧ D = (B + l * C) / (1 + l) := by
  obtain ⟨x, y, hx, hy, s, rfl⟩ := h
  have p : 0 < dist B C := dist_pos.mpr n
  obtain rfl : x = 1 - y := by linarith
  have d1 : dist B ((1 - y) • B + y • C) = y * dist B C := by
    rw [dist_eq, dist_eq, show B - ((1 - y) • B + y • C) = (y : ℂ) * (B - C) by
      simp; ring, norm_mul, norm_real, Real.norm_of_nonneg hy.le]
  have d2 : dist ((1 - y) • B + y • C) C = (1 - y) * dist B C := by
    rw [dist_eq, dist_eq, show (1 - y) • B + y • C - C = ((1 - y : ℝ) : ℂ) * (B - C) by
      simp; ring, norm_mul, norm_real, Real.norm_of_nonneg hx.le]
  rw [d1, d2, mul_div_mul_right _ _ p.ne'] at r
  have hl : 0 < l := r ▸ div_pos hy hx
  refine ⟨hl, ?_⟩
  have e : l * (1 - y) = y := by rw [← r]; field_simp
  have c : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + l : ℝ) ≠ 0)
  have e' : (l : ℂ) * (1 - y) = y := by exact_mod_cast e
  rw [eq_div_iff c]
  simp
  linear_combination (B - C) * e'

/-- Weights at `B` and `C` in the ratio `1 : l` give a point of the cevian `AD`. -/
lemma on_cevian (A B C : ℂ) {l α β : ℝ} (hl : 0 < l) (h : α + β + l * β = 1) :
    (α * A + β * B + (l * β : ℝ) * C : ℂ) ∈ line A ((B + l * C) / (1 + l)) := by
  have c : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + l : ℝ) ≠ 0)
  have h' : (α + β + l * β : ℂ) = 1 := by exact_mod_cast h
  refine ⟨β * (1 + l), ?_⟩
  push_cast
  field_simp
  linear_combination A * h'

/-- The common point of the cevians from `A` and `B`. -/
def cross (A B C : ℂ) (l m : ℝ) : ℂ := ((l * m : ℝ) * A + B + l * C) / ((l * m + l + 1 : ℝ) : ℂ)

/-- Step 2. It is on both cevians, and they have no other common point. -/
lemma cross_iff {A B C : ℂ} (tri : Triangle A B C) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (P : ℂ) :
    P ∈ line A ((B + l * C) / (1 + l)) ∧ P ∈ line B ((C + m * A) / (1 + m)) ↔
      P = cross A B C l m := by
  have p : 0 < l * m + l + 1 := by positivity
  have pc : ((l * m + l + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have c1 : (1 + l : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + l : ℝ) ≠ 0)
  have c2 : (1 + m : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + m : ℝ) ≠ 0)
  have on : cross A B C l m ∈ line A ((B + l * C) / (1 + l)) ∧
      cross A B C l m ∈ line B ((C + m * A) / (1 + m)) := by
    constructor
    · convert on_cevian A B C (α := l * m / (l * m + l + 1)) (β := 1 / (l * m + l + 1)) hl
        (by field_simp; ring) using 1
      unfold cross; push_cast at pc ⊢; field_simp
    · convert on_cevian B C A (α := 1 / (l * m + l + 1)) (β := l / (l * m + l + 1)) hm
        (by field_simp; ring) using 1
      unfold cross; push_cast at pc ⊢; field_simp; ring
  refine ⟨?_, fun e => e ▸ on⟩
  -- The directions of the two cevians are independent.
  generalize hX : cross A B C l m = X at on
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := on
  rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩
  have key : ((s' - s : ℝ) : ℂ) * ((B + l * C) / (1 + l) - A) =
      ((t' - t : ℝ) : ℂ) * ((C + m * A) / (1 + m) - B) := by
    push_cast; linear_combination ht' - hs' - (ht - hs)
  have indep : (s' - s) * ((l * m + l + 1) * det A B C) = 0 := by
    have k : ((s' - s : ℝ) : ℂ) * ((1 + m) * (B + l * C - (1 + l) * A)) =
        ((t' - t : ℝ) : ℂ) * ((1 + l) * (C + m * A - (1 + m) * B)) := by
      field_simp at key
      linear_combination key
    have kr := congrArg re k
    have ki := congrArg im k
    simp at kr ki
    have q : (1 + m) * ((s' - s) * ((l * m + l + 1) * det A B C)) = 0 := by
      simp only [det, sub_re, sub_im]
      linear_combination (C.im + m * A.im - (1 + m) * B.im) * kr -
        (C.re + m * A.re - (1 + m) * B.re) * ki
    exact (mul_eq_zero.mp q).resolve_left (by positivity)
  have z : s' - s = 0 := (mul_eq_zero.mp indep).resolve_right
    (mul_ne_zero p.ne' (triangle_iff.mp tri))
  rw [hs', sub_eq_zero.mp z, ← hs]

/-! ### Step 3. The determinant -/

/-- The weights of the points `P`, `Q`, `T`. -/
def weights (l m n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![(l * m + l + 1)⁻¹ • ![l * m, 1, l], (m * n + m + 1)⁻¹ • ![m, m * n, 1],
    (n * l + n + 1)⁻¹ • ![1, n, n * l]]

lemma det_weights (l m n : ℝ) : (weights l m n).det =
    (l * m * n - 1)^2 / ((l * m + l + 1) * (m * n + m + 1) * (n * l + n + 1)) := by
  have d : (!![l * m, 1, l; m, m * n, 1; 1, n, n * l] : Matrix _ _ ℝ).det = (l * m * n - 1)^2 := by
    simp [Matrix.det_fin_three]; ring
  rw [div_eq_mul_inv, ← d]
  simp [weights, Matrix.det_fin_three]
  ring

/-- geo.triangles.routh.proof. The common points exist and are unique, the area of `PQT`, and the
case of area zero. -/
theorem routh (A B C D E F : ℂ) (tri : Triangle A B C) (l m n : ℝ)
    (hD : D ∈ openSegment ℝ B C) (hE : E ∈ openSegment ℝ C A) (hF : F ∈ openSegment ℝ A B)
    (rD : dist B D / dist D C = l) (rE : dist C E / dist E A = m) (rF : dist A F / dist F B = n) :
    (∃! P, P ∈ line A D ∧ P ∈ line B E) ∧ (∃! Q, Q ∈ line B E ∧ Q ∈ line C F) ∧
    (∃! T, T ∈ line C F ∧ T ∈ line A D) ∧
    ∀ P Q T, P ∈ line A D → P ∈ line B E → Q ∈ line B E → Q ∈ line C F →
      T ∈ line C F → T ∈ line A D →
      area P Q T = (l * m * n - 1)^2 /
        ((l * m + l + 1) * (m * n + m + 1) * (n * l + n + 1)) * area A B C ∧
      (area P Q T = 0 ↔ l * m * n = 1) := by
  obtain ⟨hl, rfl⟩ := side_point tri.rot.ne hD rD
  obtain ⟨hm, rfl⟩ := side_point tri.rot.rot.ne hE rE
  obtain ⟨hn, rfl⟩ := side_point tri.ne hF rF
  have iP := cross_iff tri hl hm
  have iQ := cross_iff tri.rot hm hn
  have iT := cross_iff tri.rot.rot hn hl
  refine ⟨⟨_, (iP _).mpr rfl, fun X h => (iP X).mp h⟩, ⟨_, (iQ _).mpr rfl, fun X h => (iQ X).mp h⟩,
    ⟨_, (iT _).mpr rfl, fun X h => (iT X).mp h⟩, ?_⟩
  intro P Q T p1 p2 q1 q2 t1 t2
  have p0 : 0 < l * m + l + 1 := by positivity
  have q0 : 0 < m * n + m + 1 := by positivity
  have t0 : 0 < n * l + n + 1 := by positivity
  have eP : P = mean (weights l m n) A B C 0 := by
    rw [(iP P).mp ⟨p1, p2⟩]; simp [cross, mean, weights]; ring
  have eQ : Q = mean (weights l m n) A B C 1 := by
    rw [(iQ Q).mp ⟨q1, q2⟩]; simp [cross, mean, weights]; ring
  have eT : T = mean (weights l m n) A B C 2 := by
    rw [(iT T).mp ⟨t1, t2⟩]; simp [cross, mean, weights]; ring
  have formula : area P Q T = (l * m * n - 1)^2 /
      ((l * m + l + 1) * (m * n + m + 1) * (n * l + n + 1)) * area A B C := by
    rw [eP, eQ, eT, area_mean, det_weights, abs_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> simp [weights] <;> field_simp <;> ring
  refine ⟨formula, ?_⟩
  have S : area A B C ≠ 0 := by
    rw [area_eq]; exact div_ne_zero (abs_ne_zero.mpr (triangle_iff.mp tri)) two_ne_zero
  rw [formula, mul_eq_zero, or_iff_left S, div_eq_zero_iff, or_iff_left (by positivity),
    sq_eq_zero_iff, sub_eq_zero]

/-! ### The example -/

lemma side_example {X Y Z : ℂ} (h : Z = (1/3 : ℝ) • X + (2/3 : ℝ) • Y) :
    Z ∈ openSegment ℝ X Y ∧ dist X Z = 2 * dist Z Y := by
  refine ⟨⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, h.symm⟩, ?_⟩
  rw [dist_eq, dist_eq, show X - Z = ((2:ℝ):ℂ) * (Z - Y) by rw [h]; simp; ring, norm_mul,
    norm_real, Real.norm_of_nonneg zero_le_two]

/-- geo.triangles.eg-one-seventh. The points, the equations of the lines, the three
intersections, both areas, the value of the formula, and the ratio for every triangle. -/
theorem one_seventh :
    let A : ℂ := ⟨0, 0⟩; let B : ℂ := ⟨7, 0⟩; let C : ℂ := ⟨0, 7⟩
    let D : ℂ := ⟨7/3, 14/3⟩; let E : ℂ := ⟨0, 7/3⟩; let F : ℂ := ⟨14/3, 0⟩
    let P : ℂ := ⟨1, 2⟩; let Q : ℂ := ⟨4, 1⟩; let T : ℂ := ⟨2, 4⟩
    Triangle A B C ∧
    (D ∈ openSegment ℝ B C ∧ dist B D = 2 * dist D C) ∧
    (E ∈ openSegment ℝ C A ∧ dist C E = 2 * dist E A) ∧
    (F ∈ openSegment ℝ A B ∧ dist A F = 2 * dist F B) ∧
    (∀ z, z ∈ line A D ↔ z.im = 2 * z.re) ∧
    (∀ z, z ∈ line B E ↔ z.re + 3 * z.im = 7) ∧
    (∀ z, z ∈ line C F ↔ 3 * z.re + 2 * z.im = 14) ∧
    (∀ z, z ∈ line A D ∧ z ∈ line B E ↔ z = P) ∧
    (∀ z, z ∈ line B E ∧ z ∈ line C F ↔ z = Q) ∧
    (∀ z, z ∈ line C F ∧ z ∈ line A D ↔ z = T) ∧
    area A B C = 49/2 ∧ Q - P = ⟨3, -1⟩ ∧ T - P = ⟨1, 2⟩ ∧ area P Q T = 7/2 ∧
    area P Q T = 1/7 * area A B C ∧
    ((2*2*2 - 1)^2 / ((2*2 + 2 + 1) * (2*2 + 2 + 1) * (2*2 + 2 + 1)) : ℝ) = 1/7 ∧
    ∀ A B C D E F P Q T : ℂ, Triangle A B C →
      D ∈ openSegment ℝ B C → E ∈ openSegment ℝ C A → F ∈ openSegment ℝ A B →
      dist B D / dist D C = 2 → dist C E / dist E A = 2 → dist A F / dist F B = 2 →
      P ∈ line A D → P ∈ line B E → Q ∈ line B E → Q ∈ line C F →
      T ∈ line C F → T ∈ line A D → area P Q T = 1/7 * area A B C := by
  intro A B C D E F P Q T
  have tri : Triangle A B C := triangle_iff.mpr (by norm_num [det, A, B, C])
  have lAD (z) : z ∈ line A D ↔ z.im = 2 * z.re := by
    rw [mem_line (by norm_num [A, D, Complex.ext_iff])]
    simp only [det, A, D, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  have lBE (z) : z ∈ line B E ↔ z.re + 3 * z.im = 7 := by
    rw [mem_line (by simp [B, E])]
    simp only [det, B, E, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  have lCF (z) : z ∈ line C F ↔ 3 * z.re + 2 * z.im = 14 := by
    rw [mem_line (by simp [C, F])]
    simp only [det, C, F, sub_re, sub_im]
    constructor <;> intro h <;> linarith
  have aABC : area A B C = 49/2 := by rw [area_eq]; norm_num [det, A, B, C]
  have aPQT : area P Q T = 7/2 := by rw [area_eq]; norm_num [det, P, Q, T]
  refine ⟨tri, side_example ?_, side_example ?_, side_example ?_, lAD, lBE, lCF, ?_, ?_, ?_, aABC,
    ?_, ?_, aPQT, by rw [aABC, aPQT]; norm_num, by norm_num, ?_⟩
  · apply Complex.ext <;> norm_num [B, C, D]
  · apply Complex.ext <;> norm_num [C, A, E]
  · apply Complex.ext <;> norm_num [A, B, F]
  · intro z; rw [lAD, lBE, Complex.ext_iff]
    exact ⟨fun h => ⟨by simp only [P]; linarith [h.1, h.2], by simp only [P]; linarith [h.1, h.2]⟩,
      fun h => by rw [h.1, h.2]; norm_num [P]⟩
  · intro z; rw [lBE, lCF, Complex.ext_iff]
    exact ⟨fun h => ⟨by simp only [Q]; linarith [h.1, h.2], by simp only [Q]; linarith [h.1, h.2]⟩,
      fun h => by rw [h.1, h.2]; norm_num [Q]⟩
  · intro z; rw [lCF, lAD, Complex.ext_iff]
    exact ⟨fun h => ⟨by simp only [T]; linarith [h.1, h.2], by simp only [T]; linarith [h.1, h.2]⟩,
      fun h => by rw [h.1, h.2]; norm_num [T]⟩
  · apply Complex.ext <;> norm_num [P, Q]
  · apply Complex.ext <;> norm_num [P, T]
  · intro A B C D E F P Q T tri hD hE hF rD rE rF p1 p2 q1 q2 t1 t2
    rw [((routh A B C D E F tri 2 2 2 hD hE hF rD rE rF).2.2.2 P Q T p1 p2 q1 q2 t1 t2).1]
    norm_num

end Arche.Lessons.Triangles.Routh
