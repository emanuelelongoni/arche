import Arche.Lessons.Triangles.Pedal
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! `geo.triangles.false-isosceles.witness`: the triangle with the sides 3, 4 and 5. -/

noncomputable section
namespace Arche.Lessons.Triangles.FalseIsosceles
open Complex ComplexConjugate Centres Pedal

/-- The bisector of the angle at `a`: the points `z` for which `z - a` makes equal angles with the
two sides at `a`. -/
def bisector (a b c : ℂ) : Set ℂ :=
  {z | InnerProductGeometry.angle (z - a) (b - a) = InnerProductGeometry.angle (z - a) (c - a)}

/-- The perpendicular bisector of `b c`. -/
def perpBisector (b c : ℂ) : Set ℂ := {z | dist z b = dist z c}

def A : ℂ := 0
def B : ℂ := ⟨4, 0⟩
def C : ℂ := ⟨0, 3⟩
def K : ℂ := ⟨7/2, 7/2⟩
def E : ℂ := ⟨7/2, 0⟩
def F : ℂ := ⟨0, 7/2⟩

lemma dist_of {z w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : (z.re - w.re)^2 + (z.im - w.im)^2 = r^2) :
    dist z w = r := by
  rw [← sq_eq_sq₀ dist_nonneg hr, dist_sq, h]

lemma triangle : Triangle A B C := by
  rw [triangle_iff]; simp [det, A, B, C]

/-- The bisector at `A` is the line `x₁ = x₂`. -/
lemma bisector_eq : bisector A B C = {z | z.re = z.im} := by
  have nB : ‖B‖ = 4 := by rw [← dist_zero_right]; exact dist_of (by norm_num) (by simp [B])
  have nC : ‖C‖ = 3 := by rw [← dist_zero_right]; exact dist_of (by norm_num) (by simp [C])
  have iB : ∀ z : ℂ, inner ℝ z B = 4 * z.re := by intro z; simp [Complex.inner, B]
  have iC : ∀ z : ℂ, inner ℝ z C = 3 * z.im := by intro z; simp [Complex.inner, C]
  ext z
  simp only [bisector, A, sub_zero, Set.mem_ofPred]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn := norm_ne_zero_iff.2 hz
  constructor
  · intro h
    have := congrArg Real.cos h
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, iB, iC, nB, nC] at this
    field_simp at this
    linarith
  · intro h
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle, iB, iC, nB, nC, h]
    congr 1; field_simp

/-- The perpendicular bisector of `BC` consists of the points `(2 + 3t, 3/2 + 4t)`. -/
lemma perpBisector_eq : perpBisector B C = {z | ∃ t : ℝ, z = ⟨2 + 3*t, 3/2 + 4*t⟩} := by
  ext z
  simp only [perpBisector, Set.mem_ofPred]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
  simp only [B, C]
  constructor
  · intro h
    refine ⟨(z.re - 2)/3, ?_⟩
    apply Complex.ext
    · simp only; ring
    · simp only; linear_combination h/6
  · rintro ⟨t, rfl⟩; simp only; ring

/-- `geo.triangles.false-isosceles.witness`. -/
theorem false_isosceles :
    -- the triangle
    (Triangle A B C ∧ dist A B = 4 ∧ dist A C = 3 ∧ dist B C = 5) ∧
    -- the points of the argument
    (bisector A B C = {z | z.re = z.im} ∧ (∃ z ∈ bisector A B C, ((z - A) * conj (C - B)).re ≠ 0) ∧
      perpBisector B C = {z | ∃ t : ℝ, z = ⟨2 + 3*t, 3/2 + 4*t⟩} ∧
      bisector A B C ∩ perpBisector B C = {K} ∧ IsFoot E K A B ∧ IsFoot F K A C) ∧
    -- everything that is said about congruent triangles is true
    (dist A E = 7/2 ∧ dist A F = 7/2 ∧ dist K E = dist K F ∧ dist K B = dist K C ∧
      dist E B = 1/2 ∧ dist F C = 1/2) ∧
    -- the mistake: `E` is between `A` and `B`, but `C` is between `A` and `F`
    (E ∈ openSegment ℝ A B ∧ dist A B = dist A E + dist E B ∧
      F ∉ segment ℝ A C ∧ C ∈ openSegment ℝ A F ∧ dist A C = dist A F - dist F C ∧
      dist A F + dist F C ≠ dist A C) ∧
    -- `K` is on the circumcircle and outside the triangle
    (IsCircumcircle A B C ⟨2, 3/2⟩ (5/2) ∧ dist K ⟨2, 3/2⟩ = 5/2 ∧
      K ∉ convexHull ℝ ({A, B, C} : Set ℂ)) ∧
    -- the claim is false
    ¬ ∀ a b c : ℂ, Triangle a b c → dist a b = dist a c := by
  have AB : dist A B = 4 := dist_of (by norm_num) (by simp [A, B])
  have AC : dist A C = 3 := dist_of (by norm_num) (by simp [A, C])
  have BC : dist B C = 5 := dist_of (by norm_num) (by simp [B, C]; norm_num)
  have AE : dist A E = 7/2 := dist_of (by norm_num) (by simp [A, E])
  have AF : dist A F = 7/2 := dist_of (by norm_num) (by simp [A, F])
  have KE : dist K E = 7/2 := dist_of (by norm_num) (by simp [K, E])
  have KF : dist K F = 7/2 := dist_of (by norm_num) (by simp [K, F])
  have EB : dist E B = 1/2 := dist_of (by norm_num) (by simp [E, B]; norm_num)
  have FC : dist F C = 1/2 := dist_of (by norm_num) (by simp [F, C]; norm_num)
  refine ⟨⟨triangle, AB, AC, BC⟩, ⟨bisector_eq, ⟨K, ?_, ?_⟩, perpBisector_eq, ?_, ⟨⟨7/8, ?_⟩, ?_⟩,
    ⟨⟨7/6, ?_⟩, ?_⟩⟩, ⟨AE, AF, by rw [KE, KF], ?_, EB, FC⟩, ⟨?_, by rw [AB, AE, EB]; norm_num, ?_,
    ?_, by rw [AC, AF, FC]; norm_num, by rw [AC, AF, FC]; norm_num⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [bisector_eq]; simp [K]
  · simp [K, A, B, C]; norm_num
  · rw [bisector_eq, perpBisector_eq]
    ext z
    constructor
    · rintro ⟨h, t, rfl⟩
      simp only [Set.mem_ofPred] at h
      obtain rfl : t = 1/2 := by linarith
      rw [Set.mem_singleton_iff, K]; norm_num
    · rintro rfl
      exact ⟨by simp [K], 1/2, by rw [K]; norm_num⟩
  · apply Complex.ext <;> simp [A, B, E]; norm_num
  · simp [A, B, E, K]
  · apply Complex.ext <;> simp [A, C, F]; norm_num
  · simp [A, C, F, K]
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]; simp [K, B, C]; norm_num
  · refine ⟨1/8, 7/8, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp [A, B, E]; norm_num
  · rintro ⟨s, t, hs, ht, hst, h⟩
    have := congrArg Complex.im h
    simp [A, C, F] at this
    linarith
  · refine ⟨1/7, 6/7, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp [A, C, F]; norm_num
  · exact dist_of (by norm_num) (by simp [A]; norm_num)
  · exact dist_of (by norm_num) (by simp [B]; norm_num)
  · exact dist_of (by norm_num) (by simp [C]; norm_num)
  · exact dist_of (by norm_num) (by simp [K]; norm_num)
  · intro h
    have hc : Convex ℝ {z : ℂ | 3*z.re + 4*z.im ≤ 12} := by
      intro x hx y hy s t hs ht hst
      simp only [Set.mem_ofPred, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul] at *
      nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
    have := convexHull_min (s := ({A, B, C} : Set ℂ)) (by
      rintro x (rfl | rfl | rfl) <;> simp [A, B, C] <;> norm_num) hc h
    simp [K] at this
    norm_num at this
  · intro h
    have := h A B C triangle
    rw [AB, AC] at this; norm_num at this

end Arche.Lessons.Triangles.FalseIsosceles
