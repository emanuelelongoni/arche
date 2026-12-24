import Arche.Lessons.GeoPlane.SphereTriangle
import Arche.Lessons.GeoPlane.FalseRational
import Arche.Lessons.Hyperbolic.AnglesTangent
import Mathlib.Geometry.Euclidean.Similarity

/-! The triangles with the angles `π/p`, `π/q`, `π/r` in the three geometries. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.TriangleAngles
open Real Set
open Arche.Lessons.Hyperbolic
open UpperHalfPlane
open scoped RealInnerProductSpace

/-- There is a triangle on the unit sphere with these angles. -/
def OnSphere (α β γ : ℝ) : Prop := ∃ a b c, SphereTriangle.Triangle a b c ∧
  SphereTriangle.angle a b c = α ∧ SphereTriangle.angle b c a = β ∧ SphereTriangle.angle c a b = γ

/-- There is a triangle in the Euclidean plane with these angles. -/
def InPlane (α β γ : ℝ) : Prop := ∃ a b c : Shared.E, AffineIndependent ℝ ![a, b, c] ∧
  EuclideanGeometry.angle b a c = α ∧ EuclideanGeometry.angle c b a = β ∧
  EuclideanGeometry.angle a c b = γ

/-- There is a triangle in the hyperbolic plane with these angles. -/
def InHyperbolic (α β γ : ℝ) : Prop := ∃ A B C : ℍ, AnglesTangent.Noncollinear A B C ∧
  Laws.angle B C A = α ∧ Laws.angle C A B = β ∧ Laws.angle A B C = γ

/-- Step 1 for the hyperbolic plane, from the second cosine law. The angles are at most `π/2`. -/
lemma hyperbolic_sum {α β γ : ℝ} (h : InHyperbolic α β γ) (a0 : 0 ≤ α) (b0 : 0 ≤ β) (c0 : 0 ≤ γ)
    (ab : α + β ≤ π) (c1 : γ ≤ π) : α + β + γ < π := by
  obtain ⟨A, B, C, n, rfl, rfl, rfl⟩ := h
  have p := Laws.proper_of_noncollinear n
  have s := Laws.second p
  have k : 1 < cosh (HalfPlane.distance A B) := one_lt_cosh.mpr (Laws.positiveSide p).ne'
  have q := mul_pos (Laws.positiveAngle (Laws.cycle p)) (Laws.positiveAngle (Laws.cycle (Laws.cycle p)))
  have lt : cos (π - (Laws.angle B C A + Laws.angle C A B)) < cos (Laws.angle A B C) := by
    rw [cos_pi_sub, cos_add, s]; nlinarith
  have := (strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨c0, c1⟩).mp lt
  linarith

/-- Step 1 for the Euclidean plane. -/
lemma plane_sum {α β γ : ℝ} (h : InPlane α β γ) : α + β + γ = π := by
  obtain ⟨a, b, c, i, rfl, rfl, rfl⟩ := h
  have ne : b ≠ a := fun h => absurd (i.injective (a₁ := 1) (a₂ := 0) h) (by decide)
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c ne
  rw [EuclideanGeometry.angle_comm b a c, EuclideanGeometry.angle_comm c b a, EuclideanGeometry.angle_comm a c b]
  linarith

/-- Step 3 for the Euclidean plane: the corner `c` is the origin and the sides at it have the
directions `0` and `γ`. -/
lemma plane_exists {α β γ : ℝ} (a0 : 0 < α) (b0 : 0 < β) (c0 : 0 < γ) (h : α + β + γ = π) :
    InPlane α β γ := by
  have sa := sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have sb := sin_pos_of_pos_of_lt_pi b0 (by linarith)
  have sc := sin_pos_of_pos_of_lt_pi c0 (by linarith)
  have hs : sin α = sin β * cos γ + cos β * sin γ := by
    rw [← sin_add, show α = π - (β+γ) by linarith, sin_pi_sub]
  have hs' : sin β = sin α * cos γ + cos α * sin γ := by
    rw [← sin_add, show β = π - (α+γ) by linarith, sin_pi_sub]
  have G := sin_sq γ
  have A := sin_sq α
  refine ⟨Plans.pt (sin β) 0, Plans.pt (sin α * cos γ) (sin α * sin γ), Plans.pt 0 0,
    FalseRational.ind_of sb.ne' (mul_pos sa sc).ne', ?_, ?_, ?_⟩
  · refine FalseRational.angle_of sc sb ?_ ?_ ?_ a0.le (by linarith)
    · simp; linear_combination (sin β - sin α * cos γ + cos α * sin γ) * hs' + (sin γ^2) * A
    · simp
    · simp; linear_combination (sin β) * hs'
  · refine FalseRational.angle_of sa sc ?_ ?_ ?_ b0.le (by linarith)
    · simp; linear_combination (sin α^2) * G
    · simp; linear_combination (sin β - sin α * cos γ + cos α * sin γ) * hs' + (sin γ^2) * A
    · simp; linear_combination (sin α) * hs + (sin α^2) * G
  · refine FalseRational.angle_of sb sa ?_ ?_ ?_ c0.le (by linarith)
    · simp
    · simp; linear_combination (sin α^2) * G
    · simp; ring

/-- Step 4. The three inequalities. -/
theorem list {p q r : ℕ} (pq : q ≤ p) (qr : r ≤ q) (r2 : 2 ≤ r) :
    ((1:ℚ) < 1/p + 1/q + 1/r ↔ (q = 2 ∧ r = 2) ∨ (p = 3 ∧ q = 3 ∧ r = 2) ∨ (p = 4 ∧ q = 3 ∧ r = 2) ∨
      (p = 5 ∧ q = 3 ∧ r = 2)) ∧
    ((1:ℚ)/p + 1/q + 1/r = 1 ↔ (p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 4 ∧ q = 4 ∧ r = 2) ∨
      (p = 6 ∧ q = 3 ∧ r = 2)) := by
  have p0 : (0:ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have q0 : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases Nat.lt_or_ge r 3 with r3 | r3
  · obtain rfl : r = 2 := by omega
    -- the sum is compared with `1` as `(p-2)(q-2)` with `4`
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ p)
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ q)
    have e : (1:ℚ)/((2+x : ℕ):ℚ) + 1/((2+y : ℕ):ℚ) + 1/((2:ℕ):ℚ) - 1 =
        (4 - x*y) / (2*((2+x : ℕ):ℚ)*((2+y : ℕ):ℚ)) := by
      field_simp; push_cast; ring
    have den : (0:ℚ) < 2*((2+x : ℕ):ℚ)*((2+y : ℕ):ℚ) := by positivity
    have lt : (1:ℚ) < 1/((2+x : ℕ):ℚ) + 1/((2+y : ℕ):ℚ) + 1/((2:ℕ):ℚ) ↔ x*y < 4 := by
      rw [← sub_pos, e, div_pos_iff_of_pos_right den, sub_pos]; exact_mod_cast Iff.rfl
    have eq : (1:ℚ)/((2+x : ℕ):ℚ) + 1/((2+y : ℕ):ℚ) + 1/((2:ℕ):ℚ) = 1 ↔ x*y = 4 := by
      rw [← sub_eq_zero, e, div_eq_zero_iff, or_iff_left den.ne', sub_eq_zero, eq_comm]
      exact_mod_cast Iff.rfl
    rw [lt, eq]
    rcases Nat.lt_or_ge y 2 with y2 | y2
    · interval_cases y <;> constructor <;> omega
    · have : 2 * 2 ≤ x * y := Nat.mul_le_mul (by omega) y2
      have k : x * y = 4 ↔ x = 2 ∧ y = 2 := by
        constructor
        · intro h
          have : x ≤ 2 := by nlinarith
          exact ⟨by omega, by nlinarith⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rw [k]
      constructor <;> omega
  · -- all numbers are at least `3`, so the sum is at most `1`
    have inv : ∀ {n : ℕ}, 3 ≤ n → (1:ℚ)/n ≤ 1/3 := fun {n} h =>
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    have inv' : ∀ {n : ℕ}, 4 ≤ n → (1:ℚ)/n ≤ 1/4 := fun {n} h =>
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    have hp := inv (by omega : 3 ≤ p)
    have hq := inv (by omega : 3 ≤ q)
    have hr := inv r3
    constructor
    · constructor
      · intro h; linarith
      · omega
    · constructor
      · intro h
        left
        by_contra k
        have := inv' (show 4 ≤ p by omega)
        linarith
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
        · norm_num
        · omega
        · omega

/-- **geo.tilings.triangle.proof**. (a) The geometry in which there is a triangle with the angles
`π/p`, `π/q`, `π/r` is decided by the sum of the reciprocals. (b) The lists. On the sphere and in
the hyperbolic plane the triangle is determined up to an isometry, and in the Euclidean plane up
to a similarity. -/
theorem triangle {p q r : ℕ} (pq : q ≤ p) (qr : r ≤ q) (r2 : 2 ≤ r) :
    ((OnSphere (π/p) (π/q) (π/r) ↔ (1:ℚ) < 1/p + 1/q + 1/r) ∧
      (InPlane (π/p) (π/q) (π/r) ↔ (1:ℚ)/p + 1/q + 1/r = 1) ∧
      (InHyperbolic (π/p) (π/q) (π/r) ↔ (1:ℚ)/p + 1/q + 1/r < 1)) ∧
    (((1:ℚ) < 1/p + 1/q + 1/r ↔ (q = 2 ∧ r = 2) ∨ (p = 3 ∧ q = 3 ∧ r = 2) ∨ (p = 4 ∧ q = 3 ∧ r = 2) ∨
      (p = 5 ∧ q = 3 ∧ r = 2)) ∧
    ((1:ℚ)/p + 1/q + 1/r = 1 ↔ (p = 3 ∧ q = 3 ∧ r = 3) ∨ (p = 4 ∧ q = 4 ∧ r = 2) ∨
      (p = 6 ∧ q = 3 ∧ r = 2))) := by
  refine ⟨?_, list pq qr r2⟩
  have half : ∀ {n : ℕ}, 2 ≤ n → 0 < π/n ∧ π/n ≤ π/2 := fun {n} h => by
    have : (2:ℝ) ≤ n := by exact_mod_cast h
    exact ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) this⟩
  obtain ⟨a0, a1⟩ := half (by omega : 2 ≤ p)
  obtain ⟨b0, b1⟩ := half (by omega : 2 ≤ q)
  obtain ⟨c0, c1⟩ := half r2
  have pp := pi_pos
  have S : π/p + π/q + π/r = π * (((1/p + 1/q + 1/r : ℚ)) : ℝ) := by push_cast; ring
  have gt : (1:ℚ) < 1/p + 1/q + 1/r ↔ π < π/p + π/q + π/r := by
    rw [S, lt_mul_iff_one_lt_right pp]; exact_mod_cast Iff.rfl
  have eq : (1:ℚ)/p + 1/q + 1/r = 1 ↔ π/p + π/q + π/r = π := by
    rw [S, mul_eq_left₀ pp.ne']; exact_mod_cast Iff.rfl
  have lt : (1:ℚ)/p + 1/q + 1/r < 1 ↔ π/p + π/q + π/r < π := by
    rw [S, mul_lt_iff_lt_one_right pp]; exact_mod_cast Iff.rfl
  rw [gt, eq, lt]
  refine ⟨⟨?_, fun h => ?_⟩, ⟨plane_sum, plane_exists a0 b0 c0⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨a, b, c, t, h1, h2, h3⟩
    rw [← h1, ← h2, ← h3]; exact SphereTriangle.sum_gt t
  · obtain ⟨a, b, c, -, -, -, t, -, -, -, -, -, k⟩ := SphereTriangle.exists_triangle
      (α := π/p) (β := π/q) (γ := π/r) ⟨a0, by linarith⟩ ⟨b0, by linarith⟩ ⟨c0, by linarith⟩
      (SphereTriangle.det_pos a0 b0 c0 a1 b1 c1 h)
    exact ⟨a, b, c, t, k⟩
  · exact hyperbolic_sum h a0.le b0.le c0.le (by linarith) (by linarith)
  · exact AnglesTangent.triangle a0 b0 c0 h

/-- **geo.tilings.triangle.proof**, the last claim of the statement, for any angles. -/
theorem determined :
    (∀ {a b c a' b' c' : SphereTriangle.E3}, SphereTriangle.Triangle a b c →
      SphereTriangle.Triangle a' b' c' → SphereTriangle.angle a b c = SphereTriangle.angle a' b' c' →
      SphereTriangle.angle b c a = SphereTriangle.angle b' c' a' →
      SphereTriangle.angle c a b = SphereTriangle.angle c' a' b' →
      ∃ g : SphereTriangle.E3 ≃ₗᵢ[ℝ] SphereTriangle.E3, g a = a' ∧ g b = b' ∧ g c = c') ∧
    (∀ {a b c a' b' c' : Shared.E}, AffineIndependent ℝ ![a, b, c] →
      EuclideanGeometry.angle c b a = EuclideanGeometry.angle c' b' a' →
      EuclideanGeometry.angle a c b = EuclideanGeometry.angle a' c' b' →
      Similar ![a, b, c] ![a', b', c']) ∧
    (∀ {A B C X Y Z : ℍ}, AnglesTangent.Noncollinear A B C → AnglesTangent.Noncollinear X Y Z →
      Laws.angle A B C = Laws.angle X Y Z → Laws.angle B C A = Laws.angle Y Z X →
      Laws.angle C A B = Laws.angle Z X Y →
      ∃ F : ℍ → ℍ, HalfPlane.Preserves F ∧ F A = X ∧ F B = Y ∧ F C = Z) := by
  refine ⟨fun h h' h1 h2 h3 => SphereTriangle.unique h h' h1 h2 h3, fun h h1 h2 => ?_,
    fun h h' => Laws.congruent (Laws.proper_of_noncollinear h) (Laws.proper_of_noncollinear h')⟩
  refine EuclideanGeometry.similar_of_angle_angle (affineIndependent_iff_not_collinear_set.mp h) ?_ ?_
  · rw [EuclideanGeometry.angle_comm, h1, EuclideanGeometry.angle_comm]
  · rw [EuclideanGeometry.angle_comm, h2, EuclideanGeometry.angle_comm]

end Arche.Lessons.GeoPlane.TriangleAngles
