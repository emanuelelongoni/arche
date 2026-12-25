import Arche.Lessons.First.G1Motions.RightAngle
import Arche.Lessons.Triangles.TriangleArea

set_option autoImplicit false

namespace Arche.Developments.SquaredPaper.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.motions.right-angle.squared-paper`, stated in the opening
and in the section "Squares add up".

The plane is `ℂ`, with the point `(x, y)` written `⟨x, y⟩`; its distance and its inner product are the
usual ones. The area of a triangle is the Lebesgue measure of the convex hull of its corners.
-/

open scoped RealInnerProductSpace
open Arche.Lessons.Triangles.TriangleArea (area area_eq)
open Arche.Lessons.First.G1Motions.RightAngle (OnLine Between foot_exists_unique part_b)

/-- `P, Q, R, S` are, in this order, the corners of a square with the side `s > 0`: the four sides
have the length `s`, and any two consecutive sides are perpendicular. -/
def IsSquare (P Q R S : ℂ) (s : ℝ) : Prop :=
  0 < s ∧ (dist P Q = s ∧ dist Q R = s ∧ dist R S = s ∧ dist S P = s) ∧
    ⟪Q - P, R - Q⟫ = 0 ∧ ⟪R - Q, S - R⟫ = 0 ∧ ⟪S - R, P - S⟫ = 0 ∧ ⟪P - S, Q - P⟫ = 0

/-- The inner product of the plane in coordinates. -/
theorem inner_eq (z w : ℂ) : ⟪z, w⟫ = z.re * w.re + z.im * w.im := by
  simp [Complex.inner]; ring

theorem dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- The expansion of the square of a length, and the theorem of Pythagoras with its converse. -/
theorem expand {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) :
    ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2 ∧
      (‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 ↔ ⟪v, w⟫ = 0) := by
  have h := norm_add_sq_real v w
  exact ⟨h, by rw [h]; constructor <;> intro k <;> linarith⟩

/-- The point `H = A + t (B - A)` of the segment `AB` cuts the triangle into parts with the shares
`1 - t` and `t` of the area. -/
theorem area_parts (A B C : ℂ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    area (t • (B - A) + A) B C = (1 - t) * area A B C ∧
      area (t • (B - A) + A) C A = t * area A B C := by
  have e1 : Arche.Lessons.Triangles.Centres.det (t • (B - A) + A) B C =
      (1 - t) * Arche.Lessons.Triangles.Centres.det A B C := by
    simp [Arche.Lessons.Triangles.Centres.det]; ring
  have e2 : Arche.Lessons.Triangles.Centres.det (t • (B - A) + A) C A =
      t * Arche.Lessons.Triangles.Centres.det A B C := by
    simp [Arche.Lessons.Triangles.Centres.det]; ring
  rw [area_eq, area_eq, area_eq, e1, e2, abs_mul, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (sub_nonneg.2 h1), mul_div_assoc, mul_div_assoc]
  exact ⟨rfl, rfl⟩

/-- The two small copies. The areas are first added up from the way `H` cuts the triangle; the
theorem of Pythagoras then follows from the factors, as in the reading. -/
theorem copies {A B C H : ℂ} (hA : A ≠ C) (hB : B ≠ C) (hC : ⟪A - C, B - C⟫ = 0)
    (hH : OnLine (V := ℂ) A B H) (hp : ⟪C - H, B - A⟫ = 0) {a b c F : ℝ} (ha : a = dist B C)
    (hb : b = dist C A) (hc : c = dist A B) (hF : F = area A B C) :
    (0 < c ∧ Between (V := ℂ) A B H) ∧
    (dist H B = a / c * a ∧ dist B C = a / c * c ∧ dist H C = a / c * b) ∧
    (dist H C = b / c * a ∧ dist C A = b / c * c ∧ dist H A = b / c * b) ∧
    (area H B C = a ^ 2 / c ^ 2 * F ∧ area H C A = b ^ 2 / c ^ 2 * F) ∧
    area H B C + area H C A = F ∧ F = a * b / 2 ∧ 0 < F ∧ a ^ 2 + b ^ 2 = c ^ 2 := by
  have a0 : 0 < a := ha ▸ dist_pos.2 hB
  have b0 : 0 < b := hb ▸ dist_pos.2 hA.symm
  have hAB : A ≠ B := by
    rintro rfl
    exact hA (sub_eq_zero.1 (inner_self_eq_zero.1 hC))
  have c0 : 0 < c := hc ▸ dist_pos.2 hAB
  obtain ⟨-, hbet, hprod⟩ := part_b hAB hC hH hp
  obtain ⟨t, t0, t1, rfl⟩ := id hbet
  simp only [vsub_eq_sub, vadd_eq_add] at *
  have a2 : a ^ 2 = (B.re - C.re) ^ 2 + (B.im - C.im) ^ 2 := by rw [ha, dist_sq]
  have b2 : b ^ 2 = (C.re - A.re) ^ 2 + (C.im - A.im) ^ 2 := by rw [hb, dist_sq]
  have c2 : c ^ 2 = (A.re - B.re) ^ 2 + (A.im - B.im) ^ 2 := by rw [hc, dist_sq]
  simp only [inner_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hC hp
  -- the foot divides the side `AB` in the ratio of the squares
  have tb : t * c ^ 2 = b ^ 2 := by rw [b2, c2]; linear_combination -hp - hC
  have ta : (1 - t) * c ^ 2 = a ^ 2 := by rw [a2, c2]; linear_combination hp - hC
  have ht : t = b ^ 2 / c ^ 2 := by rw [eq_div_iff (by positivity), tb]
  have ht' : 1 - t = a ^ 2 / c ^ 2 := by rw [eq_div_iff (by positivity), ta]
  have dA : dist (t • (B - A) + A) A = t * c := by
    rw [hc, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg t0, dist_comm A,
      dist_eq_norm]
  have dB : dist (t • (B - A) + A) B = (1 - t) * c := by
    rw [hc, dist_comm, dist_eq_norm, show B - (t • (B - A) + A) = (1 - t) • (B - A) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t1), dist_comm A, dist_eq_norm]
  have dC : dist (t • (B - A) + A) C = a * b / c := by
    rw [dist_comm A, dA, dB, dist_comm C] at hprod
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, hprod, ht', ht]
    field_simp
  obtain ⟨p1, p2⟩ := area_parts A B C t0 t1
  have hF' : F = a * b / 2 := by
    rw [hF, area_eq, ← abs_of_pos (mul_pos a0 b0), ← sq_eq_sq₀ (by positivity) (by positivity),
      div_pow, div_pow, sq_abs, sq_abs, mul_pow, a2, b2]
    simp only [Arche.Lessons.Triangles.Centres.det, Complex.sub_re, Complex.sub_im]
    linear_combination (-1 / 4) * ((A.re - C.re) * (B.re - C.re) + (A.im - C.im) * (B.im - C.im)) * hC
  refine ⟨⟨c0, hbet⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, hF', ?_, ?_⟩
  · rw [dB, ht']; field_simp
  · rw [← ha]; field_simp
  · rw [dC]; ring
  · rw [dC]; ring
  · rw [← hb]; field_simp
  · rw [dA, ht]; field_simp
  · rw [p1, ht', hF]
  · rw [p2, ht, hF]
  · rw [p1, p2, hF]; ring
  · rw [hF']; positivity
  · rw [← ta, ← tb]; ring

/-- The claim `m1`. -/
theorem certificate :
    -- the triangle of the opening
    (dist (⟨0, 0⟩ : ℂ) ⟨30, 0⟩ = 30 ∧ dist (⟨0, 0⟩ : ℂ) ⟨15, 26⟩ = √901 ∧
      dist (⟨30, 0⟩ : ℂ) ⟨15, 26⟩ = √901) ∧
    (30.016 < √901 ∧ √901 < 30.017) ∧
    -- with squares of 5 mm the sides differ, by less than 0.1 mm
    (0 < 5 * (√901 - 30) ∧ 5 * (√901 - 30) < 0.1) ∧
    -- `|v + w|² = |v|² + 2 v · w + |w|²`, and the theorem of Pythagoras with its converse
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V),
      ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2 ∧
        (‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 ↔ ⟪v, w⟫ = 0)) ∧
    -- a triangle with a right angle at `C`
    (∀ A B C : ℂ, A ≠ C → B ≠ C → ⟪A - C, B - C⟫ = 0 →
      -- the height from `C` has exactly one foot on the line `AB`
      (∃! H : ℂ, OnLine (V := ℂ) A B H ∧ ⟪C - H, B - A⟫ = 0) ∧
      ∀ H : ℂ, OnLine (V := ℂ) A B H → ⟪C - H, B - A⟫ = 0 →
        ∀ a b c F : ℝ, a = dist B C → b = dist C A → c = dist A B → F = area A B C →
          (0 < c ∧ Between (V := ℂ) A B H) ∧
          -- `HBC` is a copy of `CBA` with the factor `a / c`
          (dist H B = a / c * a ∧ dist B C = a / c * c ∧ dist H C = a / c * b) ∧
          -- `HCA` is a copy of `CBA` with the factor `b / c`
          (dist H C = b / c * a ∧ dist C A = b / c * c ∧ dist H A = b / c * b) ∧
          -- the areas
          (area H B C = a ^ 2 / c ^ 2 * F ∧ area H C A = b ^ 2 / c ^ 2 * F) ∧
          area H B C + area H C A = F ∧ F = a * b / 2 ∧ 0 < F ∧ a ^ 2 + b ^ 2 = c ^ 2) ∧
    -- the figure with four triangles; `c` is the third side of the triangle
    (∀ a b c : ℝ, 0 < a → 0 < b → c = dist (⟨a, 0⟩ : ℂ) ⟨0, b⟩ →
      -- the triangles in the four corners of the large square have the area `ab / 2`
      (area ⟨0, 0⟩ ⟨a, 0⟩ ⟨0, b⟩ = a * b / 2 ∧ area ⟨a + b, 0⟩ ⟨a + b, a⟩ ⟨a, 0⟩ = a * b / 2 ∧
        area ⟨a + b, a + b⟩ ⟨b, a + b⟩ ⟨a + b, a⟩ = a * b / 2 ∧
        area ⟨0, a + b⟩ ⟨0, b⟩ ⟨b, a + b⟩ = a * b / 2) ∧
      IsSquare ⟨a, 0⟩ ⟨a + b, a⟩ ⟨b, a + b⟩ ⟨0, b⟩ c ∧
      (a + b) ^ 2 = 4 * (a * b / 2) + c ^ 2) := by
  have l1 : (30.016 : ℝ) < √901 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have l2 : √901 < (30.017 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨l1, l2⟩, ⟨by linarith, by linarith⟩, fun V _ _ => expand,
    fun A B C hA hB hC => ⟨?_, fun H hH hp a b c F ha hb hc hF =>
      copies hA hB hC hH hp ha hb hc hF⟩, fun a b c a0 b0 hc => ⟨?_, ?_, ?_⟩⟩
  · rw [Complex.dist_eq_re_im, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  · rw [Complex.dist_eq_re_im]; norm_num
  · rw [Complex.dist_eq_re_im]; norm_num
  · refine foot_exists_unique (V := ℂ) (A := A) (B := B) ?_ C
    rintro rfl
    exact hA (sub_eq_zero.1 (inner_self_eq_zero.1 hC))
  · have h : |a * b| = a * b := abs_of_pos (mul_pos a0 b0)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [area_eq, ← h] <;> congr 2 <;>
      simp only [Arche.Lessons.Triangles.Centres.det, Complex.sub_re, Complex.sub_im] <;> ring
  · have hd : c = √(a ^ 2 + b ^ 2) := by rw [hc, Complex.dist_eq_re_im]; congr 1; ring
    refine ⟨hc ▸ dist_pos.2 fun h => a0.ne' (congrArg Complex.re h), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    iterate 4 rw [hd, Complex.dist_eq_re_im]; congr 1; ring
    simp only [inner_eq, Complex.sub_re, Complex.sub_im]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rw [hc, dist_sq]; ring

end Arche.Developments.SquaredPaper.Claim1
