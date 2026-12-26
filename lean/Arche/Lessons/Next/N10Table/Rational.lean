import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# All rational points of an ellipse

Certificate for `x.geo.table.rational.solution`. A line through `(-4, 0)` with a rational slope meets the
ellipse in one more point, and its coordinates are rational functions of the slope.
-/

namespace Arche.Lessons.Next.N10Table.Rational

/-- The ellipse, for points with rational coordinates. -/
def On (x y : ℚ) : Prop := x ^ 2 / 16 + y ^ 2 / 9 = 1

/-- A point `≠ (-4, 0)` of the ellipse has `x ≠ -4`, so it lies on the line with the slope `y/(x+4)`. -/
lemma on_line {x y : ℚ} (h : On x y) (ne : (x, y) ≠ (-4, 0)) :
    x + 4 ≠ 0 ∧ y = y / (x + 4) * (x + 4) := by
  have hx : x + 4 ≠ 0 := by
    intro h0
    have hx : x = -4 := by linarith
    unfold On at h
    rw [hx] at h
    have : y ^ 2 = 0 := by linarith
    exact ne (by rw [hx, pow_eq_zero_iff two_ne_zero |>.1 this])
  exact ⟨hx, (div_mul_cancel₀ _ hx).symm⟩

/-- The linear equation that is left after the division by `x + 4`. -/
lemma linear {x y t : ℚ} (hx : x + 4 ≠ 0) (hy : y = t * (x + 4)) :
    On x y ↔ (x - 4) / 16 + t ^ 2 * (x + 4) / 9 = 0 := by
  have factor : x ^ 2 / 16 - 1 = (x - 4) * (x + 4) / 16 := by ring
  have e : x ^ 2 / 16 + y ^ 2 / 9 - 1 = (x + 4) * ((x - 4) / 16 + t ^ 2 * (x + 4) / 9) := by
    rw [hy]; linear_combination factor
  unfold On
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hx]

/-- Its solution, and the values of `x + 4` and `y`. -/
lemma solve {x y t : ℚ} (hy : y = t * (x + 4)) :
    (x - 4) / 16 + t ^ 2 * (x + 4) / 9 = 0 ↔
      x = 4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2) ∧ x + 4 = 72 / (9 + 16 * t ^ 2) ∧
        y = 72 * t / (9 + 16 * t ^ 2) := by
  have d : 9 + 16 * t ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have hx : x = 4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2) := by
      rw [eq_div_iff d]; linear_combination 144 * h
    have h4 : x + 4 = 72 / (9 + 16 * t ^ 2) := by rw [hx]; field_simp; ring
    exact ⟨hx, h4, by rw [hy, h4]; ring⟩
  · rintro ⟨hx, -, -⟩
    rw [hx]; field_simp; ring

/-- `x.geo.table.rational.solution`: the rational points are `(-4, 0)` and the points of the formula; the
point for `t` is on the line through `(-4, 0)` with the slope `t`, and `t = 1/4` is the only slope that gives
`(16/5, 9/5)`. -/
theorem rational :
    (∀ x y : ℚ, x ^ 2 / 16 + y ^ 2 / 9 = 1 ↔ (x, y) = (-4, 0) ∨
      ∃ t : ℚ, (x, y) = (4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2), 72 * t / (9 + 16 * t ^ 2))) ∧
    (∀ t : ℚ, (4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2), 72 * t / (9 + 16 * t ^ 2)) ≠ ((-4, 0) : ℚ × ℚ) ∧
      ∀ x y : ℚ, (x ^ 2 / 16 + y ^ 2 / 9 = 1 ∧ y = t * (x + 4) ∧ (x, y) ≠ (-4, 0)) ↔
        (x, y) = (4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2), 72 * t / (9 + 16 * t ^ 2))) ∧
    ∀ t : ℚ, ((16 / 5, 9 / 5) : ℚ × ℚ) =
      (4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2), 72 * t / (9 + 16 * t ^ 2)) ↔ t = 1 / 4 := by
  have key (t x y : ℚ) : (On x y ∧ y = t * (x + 4) ∧ (x, y) ≠ (-4, 0)) ↔
      (x, y) = (4 * (9 - 16 * t ^ 2) / (9 + 16 * t ^ 2), 72 * t / (9 + 16 * t ^ 2)) := by
    have d : 9 + 16 * t ^ 2 ≠ 0 := by positivity
    constructor
    · rintro ⟨h, hy, ne⟩
      obtain ⟨a, -, b⟩ := (solve hy).1 ((linear (on_line h ne).1 hy).1 h)
      exact Prod.ext a b
    · intro e
      obtain ⟨hx, hy'⟩ := Prod.mk.inj e
      have h4 : x + 4 = 72 / (9 + 16 * t ^ 2) := by rw [hx]; field_simp; ring
      have h40 : x + 4 ≠ 0 := by rw [h4]; positivity
      have hy : y = t * (x + 4) := by rw [h4, hy']; ring
      refine ⟨(linear h40 hy).2 ((solve hy).2 ⟨hx, h4, hy'⟩), hy, fun e' => h40 ?_⟩
      rw [(Prod.mk.inj e').1]; norm_num
  have quarter : ((16 / 5, 9 / 5) : ℚ × ℚ) =
      (4 * (9 - 16 * (1 / 4 : ℚ) ^ 2) / (9 + 16 * (1 / 4 : ℚ) ^ 2),
        72 * (1 / 4 : ℚ) / (9 + 16 * (1 / 4 : ℚ) ^ 2)) := by norm_num
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun t => ⟨((key t _ _).2 rfl).2.2, key t⟩, fun t => ⟨fun h => ?_, ?_⟩⟩
  · by_cases ne : (x, y) = (-4, 0)
    · exact Or.inl ne
    · exact Or.inr ⟨y / (x + 4), (key _ x y).1 ⟨h, (on_line h ne).2, ne⟩⟩
  · rintro (h | ⟨t, h⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; norm_num
    · exact ((key t x y).2 h).1
  · have := ((key t _ _).2 h).2.1
    linarith
  · rintro rfl; exact quarter

end Arche.Lessons.Next.N10Table.Rational
