import Arche.Lessons.Reflections.Platonic

set_option autoImplicit false

open Real EuclideanGeometry

namespace Arche.Developments.ThreePentagons.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.motions.solids.three-pentagons`, stated in the opening and
in the section "Room at a corner".

The plane is `ℂ` with its Euclidean distance. Mathlib measures the angle `∠ A B C` in radians;
`degrees` turns it into degrees.
-/

/-- An angle in degrees. -/
noncomputable def degrees (x : ℝ) : ℝ := x * (180 / π)

/-- The corner with the number `k` of the regular polygon with `p` corners, the middle `c`, the radius
`r` and the first corner in the direction `t`. The corners `k` and `k + p` are the same. -/
noncomputable def corner (c : ℂ) (r t : ℝ) (p k : ℤ) : ℂ :=
  c + r * Complex.exp ((t + 2 * π * k / p : ℝ) * Complex.I)

/-- The numbers of the corners may be read modulo `p`. -/
theorem corner_add (c : ℂ) (r t : ℝ) {p : ℤ} (hp : p ≠ 0) (k : ℤ) :
    corner c r t p (k + p) = corner c r t p k := by
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have e : ((t + 2 * π * ((k + p : ℤ) : ℝ) / p : ℝ) : ℂ) * Complex.I =
      ((t + 2 * π * k / p : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
    have : t + 2 * π * ((k + p : ℤ) : ℝ) / p = t + 2 * π * k / p + 2 * π := by
      push_cast; field_simp; ring
    rw [this]; push_cast; ring
  rw [corner, e, Complex.exp_periodic, corner]

/-- The angle at a corner of a regular polygon, in radians. -/
theorem angle_corner (c : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) {p : ℤ} (hp : 3 ≤ p) (k : ℤ) :
    ∠ (corner c r t p (k - 1)) (corner c r t p k) (corner c r t p (k + 1)) = π - 2 * π / p := by
  have P : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hπ := pi_pos
  have small : 0 < 2 * π / p := by positivity
  have less : 2 * π / p < π := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  -- `w` is the turn from one corner to the next, `u` the corner `k` seen from the middle
  set s : ℝ := 2 * π / p with hs
  set w : ℂ := Complex.exp (s * Complex.I) with hw
  set u : ℂ := r * Complex.exp ((t + 2 * π * k / p : ℝ) * Complex.I) with hu
  have w0 : w ≠ 0 := Complex.exp_ne_zero _
  have u0 : u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  have w1 : w - 1 ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h)
    have h2 : (s : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    have h3 : s = n * (2 * π) := by exact_mod_cast h2
    have a : (0 : ℝ) < n := by
      by_contra q; push Not at q; nlinarith
    have b : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast a)
    nlinarith
  have next : corner c r t p (k + 1) - corner c r t p k = u * (w - 1) := by
    have : (((t + 2 * π * ((k + 1 : ℤ) : ℝ) / p : ℝ)) : ℂ) * Complex.I =
        ((t + 2 * π * k / p : ℝ) : ℂ) * Complex.I + s * Complex.I := by
      rw [hs]; push_cast; ring
    rw [corner, corner, this, Complex.exp_add, hu, hw]; ring
  have prev : corner c r t p (k - 1) - corner c r t p k = u * (w⁻¹ - 1) := by
    have : (((t + 2 * π * ((k - 1 : ℤ) : ℝ) / p : ℝ)) : ℂ) * Complex.I =
        ((t + 2 * π * k / p : ℝ) : ℂ) * Complex.I + -(s * Complex.I) := by
      rw [hs]; push_cast; ring
    rw [corner, corner, this, Complex.exp_add, Complex.exp_neg, hu, hw]; ring
  have w2 : w⁻¹ - 1 ≠ 0 := by
    intro h
    exact w1 (by rw [← inv_inv w, sub_eq_zero.1 h, inv_one, sub_self])
  have quotient : u * (w - 1) / (u * (w⁻¹ - 1)) = -w := by
    rw [mul_div_mul_left _ _ u0, div_eq_iff w2]
    field_simp
    ring
  have turn : -w = Complex.exp ((s - π : ℝ) * Complex.I) := by
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, prev, next, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg (mul_ne_zero u0 w1) (mul_ne_zero u0 w2), quotient, turn,
    Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, abs_sub_comm,
    abs_of_pos (by linarith)]

/-- The four forms of the condition, for `<` and for `=`. -/
theorem forms {p q : ℤ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ((q : ℝ) * (180 - 360 / p) < 360 ↔ (1 : ℝ) / p + 1 / q > 1 / 2) ∧
    ((1 : ℝ) / p + 1 / q > 1 / 2 ↔ (p - 2) * (q - 2) < 4) ∧
    ((q : ℝ) * (180 - 360 / p) = 360 ↔ (1 : ℝ) / p + 1 / q = 1 / 2) ∧
    ((1 : ℝ) / p + 1 / q = 1 / 2 ↔ (p - 2) * (q - 2) = 4) := by
  have P : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have Q : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- the gap and the sum of the fractions, divided by the same positive number
  have gap : 360 - (q : ℝ) * (180 - 360 / p) = 360 * q * (1 / p + 1 / q - 1 / 2) := by
    field_simp; ring
  have prod : 4 - ((p : ℝ) - 2) * (q - 2) = 2 * p * q * (1 / p + 1 / q - 1 / 2) := by
    field_simp; ring
  have c1 : (0 : ℝ) < 360 * q := by positivity
  have c2 : (0 : ℝ) < 2 * p * q := by positivity
  have cast1 : (p - 2) * (q - 2) < 4 ↔ ((p : ℝ) - 2) * (q - 2) < 4 := by exact_mod_cast Iff.rfl
  have cast2 : (p - 2) * (q - 2) = 4 ↔ ((p : ℝ) - 2) * (q - 2) = 4 := by exact_mod_cast Iff.rfl
  rw [cast1, cast2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_pos, gap, mul_pos_iff_of_pos_left c1, sub_pos]
  · rw [← sub_pos (b := ((p : ℝ) - 2) * (q - 2)), prod, mul_pos_iff_of_pos_left c2, sub_pos]
  · rw [eq_comm, ← sub_eq_zero, gap, mul_eq_zero_iff_left c1.ne', sub_eq_zero]
  · rw [eq_comm (b := (4 : ℝ)), ← sub_eq_zero (b := ((p : ℝ) - 2) * (q - 2)), prod,
      mul_eq_zero_iff_left c2.ne', sub_eq_zero]

/-- The product is 4 only for the three floors. -/
theorem floors {p q : ℤ} (hp : 3 ≤ p) (hq : 3 ≤ q) : (p - 2) * (q - 2) = 4 ↔
    (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3) := by
  constructor
  · intro h
    have a : p ≤ 6 := by nlinarith
    have b : q ≤ 6 := by nlinarith
    interval_cases p <;> interval_cases q <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The claim `m1`. -/
theorem certificate :
    -- a regular polygon with `p` corners has the angle `180 - 360/p` at each corner
    (∀ (c : ℂ) (r t : ℝ) (p k : ℤ), 0 < r → 3 ≤ p →
      corner c r t p (k + p) = corner c r t p k ∧
      degrees (∠ (corner c r t p (k - 1)) (corner c r t p k) (corner c r t p (k + 1))) =
        180 - 360 / p) ∧
    -- this is 108 for `p = 5`, and three of them leave 36
    ((180 : ℝ) - 360 / 5 = 108 ∧ (360 : ℝ) - 3 * 108 = 36) ∧
    ∀ p q : ℤ, 3 ≤ p → 3 ≤ q →
      -- the angles leave a gap: the forms of the condition, and the five pairs
      ((q : ℝ) * (180 - 360 / p) < 360 ↔ (1 : ℝ) / p + 1 / q > 1 / 2) ∧
      ((1 : ℝ) / p + 1 / q > 1 / 2 ↔ (p - 2) * (q - 2) < 4) ∧
      ((p - 2) * (q - 2) < 4 ↔ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨
        (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)) ∧
      -- there is exactly no gap: the same forms, and the three floors
      ((q : ℝ) * (180 - 360 / p) = 360 ↔ (1 : ℝ) / p + 1 / q = 1 / 2) ∧
      ((1 : ℝ) / p + 1 / q = 1 / 2 ↔ (p - 2) * (q - 2) = 4) ∧
      ((p - 2) * (q - 2) = 4 ↔ (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3)) := by
  refine ⟨fun c r t p k hr hp => ⟨corner_add c r t (by omega) k, ?_⟩, by norm_num,
    fun p q hp hq => ?_⟩
  · have hπ := pi_ne_zero
    have P : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [angle_corner c hr t hp k, degrees]
    field_simp
    ring
  · obtain ⟨a, b, c, d⟩ := forms hp hq
    refine ⟨a, b, ?_, c, d, floors hp hq⟩
    have five := Arche.Lessons.Reflections.Platonic.five p q hp hq
    rw [← b]
    refine Iff.trans ?_ five
    have : ((1 / (p : ℚ) + 1 / (q : ℚ) : ℚ) : ℝ) > ((1 / 2 : ℚ) : ℝ) ↔
        1 / (p : ℚ) + 1 / (q : ℚ) > 1 / 2 := Rat.cast_lt
    rw [← this]
    push_cast
    exact Iff.rfl

end Arche.Developments.ThreePentagons.Claim1
