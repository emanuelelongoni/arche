import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic
import Arche.Lessons.Approximation.Roots
import Arche.Lessons.EllipticCurves.Congruent

/-! Three squares with equal distances (`x.nt.equations.three-squares`) and the difference of two
fourth powers (`x.nt.equations.difference-of-fourth-powers`). -/

namespace Arche.Lessons.Next.N5Equations.Triangles

/-- Fermat's theorem on areas, as it is cited: `ab/2` is not the square of an integer. -/
lemma area_not_square {a b c k : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 = c ^ 2) : a * b ≠ 2 * k ^ 2 := fun e =>
  (EllipticCurves.Congruent.congruent 1 le_rfl).2.1 c
    ⟨a, b, k, ha, hb, hc, by unfold PythagoreanTriple; linarith, e⟩

/-! ### Three squares -/

/-- Step 1: every solution comes from a triple. -/
lemma from_triple {r s t : ℤ} (hr : 0 < r) (rs : r < s) (st : s < t)
    (h : s ^ 2 - r ^ 2 = t ^ 2 - s ^ 2) :
    ∃ a b : ℤ, 0 < b ∧ b < a ∧ a ^ 2 + b ^ 2 = s ^ 2 ∧ a + b = t ∧ a - b = r := by
  have sum : r ^ 2 + t ^ 2 = 2 * s ^ 2 := by linarith
  have par : Even (r ^ 2 + t ^ 2) := ⟨s ^ 2, by linarith⟩
  have par' : Even r ↔ Even t := by
    simpa [Int.even_add, Int.even_pow] using par
  obtain ⟨a, ha⟩ : Even (t + r) := Int.even_add.mpr par'.symm
  obtain ⟨b, hb⟩ : Even (t - r) := Int.even_sub.mpr par'.symm
  have t1 : a + b = t := by omega
  have t2 : a - b = r := by omega
  refine ⟨a, b, by omega, by omega, ?_, t1, t2⟩
  rw [← t1, ← t2] at sum
  linarith

/-- Step 2: the legs of a triple are different, because `√2` is irrational. -/
lemma legs_differ {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (h : a ^ 2 + b ^ 2 = c ^ 2) : a ≠ b := by
  rintro rfl
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have e : ((c / a : ℚ) : ℝ) = Real.sqrt (2 : ℕ) := by
    symm
    push_cast
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : (a : ℝ) ^ 2 + a ^ 2 = c ^ 2 := by exact_mod_cast h
    field_simp
    linarith
  obtain ⟨z, hz⟩ := Approximation.Roots.descent 2 _ e
  have z2 : z ^ 2 = 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℕ) by norm_num)
    rw [hz] at this
    exact_mod_cast this
  have l1 : z < 2 := by nlinarith
  have l2 : -2 < z := by nlinarith
  interval_cases z <;> norm_num at z2

/-- Step 2: every triple gives a solution. -/
lemma to_solution {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    0 < |a - b| ∧ |a - b| < c ∧ c < a + b ∧
      (a + b) ^ 2 - c ^ 2 = 2 * a * b ∧ c ^ 2 - |a - b| ^ 2 = 2 * a * b := by
  have pos : 0 < a * b := mul_pos ha hb
  have e1 : (a + b) ^ 2 = c ^ 2 + 2 * a * b := by rw [← h]; ring
  have e2 : |a - b| ^ 2 = c ^ 2 - 2 * a * b := by rw [← h, sq_abs]; ring
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr (legs_differ ha hc h)), ?_, ?_, by linarith, by linarith⟩
  · exact lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

/-- The remark: `2ab` is not a square. The root is even, so the area `ab/2` would be a square. -/
lemma difference_not_square {a b c k : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 = c ^ 2) : 2 * a * b ≠ k ^ 2 := by
  intro e
  have ev : Even (k ^ 2) := ⟨a * b, by rw [← e]; ring⟩
  obtain ⟨m, rfl⟩ := (Int.even_pow.mp ev).1
  exact area_not_square (k := m) ha hb hc h (by linarith)

/-- `x.nt.equations.three-squares.solution`. The solutions are the triples `|a - b|, c, a + b`; the
common difference is `2ab`, four times the area `ab/2`, and never a square. -/
theorem threeSquares :
    (∀ r s t : ℤ, (0 < r ∧ r < s ∧ s < t ∧ s ^ 2 - r ^ 2 = t ^ 2 - s ^ 2) ↔
      ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
        r = |a - b| ∧ s = c ∧ t = a + b) ∧
    (∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
      (a + b) ^ 2 - c ^ 2 = 2 * a * b ∧ c ^ 2 - |a - b| ^ 2 = 2 * a * b ∧
      ((2 * a * b : ℤ) : ℚ) = 4 * ((a : ℚ) * b / 2)) ∧
    (∀ r s t : ℤ, 0 < r → r < s → s < t → s ^ 2 - r ^ 2 = t ^ 2 - s ^ 2 →
      ¬ IsSquare (s ^ 2 - r ^ 2)) ∧
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ (|3 - 4|, (5 : ℤ), 3 + 4) = ((1 : ℤ), (5 : ℤ), (7 : ℤ))) ∧
    ((5 : ℤ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧
      (|5 - 12|, (13 : ℤ), 5 + 12) = ((7 : ℤ), (13 : ℤ), (17 : ℤ))) := by
  refine ⟨fun r s t => ⟨?_, ?_⟩, ?_, ?_, by norm_num, by norm_num⟩
  · rintro ⟨hr, rs, st, h⟩
    obtain ⟨a, b, hb, ba, e, t1, t2⟩ := from_triple hr rs st h
    exact ⟨a, b, s, by omega, hb, by omega, e, by rw [t2, abs_of_pos hr], rfl, t1.symm⟩
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := to_solution ha hb hc h
    exact ⟨h1, h2, h3, by rw [h4, h5]⟩
  · intro a b c ha hb hc h
    obtain ⟨-, -, -, h4, h5⟩ := to_solution ha hb hc h
    exact ⟨h4, h5, by push_cast; ring⟩
  · rintro r s t hr rs st h ⟨k, hk⟩
    obtain ⟨a, b, hb, ba, e, t1, t2⟩ := from_triple hr rs st h
    refine difference_not_square (k := k) (by omega) hb (by omega : 0 < s) e ?_
    rw [sq k, ← hk, ← e, ← t2]
    ring

/-! ### The difference of two fourth powers -/

/-- `x.nt.equations.difference-of-fourth-powers.solution`. A solution would give a right triangle
with the legs `x⁴ - y⁴ = z²` and `2x²y²`, the hypotenuse `x⁴ + y⁴` and the area `(xyz)²`; so there is
none. The remark: `x⁴ + y⁴ = z⁴` has no solution either. -/
theorem fourthPowers :
    (∀ x y z : ℤ, x ^ 4 - y ^ 4 = z ^ 2 →
      (x ^ 4 - y ^ 4) ^ 2 + (2 * x ^ 2 * y ^ 2) ^ 2 = (x ^ 4 + y ^ 4) ^ 2 ∧
      ((x ^ 4 - y ^ 4 : ℤ) : ℚ) * (2 * x ^ 2 * y ^ 2) / 2 = (x * y * z) ^ 2) ∧
    (∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x ^ 4 - y ^ 4 ≠ z ^ 2) ∧
    (∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x ^ 4 + y ^ 4 ≠ z ^ 4) := by
  have triangle (x y : ℤ) :
      (x ^ 4 - y ^ 4) ^ 2 + (2 * x ^ 2 * y ^ 2) ^ 2 = (x ^ 4 + y ^ 4) ^ 2 := by ring
  have none : ∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x ^ 4 - y ^ 4 ≠ z ^ 2 := by
    intro x y z hx hy hz h
    have t := triangle x y
    rw [h] at t
    exact area_not_square (a := z ^ 2) (b := 2 * x ^ 2 * y ^ 2) (k := x * y * z)
      (by positivity) (by positivity) (by positivity) t (by ring)
  refine ⟨fun x y z h => ⟨triangle x y, ?_⟩, none, fun x y z hx hy hz h => ?_⟩
  · rw [h]; push_cast; ring
  · exact none z y (x ^ 2) hz hy (by positivity) (by rw [← h]; ring)

end Arche.Lessons.Next.N5Equations.Triangles
