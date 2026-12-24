import Arche.Lessons.MissingAlgebra.KroneckerWeber.Cubics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The three cubics of `nt.kronecker-weber.eg-cubic` -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.EgCubic

open Complex Cubics

/-- Three different roots of a monic cubic are all its roots. -/
theorem three_roots {b c d x y z w : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ^ 3 + b * x ^ 2 + c * x + d = 0) (hy : y ^ 3 + b * y ^ 2 + c * y + d = 0)
    (hz : z ^ 3 + b * z ^ 2 + c * z + d = 0) :
    w ^ 3 + b * w ^ 2 + c * w + d = 0 ↔ w = x ∨ w = y ∨ w = z := by
  have h1 : x ^ 2 + x * y + y ^ 2 + b * (x + y) + c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hxy); linear_combination hx - hy
  have h2 : x ^ 2 + x * z + z ^ 2 + b * (x + z) + c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hxz); linear_combination hx - hz
  have h3 : x + y + z + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hyz); linear_combination h1 - h2
  have h4 : w ^ 3 + b * w ^ 2 + c * w + d = (w - x) * ((w - y) * (w - z)) := by
    linear_combination hx + (w - x) * h1 + (w - x) * (w - y) * h3
  rw [h4, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Ninth roots -/

/-- `x = 2 cos φ` turns `x³ - 3x` into `2 cos 3φ`. -/
theorem cos_root {φ : ℝ} (h : Real.cos (3 * φ) = 1 / 2) :
    ((2 * Real.cos φ : ℝ) : ℂ) ^ 3 + 0 * ((2 * Real.cos φ : ℝ) : ℂ) ^ 2 +
      (-3) * ((2 * Real.cos φ : ℝ) : ℂ) + (-1) = 0 := by
  have h1 : (2 * Real.cos φ) ^ 3 + 0 * (2 * Real.cos φ) ^ 2 + (-3) * (2 * Real.cos φ) + (-1) = 0 := by
    rw [Real.cos_three_mul] at h; linear_combination 2 * h
  exact_mod_cast h1

theorem ninth (x : ℂ) : x ^ 3 - 3 * x - 1 = 0 ↔
    x = (2 * Real.cos (Real.pi / 9) : ℝ) ∨ x = (2 * Real.cos (7 * Real.pi / 9) : ℝ) ∨
      x = (2 * Real.cos (13 * Real.pi / 9) : ℝ) := by
  have hπ := Real.pi_pos
  have c1 : Real.cos (3 * (Real.pi / 9)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three]; congr 1; ring
  have c2 : Real.cos (3 * (7 * Real.pi / 9)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three, ← Real.cos_add_two_pi (Real.pi / 3)]; congr 1; ring
  have c3 : Real.cos (3 * (13 * Real.pi / 9)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three, ← Real.cos_add_two_pi (Real.pi / 3),
      ← Real.cos_add_two_pi (Real.pi / 3 + 2 * Real.pi)]
    congr 1; ring
  -- the three values are different
  have e3 : Real.cos (13 * Real.pi / 9) = Real.cos (5 * Real.pi / 9) := by
    rw [← Real.cos_two_pi_sub]; congr 1; ring
  have l1 : Real.cos (5 * Real.pi / 9) < Real.cos (Real.pi / 9) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have l2 : Real.cos (7 * Real.pi / 9) < Real.cos (5 * Real.pi / 9) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have h := three_roots (w := x) (x := ((2 * Real.cos (Real.pi / 9) : ℝ) : ℂ))
    (y := ((2 * Real.cos (7 * Real.pi / 9) : ℝ) : ℂ))
    (z := ((2 * Real.cos (13 * Real.pi / 9) : ℝ) : ℂ))
    (fun h => by have := ofReal_injective h; linarith)
    (fun h => by have := ofReal_injective h; rw [e3] at this; linarith)
    (fun h => by have := ofReal_injective h; rw [e3] at this; linarith)
    (cos_root c1) (cos_root c2) (cos_root c3)
  rw [← h]
  constructor <;> intro h <;> linear_combination h

/-- `2 cos (π/9) = -2 cos (8π/9) = -(ζ⁴ + ζ⁵)`. -/
theorem ninth_unity : 2 * Real.cos (Real.pi / 9) = -(2 * Real.cos (8 * Real.pi / 9)) ∧
    ((2 * Real.cos (Real.pi / 9) : ℝ) : ℂ) =
      -(exp (2 * Real.pi * I / 9) ^ 4 + exp (2 * Real.pi * I / 9) ^ 5) := by
  have h : Real.cos (8 * Real.pi / 9) = -Real.cos (Real.pi / 9) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  refine ⟨by rw [h]; ring, ?_⟩
  have h1 : exp (2 * Real.pi * I / 9) ^ 4 = exp ((8 * Real.pi / 9 : ℝ) * I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : exp (2 * Real.pi * I / 9) ^ 5 = exp (-((8 * Real.pi / 9 : ℝ) * I)) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_periodic (-((8 * Real.pi / 9 : ℝ) * I))]
    congr 1; push_cast; ring
  have h3 := Complex.two_cos ((8 * Real.pi / 9 : ℝ) : ℂ)
  rw [h1, h2, ← neg_mul, ← h3, ← ofReal_cos, h]
  push_cast; ring

/-! ### Seventh roots -/

/-- For a seventh root of unity `ζ ≠ 1` the number `x = ζ + ζ⁻¹` is a root: `x³ + x² - 2x - 1` is
the sum of all seventh roots of unity. -/
theorem seventh_root {ζ : ℂ} (h : IsPrimitiveRoot ζ 7) :
    (ζ + ζ⁻¹) ^ 3 + 1 * (ζ + ζ⁻¹) ^ 2 + (-2) * (ζ + ζ⁻¹) + (-1) = 0 := by
  have h0 : ζ ≠ 0 := h.ne_zero (by norm_num)
  have hs : ∑ i ∈ Finset.range 7, ζ ^ i = 0 := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have h2 : (ζ + ζ⁻¹) ^ 2 = ζ ^ 2 + 2 + ζ⁻¹ ^ 2 := by field_simp; ring
  have h3 : (ζ + ζ⁻¹) ^ 3 = ζ ^ 3 + ζ⁻¹ ^ 3 + 3 * (ζ + ζ⁻¹) := by field_simp; ring
  rw [h2, h3]
  field_simp
  linear_combination hs

theorem add_inv_ne {z y : ℂ} (hz : z ≠ 0) (hy : y ≠ 0) (h1 : z ≠ y) (h2 : z * y ≠ 1) :
    z + z⁻¹ ≠ y + y⁻¹ := by
  intro h
  have h3 : (z - y) * (z * y - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact h1 (sub_eq_zero.1 h4)
  · exact h2 (sub_eq_zero.1 h4)

theorem seventh {ζ : ℂ} (h : IsPrimitiveRoot ζ 7) (x : ℂ) : x ^ 3 + x ^ 2 - 2 * x - 1 = 0 ↔
    x = ζ + ζ⁻¹ ∨ x = ζ ^ 2 + (ζ ^ 2)⁻¹ ∨ x = ζ ^ 3 + (ζ ^ 3)⁻¹ := by
  have h0 : ζ ≠ 0 := h.ne_zero (by norm_num)
  have hne (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : ζ ^ i ≠ ζ ^ j :=
    fun e => hij (h.pow_inj hi hj e)
  have hne1 (i : ℕ) (hi : i < 7) (hi0 : i ≠ 0) : ζ ^ i ≠ 1 := by
    simpa using hne i 0 hi (by norm_num) hi0
  have hr := three_roots (w := x) (x := ζ + ζ⁻¹) (y := ζ ^ 2 + (ζ ^ 2)⁻¹) (z := ζ ^ 3 + (ζ ^ 3)⁻¹)
    (add_inv_ne h0 (pow_ne_zero 2 h0) (by simpa using hne 1 2 (by norm_num) (by norm_num) (by norm_num))
      (by rw [← pow_succ']; exact hne1 3 (by norm_num) (by norm_num)))
    (add_inv_ne h0 (pow_ne_zero 3 h0) (by simpa using hne 1 3 (by norm_num) (by norm_num) (by norm_num))
      (by rw [← pow_succ']; exact hne1 4 (by norm_num) (by norm_num)))
    (add_inv_ne (pow_ne_zero 2 h0) (pow_ne_zero 3 h0) (hne 2 3 (by norm_num) (by norm_num) (by norm_num))
      (by rw [← pow_add]; exact hne1 5 (by norm_num) (by norm_num)))
    (seventh_root h) (seventh_root (h.pow_of_coprime 2 (by norm_num)))
    (seventh_root (h.pow_of_coprime 3 (by norm_num)))
  rw [← hr]
  constructor <;> intro h <;> linear_combination h

/-! ### Thirteenth roots -/

/-- The cubes in `(ℤ/13)ˣ` are `1, 5, 8, 12`. -/
theorem cubes : ∀ u : ZMod 13, (∃ v : ZMod 13, v ≠ 0 ∧ v ^ 3 = u) ↔ u = 1 ∨ u = 5 ∨ u = 8 ∨ u = 12 := by
  decide

/-- `A = ζ + ζ⁵ + ζ⁸ + ζ¹²`. -/
def A (ζ : ℂ) : ℂ := ζ + ζ ^ 5 + ζ ^ 8 + ζ ^ 12
/-- `B = ζ² + ζ¹⁰ + ζ³ + ζ¹¹`. -/
def B (ζ : ℂ) : ℂ := ζ ^ 2 + ζ ^ 10 + ζ ^ 3 + ζ ^ 11
/-- `C = ζ⁴ + ζ⁷ + ζ⁶ + ζ⁹`. -/
def C (ζ : ℂ) : ℂ := ζ ^ 4 + ζ ^ 7 + ζ ^ 6 + ζ ^ 9

/-- Counting the sixteen products gives `AB = A + 2B + C`. -/
theorem mul_AB {ζ : ℂ} (h : ζ ^ 13 = 1) : A ζ * B ζ = A ζ + 2 * B ζ + C ζ := by
  unfold A B C
  linear_combination
    (ζ ^ 2 + ζ ^ 3 + ζ ^ 5 + ζ ^ 6 + ζ + ζ ^ 9 + ζ ^ 2 + ζ ^ 10) * h

/-- `ζ ↦ ζ²` sends `A` to `B`, `B` to `C` and `C` to `A`. -/
theorem shift {ζ : ℂ} (h : ζ ^ 13 = 1) :
    A (ζ ^ 2) = B ζ ∧ B (ζ ^ 2) = C ζ ∧ C (ζ ^ 2) = A ζ := by
  unfold A B C
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (ζ ^ 3 + ζ ^ 11) * h
  · linear_combination (ζ ^ 7 + ζ ^ 9) * h
  · linear_combination (ζ + ζ ^ 5) * h

theorem thirteenth {ζ : ℂ} (h : IsPrimitiveRoot ζ 13) (x : ℂ) :
    x ^ 3 - x ^ 2 - 4 * x - 1 = 0 ↔ x = -A ζ ∨ x = -B ζ ∨ x = -C ζ := by
  have h13 := h.pow_eq_one
  have h13' : (ζ ^ 2) ^ 13 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h13, one_pow]
  have hs : ∑ i ∈ Finset.range 13, ζ ^ i = 0 := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have h1 : A ζ + B ζ + C ζ = -1 := by unfold A B C; linear_combination hs
  have hAB := mul_AB h13
  have hBC : B ζ * C ζ = B ζ + 2 * C ζ + A ζ := by
    have := mul_AB h13'
    rwa [(shift h13).1, (shift h13).2.1, (shift h13).2.2] at this
  have hCA : C ζ * A ζ = C ζ + 2 * A ζ + B ζ := by
    have := mul_AB (ζ := (ζ ^ 2) ^ 2) (by rw [← pow_mul, mul_comm, pow_mul, h13', one_pow])
    rwa [(shift h13').1, (shift h13').2.1, (shift h13').2.2, (shift h13).1, (shift h13).2.1,
      (shift h13).2.2] at this
  have h2 : A ζ * B ζ + B ζ * C ζ + C ζ * A ζ = -4 := by
    rw [hAB, hBC, hCA]; linear_combination 4 * h1
  have h3 : A ζ * B ζ * C ζ = -1 := by
    have e1 : A ζ * B ζ * C ζ = (B ζ - 1) * C ζ := by rw [hAB]; linear_combination C ζ * h1
    rw [e1, sub_mul, hBC]; linear_combination h1
  have h4 : x ^ 3 - x ^ 2 - 4 * x - 1 = (x - -A ζ) * ((x - -B ζ) * (x - -C ζ)) := by
    linear_combination -x ^ 2 * h1 - x * h2 - h3
  rw [h4, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `nt.kronecker-weber.eg-cubic`. All claims of the example. -/
theorem egCubic :
    -- the family
    (∀ a : ℤ, Irreducible (f a) ∧ IsCyclic (f a).Gal ∧ Nat.card (f a).Gal = 3 ∧
      (f a).discr = ((a : ℚ) ^ 2 + 3 * a + 9) ^ 2 ∧
      ∃ n : ℕ, 1 ≤ n ∧ (∀ r : ℂ, Polynomial.aeval r (f a) = 0 → r ∈ Abelian.cyc n) ∧
        (∀ m : ℕ, 1 ≤ m → (∀ r : ℂ, Polynomial.aeval r (f a) = 0 → r ∈ Abelian.cyc m) → n ≤ m) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          ¬ Algebra.IsUnramifiedIn (NumberField.RingOfIntegers (Kf a)) (Ideal.span {(p : ℤ)}) ∧
          (p : ℤ) ∣ a ^ 2 + 3 * a + 9) ∧
    -- ninth roots
    ((f 0).discr = 3 ^ 4 ∧ (∀ x : ℂ, Polynomial.aeval x (f 0) = x ^ 3 - 3 * x - 1) ∧
      (∀ x : ℂ, x ^ 3 - 3 * x - 1 = 0 ↔ x = (2 * Real.cos (Real.pi / 9) : ℝ) ∨
        x = (2 * Real.cos (7 * Real.pi / 9) : ℝ) ∨ x = (2 * Real.cos (13 * Real.pi / 9) : ℝ)) ∧
      2 * Real.cos (Real.pi / 9) = -(2 * Real.cos (8 * Real.pi / 9)) ∧
      ((2 * Real.cos (Real.pi / 9) : ℝ) : ℂ) =
        -(exp (2 * Real.pi * I / 9) ^ 4 + exp (2 * Real.pi * I / 9) ^ 5)) ∧
    -- seventh roots
    ((f (-1)).discr = 7 ^ 2 ∧ (∀ x : ℂ, Polynomial.aeval x (f (-1)) = x ^ 3 + x ^ 2 - 2 * x - 1) ∧
      ∀ ζ : ℂ, ζ = exp (2 * Real.pi * I / 7) → ∀ x : ℂ, x ^ 3 + x ^ 2 - 2 * x - 1 = 0 ↔
        x = ζ + ζ⁻¹ ∨ x = ζ ^ 2 + (ζ ^ 2)⁻¹ ∨ x = ζ ^ 3 + (ζ ^ 3)⁻¹) ∧
    -- thirteenth roots
    ((f 1).discr = 13 ^ 2 ∧ (∀ x : ℂ, Polynomial.aeval x (f 1) = x ^ 3 - x ^ 2 - 4 * x - 1) ∧
      (∀ u : ZMod 13, (∃ v : ZMod 13, v ≠ 0 ∧ v ^ 3 = u) ↔ u = 1 ∨ u = 5 ∨ u = 8 ∨ u = 12) ∧
      ∀ ζ : ℂ, ζ = exp (2 * Real.pi * I / 13) → ∀ x : ℂ, x ^ 3 - x ^ 2 - 4 * x - 1 = 0 ↔
        x = -(ζ + ζ ^ 5 + ζ ^ 8 + ζ ^ 12) ∨ x = -(ζ ^ 2 + ζ ^ 10 + ζ ^ 3 + ζ ^ 11) ∨
          x = -(ζ ^ 4 + ζ ^ 7 + ζ ^ 6 + ζ ^ 9)) := by
  refine ⟨family, ⟨by rw [f_discr]; norm_num, fun x => ?_, ninth, ninth_unity⟩,
    ⟨by rw [f_discr]; norm_num, fun x => ?_, ?_⟩, ⟨by rw [f_discr]; norm_num, fun x => ?_, cubes, ?_⟩⟩
  · rw [f_eval]; push_cast; ring
  · rw [f_eval]; push_cast; ring
  · rintro _ rfl x
    exact seventh (by simpa using isPrimitiveRoot_exp 7 (by norm_num)) x
  · rw [f_eval]; push_cast; ring
  · rintro _ rfl x
    exact thirteenth (by simpa using isPrimitiveRoot_exp 13 (by norm_num)) x

end Arche.Lessons.MissingAlgebra.KroneckerWeber.EgCubic
