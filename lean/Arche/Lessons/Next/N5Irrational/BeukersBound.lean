import Mathlib
import Arche.Lessons.Approximation.ZetaThreeIntegrals

/-! The exact size of Beukers' integrals for `ζ(3)`. -/

namespace Arche.Lessons.Next.N5Irrational.BeukersBound
open MeasureTheory Set
open Arche.Lessons.Approximation.ZetaThreeIntegrals

/-- The quotient `K(x,y,w)` whose `n`-th power stands in the integral. -/
noncomputable def K (x y w : ℝ) : ℝ :=
  x * (1 - x) * (y * (1 - y)) * (w * (1 - w)) / (1 - (1 - x * y) * w)

/-- Step 1. The third variable. -/
lemma third_variable {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    w * (1 - w) / (1 - (1 - t) * w) ≤ 1 / (1 + √t) ^ 2 := by
  have q : 0 < 1 - (1 - t) * w := Q_pos ht.1 (Ioo_subset_Icc_self hw)
  have r : 0 ≤ √t := Real.sqrt_nonneg t
  have s : √t ^ 2 = t := Real.sq_sqrt ht.1.le
  have key : ((1 - w) + t * w) * ((1 - w) + w) - (1 + √t) ^ 2 * (w * (1 - w)) =
      ((1 - w) - √t * w) ^ 2 := by
    linear_combination (-w * (1 - w) - w ^ 2) * s
  rw [div_le_div_iff₀ q (by positivity)]
  nlinarith [sq_nonneg ((1 - w) - √t * w)]

/-- The inequality of the third step for the logarithm of two, by completing the square. -/
lemma log_two_quotient {s : ℝ} (h0 : 0 ≤ s) : s * (1 - s) / (1 + s) ≤ 3 - 2 * √2 := by
  have r : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : (3 - 2 * √2) * (1 + s) - s * (1 - s) = (s - (√2 - 1)) ^ 2 := by
    linear_combination -r
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (s - (√2 - 1))]

/-- Step 2. The first two variables: `K ≤ (√2 - 1)⁴` on the open cube. -/
lemma K_le {x y w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) : K x y w ≤ (√2 - 1) ^ 4 := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  have t0 : 0 < x * y := mul_pos x0 y0
  have t1 : x * y < 1 := by nlinarith
  have hs : √(x * y) ^ 2 = x * y := Real.sq_sqrt t0.le
  have third := third_variable ⟨t0, t1⟩ hw
  have s0 : 0 < √(x * y) := Real.sqrt_pos.mpr t0
  have s1 : √(x * y) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using t1
  generalize √(x * y) = s at *
  -- the two means
  have mean : 2 * s ≤ x + y := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (x - y)]
  have pair : (1 - x) * (1 - y) ≤ (1 - s) ^ 2 := by nlinarith
  have r : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc K x y w = s ^ 2 * ((1 - x) * (1 - y)) * (w * (1 - w) / (1 - (1 - x * y) * w)) := by
        rw [K, hs]; ring
    _ ≤ s ^ 2 * (1 - s) ^ 2 * (1 / (1 + s) ^ 2) := by
        have : 0 ≤ w * (1 - w) / (1 - (1 - x * y) * w) :=
          div_nonneg (mul_nonneg hw.1.le (by linarith [hw.2]))
            (Q_pos t0 (Ioo_subset_Icc_self hw)).le
        gcongr
    _ = (s * (1 - s) / (1 + s)) ^ 2 := by rw [div_pow]; ring
    _ ≤ (3 - 2 * √2) ^ 2 := by
        have : 0 ≤ s * (1 - s) / (1 + s) :=
          div_nonneg (mul_nonneg s0.le (by linarith)) (by linarith)
        gcongr
        exact log_two_quotient s0.le
    _ = (√2 - 1) ^ 4 := by
        linear_combination (-(√2 ^ 2) + 4 * √2 - 4) * r

/-- The integrand of the fifth step is positive and at most `(√2-1)^{4n}/(1-(1-xy)w)`. -/
lemma bound (n : ℕ) : ∀ᵐ p ∂ν, G4 n p ≤ (√2 - 1) ^ (4 * n) * (1 / Q p) := by
  filter_upwards [aeQ] with p ⟨q, ⟨hx, hy⟩, hw⟩
  have a1 : 0 < 1 - p.1.1 := by linarith [hx.2]
  have a2 : 0 < 1 - p.1.2 := by linarith [hy.2]
  have a3 : 0 < 1 - p.2 := by linarith [hw.2]
  have := hx.1
  have := hy.1
  have := hw.1
  have e : G4 n p = K p.1.1 p.1.2 p.2 ^ n * (1 / Q p) := by
    change _ = (p.1.1 * (1 - p.1.1) * (p.1.2 * (1 - p.1.2)) * (p.2 * (1 - p.2)) / Q p) ^ n * _
    unfold G4; rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; field_simp; ring
  have nn : 0 ≤ K p.1.1 p.1.2 p.2 := by
    change 0 ≤ _ / Q p
    positivity
  rw [e, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (K_le hx hy hw) n) (by positivity)

/-- The numerical value of the constant. -/
lemma constant : (√2 - 1) ^ 4 = 17 - 12 * √2 ∧ 17 - 12 * √2 < 1 / 33.9 := by
  have r : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have big : 33.9 < 17 + 12 * √2 := by
    have : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have prod : (17 - 12 * √2) * (17 + 12 * √2) = 1 := by linear_combination -144 * r
  refine ⟨by linear_combination (√2 ^ 2 - 4 * √2 + 8) * r, ?_⟩
  rw [eq_div_of_mul_eq (by positivity) prod]
  exact one_div_lt_one_div_of_lt (by norm_num) big

/-- nt.irrational.beukers-bound.proof. The bound for Beukers' integrals `I n`, and the size of
the constant. -/
theorem beukers_bound :
    (∀ n : ℕ, 0 < I n ∧ I n ≤ 2 * (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3) * (√2 - 1) ^ (4 * n)) ∧
    (√2 - 1) ^ 4 = 17 - 12 * √2 ∧ 17 - 12 * √2 < 1 / 33.9 := by
  refine ⟨fun n => ?_, constant⟩
  change 0 < I n ∧ I n ≤ 2 * zeta3 * (√2 - 1) ^ (4 * n)
  rw [fifth]
  have pos : ∀ᵐ p ∂ν, 0 < G4 n p := by filter_upwards [bound4 n] with p h using h.1
  have nn : 0 ≤ᵐ[ν] G4 n := by filter_upwards [pos] with p h using h.le
  constructor
  · refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun h => ?_
    have z := (integral_eq_zero_iff_of_nonneg_ae nn (int4 n)).mp h.symm
    obtain ⟨p, h1, h2⟩ := (z.and pos).exists
    exact h2.ne' h1
  · calc _ ≤ ∫ p, (√2 - 1) ^ (4 * n) * (1 / Q p) ∂ν :=
          integral_mono_ae (int4 n) (kernel.1.const_mul _) (bound n)
      _ = _ := by rw [integral_const_mul, kernel.2]; ring

end Arche.Lessons.Next.N5Irrational.BeukersBound
