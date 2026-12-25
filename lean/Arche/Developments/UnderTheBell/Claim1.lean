import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Real Set

namespace Arche.Developments.UnderTheBell.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.integral.gaussian.under-the-bell`: the line about `π`
at the opening of the page.
-/

/-- The numerator, `x⁴(1 - x)⁴`. -/
noncomputable def top (x : ℝ) : ℝ := x ^ 4 * (1 - x) ^ 4

/-- The function of the opening, `x⁴(1 - x)⁴ / (1 + x²)`. -/
noncomputable def f (x : ℝ) : ℝ := x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2)

theorem continuous_top : Continuous top := by unfold top; fun_prop

theorem continuous_f : Continuous f := by
  unfold f
  fun_prop (disch := intro x; positivity)

theorem division (x : ℝ) :
    f x = x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 4 * x ^ 2 + 4 - 4 / (1 + x ^ 2) := by
  unfold f
  have : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem integral_top : ∫ x in (0 : ℝ)..1, top x = 1 / 630 := by
  have e : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 5 / 5 - 4 * (x ^ 6 / 6) + 6 * (x ^ 7 / 7)
      - 4 * (x ^ 8 / 8) + x ^ 9 / 9) (top x) x := by
    intro x
    have p (n : ℕ) := (hasDerivAt_pow n x).div_const (n : ℝ)
    convert ((((p 5).sub ((p 6).const_mul 4)).add ((p 7).const_mul 6)).sub
      ((p 8).const_mul 4)).add (p 9) using 1
    unfold top
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    (continuous_top.intervalIntegrable _ _)]
  norm_num

/-- Powers and the arcus tangens, read backwards. -/
theorem integral_f : ∫ x in (0 : ℝ)..1, f x = 22 / 7 - π := by
  have e : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 7 / 7 - 4 * (x ^ 6 / 6) + 5 * (x ^ 5 / 5)
      - 4 * (x ^ 3 / 3) + 4 * x - 4 * arctan x) (f x) x := by
    intro x
    have p (n : ℕ) := (hasDerivAt_pow n x).div_const (n : ℝ)
    convert ((((((p 7).sub ((p 6).const_mul 4)).add ((p 5).const_mul 5)).sub
      ((p 3).const_mul 4)).add ((hasDerivAt_id' x).const_mul 4)).sub
      ((hasDerivAt_arctan x).const_mul 4)) using 1
    rw [division]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    (continuous_f.intervalIntegrable _ _)]
  norm_num [arctan_one]
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the division
    (∀ x : ℝ, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) =
      x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 4 * x ^ 2 + 4 - 4 / (1 + x ^ 2)) ∧
    -- the area
    ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) = 22 / 7 - π ∧
    -- its size, and the area under the numerator
    ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 = 1 / 630 ∧
    1 / 1260 < ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) ∧
    ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) < 1 / 630 ∧
    -- the function and its area are positive, and so `π < 22/7`
    (∀ x : ℝ, 0 < x → x < 1 → 0 < x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2)) ∧
    0 < ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) ∧
    π < 22 / 7 ∧
    -- the first digits of the area
    0.00126 < ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) ∧
    ∫ x in (0 : ℝ)..1, x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) < 0.00127 ∧
    -- `x(1 - x)` is largest at `1/2` and only there
    (∀ x : ℝ, x * (1 - x) ≤ 1 / 2 * (1 - 1 / 2)) ∧
    (∀ x : ℝ, x * (1 - x) = 1 / 2 * (1 - 1 / 2) → x = 1 / 2) ∧
    -- the value there, and a bound for all values from 0 to 1
    (1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4 / (1 + (1 / 2) ^ 2) = 1 / 320 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2) ≤ 1 / 256 := by
  have i1 := integral_f
  have i2 := integral_top
  have c1 := continuous_f
  have c2 := continuous_top
  have pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < top x := fun x h0 h1 => by
    have : 0 < 1 - x := by linarith
    unfold top; positivity
  have nn : ∀ x : ℝ, 0 ≤ top x := fun x => by unfold top; positivity
  have fe (x : ℝ) : f x = top x / (1 + x ^ 2) := rfl
  have low : 1 / 1260 < ∫ x in (0 : ℝ)..1, f x := by
    have h : ∫ x in (0 : ℝ)..1, 1 / 2 * top x < ∫ x in (0 : ℝ)..1, f x := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
        (by fun_prop) c1.continuousOn (fun x hx => ?_) ⟨1 / 2, by norm_num, ?_⟩
      · rw [fe, le_div_iff₀ (by positivity)]
        nlinarith [nn x, mul_nonneg (nn x) (by nlinarith [hx.1, hx.2] : 0 ≤ 1 - x ^ 2)]
      · norm_num [f, top]
    rw [intervalIntegral.integral_const_mul, i2] at h
    linarith
  have high : ∫ x in (0 : ℝ)..1, f x < 1 / 630 := by
    rw [← i2]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
        c1.continuousOn c2.continuousOn (fun x _ => ?_) ⟨1 / 2, by norm_num, ?_⟩
    · exact div_le_self (nn x) (by nlinarith [sq_nonneg x])
    · norm_num [f, top]
  refine ⟨division, i1, i2, low, high, ?_, lt_trans (by norm_num) low, ?_, ?_, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · intro x h0 h1
    exact div_pos (pos x h0 h1) (by positivity)
  · linarith
  · change _ < ∫ x in (0 : ℝ)..1, f x
    linarith [pi_lt_d6]
  · change ∫ x in (0 : ℝ)..1, f x < _
    linarith [pi_gt_d6]
  · intro x
    nlinarith [sq_nonneg (x - 1 / 2)]
  · intro x h
    have : (x - 1 / 2) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · intro x h0 h1
    have a : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
    have b : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    refine (div_le_self (nn x) (by nlinarith [sq_nonneg x])).trans ?_
    unfold top
    rw [← mul_pow]
    exact (pow_le_pow_left₀ a b 4).trans (by norm_num)

end Arche.Developments.UnderTheBell.Claim1
