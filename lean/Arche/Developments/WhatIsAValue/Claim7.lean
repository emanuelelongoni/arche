import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.points.first.what-is-a-value`, stated in the problem "An equation, read at one place".
-/

/-- Part (a), read at `5`. -/
theorem no_solution (x y : ℤ) : 15 * x ^ 2 - 7 * y ^ 2 ≠ 9 := by
  intro h
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h5
  generalize (x : ZMod 5) = a at h5
  generalize (y : ZMod 5) = b at h5
  revert a b
  decide

/-- At `3` a sum of two squares is `0` only if both numbers are. -/
theorem three_dvd {x y t : ℤ} (h : x ^ 2 + y ^ 2 = 3 * t) : 3 ∣ x ∧ 3 ∣ y := by
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  have key : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = 3 * c → a = 0 ∧ b = 0 := by decide
  have := key _ _ _ h3
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 this.1, (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 this.2⟩

/-- Part (b), in integers. -/
theorem integer_zero (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → x ^ 2 + y ^ 2 = 3 * z ^ 2 →
    x = 0 ∧ y = 0 ∧ z = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn h
    by_cases hz : z = 0
    · subst hz
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y], rfl⟩
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := three_dvd h
    have h' : z ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linarith
    obtain ⟨c, rfl⟩ : 3 ∣ z := Int.prime_three.dvd_of_dvd_pow ⟨_, h'⟩
    obtain ⟨-, -, hc⟩ := ih c.natAbs (by omega) a b c rfl (by linarith)
    omega

/-- Parts (b) and (c), in rational numbers. -/
theorem rational_zero (x y z : ℚ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  -- multiply by a common denominator
  have hx := x.den_ne_zero
  have hy := y.den_ne_zero
  have hz := z.den_ne_zero
  have ex := Rat.mul_den_eq_num x
  have ey := Rat.mul_den_eq_num y
  have ez := Rat.mul_den_eq_num z
  have key := integer_zero _ (x.num * (y.den * z.den)) (y.num * (x.den * z.den)) (z.num * (x.den * y.den)) rfl (by
    have : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 2 + ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 2 =
        3 * ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [← ex, ← ey, ← ez]
      linear_combination ((x.den : ℚ) * y.den * z.den) ^ 2 * h
    exact_mod_cast this)
  simpa [hx, hy, hz] using key

/-- The claim `m7`. -/
theorem certificate :
    (¬ ∃ x y : ℤ, 15 * x ^ 2 - 7 * y ^ 2 = 9) ∧
    (∀ x y z : ℚ, x ^ 2 + y ^ 2 = 3 * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    ∃ x y z : ℝ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 + y ^ 2 = 3 * z ^ 2 := by
  refine ⟨fun ⟨x, y, h⟩ => no_solution x y h, rational_zero, √3, 0, 1, fun h => one_ne_zero h.2.2, ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end Arche.Developments.WhatIsAValue.Claim7
