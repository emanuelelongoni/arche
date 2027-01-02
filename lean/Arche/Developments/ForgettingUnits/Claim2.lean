import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.factors.associates.forgetting-units`, stated in
"Units in disguise".
The numbers `a + b √2` with integers `a`, `b` are Mathlib's ring `ℤ√2`, with `sqrtd` for `√2`.
-/

open Zsqrtd

/-- The number `a + b √2` as a real number. -/
noncomputable def toR : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)

/-- The unit `e = 3 + 2√2`, with the inverse `3 - 2√2`. -/
def e : (ℤ√2)ˣ := ⟨3 + 2 * sqrtd, 3 - 2 * sqrtd, by decide, by decide⟩

/-- `e = 3 + 2√2` is a unit with the inverse `3 - 2√2`, and as a real number it is greater than `1`.
We have `5 + 3√2 = (3 - √2) e` and `5 - 3√2 = (3 + √2) e⁻¹`. The powers `eⁿ` with `n ≥ 0`, so
also those with `n ≥ 1`, are pairwise different, and
`(3 + √2) eⁿ · (3 - √2) e⁻ⁿ = 7` for every integer `n`. -/
theorem certificate :
    (e : ℤ√2) = 3 + 2 * sqrtd ∧ ((e⁻¹ : (ℤ√2)ˣ) : ℤ√2) = 3 - 2 * sqrtd ∧
    (3 + 2 * sqrtd : ℤ√2) * (3 - 2 * sqrtd) = 1 ∧
    (toR e = 3 + 2 * √2 ∧ 1 < toR e) ∧
    (5 + 3 * sqrtd : ℤ√2) = (3 - sqrtd) * (e : ℤ√2) ∧
    (5 - 3 * sqrtd : ℤ√2) = (3 + sqrtd) * ((e⁻¹ : (ℤ√2)ˣ) : ℤ√2) ∧
    (∀ m n : ℕ, m ≠ n → (e : ℤ√2) ^ m ≠ (e : ℤ√2) ^ n) ∧
    (∀ n : ℤ, ((3 + sqrtd) * ((e ^ n : (ℤ√2)ˣ) : ℤ√2)) *
      ((3 - sqrtd) * ((e ^ (-n) : (ℤ√2)ˣ) : ℤ√2)) = 7) := by
  have he : toR e = 3 + 2 * √2 := by
    rw [show (e : ℤ√2) = ⟨3, 2⟩ by decide]
    simp [toR, Zsqrtd.toReal]
  have h1 : 1 < toR e := by rw [he]; linarith [Real.sqrt_nonneg 2]
  refine ⟨by decide, by decide, by decide, ⟨he, h1⟩, by decide, by decide, fun m n hmn h => ?_,
    fun n => ?_⟩
  · have := congrArg toR h
    rw [map_pow, map_pow] at this
    exact hmn ((pow_right_strictMono₀ h1).injective this)
  · rw [mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      mul_one]
    decide

end Arche.Developments.ForgettingUnits.Claim2
