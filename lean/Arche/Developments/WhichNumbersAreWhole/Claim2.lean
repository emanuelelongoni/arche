import Mathlib

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the pause
on four numbers and in the example with `√2 + √3`.

`aeval z p = 0` says that `z` is a root of the polynomial `p`. `√` is the real square root.
-/

open Polynomial

/-- The claim `m2`. -/
theorem certificate :
    -- there is exactly one real cube root of 10, and it is a root of X³ - 10
    (∃! θ : ℝ, θ ^ 3 = 10) ∧
    (∀ θ : ℝ, θ ^ 3 = 10 → aeval θ (X ^ 3 - 10 : ℤ[X]) = 0) ∧
    -- i is a root of X² + 1
    aeval Complex.I (X ^ 2 + 1 : ℤ[X]) = 0 ∧
    -- φ is a root of X² - X - 1
    aeval ((1 + √5) / 2 : ℝ) (X ^ 2 - X - 1 : ℤ[X]) = 0 ∧
    -- √(2 + √3) is a root of X⁴ - 4X² + 1
    aeval √(2 + √3) (X ^ 4 - 4 * X ^ 2 + 1 : ℤ[X]) = 0 ∧
    -- the four polynomials have the leading coefficient 1
    ((X ^ 3 - 10 : ℤ[X]).Monic ∧ (X ^ 2 + 1 : ℤ[X]).Monic ∧ (X ^ 2 - X - 1 : ℤ[X]).Monic ∧
      (X ^ 4 - 4 * X ^ 2 + 1 : ℤ[X]).Monic) ∧
    -- the products of α = √2 + √3 with 1, √2, √3, √6
    (∀ α : ℝ, α = √2 + √3 →
      α * 1 = √2 + √3 ∧ α * √2 = 2 + √6 ∧ α * √3 = 3 + √6 ∧ α * √6 = 3 * √2 + 2 * √3) := by
  have s2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s6 : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have sw : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  refine ⟨⟨(10 : ℝ) ^ (1 / 3 : ℝ), ?_, fun t (ht : t ^ 3 = 10) => ?_⟩, fun θ h => by simp [h, map_ofNat],
    by simp, ?_, ?_, ⟨by monicity!, by monicity!, by monicity!, by monicity!⟩, ?_⟩
  · change ((10 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 10
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  · refine (Odd.strictMono_pow (by decide : Odd 3)).injective ?_
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  · simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination s5 / 4
  · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    linear_combination (√(2 + √3) ^ 2 + √3 - 2) * sw + s3
  · rintro α rfl
    rw [s6]
    exact ⟨by ring, by linear_combination s2, by linear_combination s3,
      by linear_combination √3 * s2 + √2 * s3⟩

end Arche.Developments.WhichNumbersAreWhole.Claim2
