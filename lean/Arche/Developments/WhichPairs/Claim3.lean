import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim3

open Polynomial Complex

/-!
Certificate for the claim `m3` of `dev.ring.factoring.quartic.which-pairs`, stated in
the section "Draw the roots".
-/

/-- The number `√2` as a complex number has the square `2`. -/
theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The claim `m3`. The complex numbers `z` with `z ^ 4 + 4 = 0` are `1 + i`, `1 - i`, `-1 + i` and
`-1 - i`, and those with `z ^ 4 + 1 = 0` are these divided by `√2`. Each of the three ways to join
the four roots to pairs gives a factorisation, written first with the factors `X - r` and then
multiplied out. -/
theorem certificate :
    ({z : ℂ | z ^ 4 + 4 = 0} = {1 + I, 1 - I, -1 + I, -1 - I}) ∧
    ({z : ℂ | z ^ 4 + 1 = 0} =
      {(1 + I) / (√2 : ℝ), (1 - I) / (√2 : ℝ), (-1 + I) / (√2 : ℝ), (-1 - I) / (√2 : ℝ)}) ∧
    ([1 + I, 1 - I, -1 + I, -1 - I].Nodup) ∧
    (((X - C (1 + I)) * (X - C (1 - I)) = X ^ 2 - 2 * X + 2 ∧
        (X - C (-1 + I)) * (X - C (-1 - I)) = X ^ 2 + 2 * X + 2) ∧
      ((X - C (1 + I)) * (X - C (-1 + I)) = X ^ 2 - C (2 * I) * X - 2 ∧
        (X - C (1 - I)) * (X - C (-1 - I)) = X ^ 2 + C (2 * I) * X - 2) ∧
      ((X - C (1 + I)) * (X - C (-1 - I)) = X ^ 2 - C (2 * I) ∧
        (X - C (1 - I)) * (X - C (-1 + I)) = X ^ 2 + C (2 * I))) ∧
    ((X ^ 4 + 4 : ℂ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) ∧
      (X ^ 4 + 4 : ℂ[X]) = (X ^ 2 - C (2 * I) * X - 2) * (X ^ 2 + C (2 * I) * X - 2) ∧
      (X ^ 4 + 4 : ℂ[X]) = (X ^ 2 - C (2 * I)) * (X ^ 2 + C (2 * I))) ∧
    (∀ s : ℂ, s = (√2 : ℝ) →
      (((X - C ((1 + I) / s)) * (X - C ((1 - I) / s)) = X ^ 2 - C s * X + 1 ∧
          (X - C ((-1 + I) / s)) * (X - C ((-1 - I) / s)) = X ^ 2 + C s * X + 1) ∧
        ((X - C ((1 + I) / s)) * (X - C ((-1 + I) / s)) = X ^ 2 - C (s * I) * X - 1 ∧
          (X - C ((1 - I) / s)) * (X - C ((-1 - I) / s)) = X ^ 2 + C (s * I) * X - 1) ∧
        ((X - C ((1 + I) / s)) * (X - C ((-1 - I) / s)) = X ^ 2 - C I ∧
          (X - C ((1 - I) / s)) * (X - C ((-1 + I) / s)) = X ^ 2 + C I)) ∧
      (X ^ 4 + 1 : ℂ[X]) = (X ^ 2 - C s * X + 1) * (X ^ 2 + C s * X + 1) ∧
      (X ^ 4 + 1 : ℂ[X]) = (X ^ 2 - C (s * I) * X - 1) * (X ^ 2 + C (s * I) * X - 1) ∧
      (X ^ 4 + 1 : ℂ[X]) = (X ^ 2 - C I) * (X ^ 2 + C I)) := by
  have hI : I ^ 2 = -1 := I_sq
  have cI : (C I ^ 2 : ℂ[X]) = -1 := by rw [← C_pow, hI, C_neg, C_1]
  have c2 : (C 2 : ℂ[X]) = 2 := C_ofNat 2
  have roots : ∀ z : ℂ, z ^ 4 + 4 = 0 ↔ z = 1 + I ∨ z = 1 - I ∨ z = -1 + I ∨ z = -1 - I := by
    intro z
    have e : z ^ 4 + 4 = (z - (1 + I)) * ((z - (1 - I)) * ((z - (-1 + I)) * (z - (-1 - I)))) := by
      linear_combination (2 * z ^ 2 - I ^ 2 + 3) * hI
    rw [e, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [sub_eq_zero]
  have hs := sqrt_two_sq
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  refine ⟨Set.ext roots, Set.ext fun z => ?_, ?_, ?_, ⟨by ring, ?_, ?_⟩, ?_⟩
  · change z ^ 4 + 1 = 0 ↔ z = _ ∨ z = _ ∨ z = _ ∨ z = _
    simp only [eq_div_iff hs0]
    rw [← roots (z * (√2 : ℝ))]
    have e : (z * (√2 : ℝ)) ^ 4 + 4 = 4 * (z ^ 4 + 1) := by
      linear_combination z ^ 4 * (((√2 : ℝ) : ℂ) ^ 2 + 2) * hs
    rw [e]
    simp
  · simp [Complex.ext_iff]
    norm_num
  · simp only [map_add, map_sub, map_neg, map_mul, C_1, c2]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination -cI
    · linear_combination -cI
    · linear_combination cI
    · linear_combination cI
    · linear_combination -cI
    · linear_combination -cI
  · simp only [map_mul, c2]
    linear_combination 4 * X ^ 2 * cI
  · simp only [map_mul, c2]
    linear_combination 4 * cI
  · rintro s rfl
    generalize ((√2 : ℝ) : ℂ) = s at hs hs0
    have cs : (C s ^ 2 : ℂ[X]) = 2 := by rw [← C_pow, hs, c2]
    -- sum and product of a pair determine the factor
    have pair : ∀ a b u v : ℂ, a / s + b / s = u → a / s * (b / s) = v →
        ((X - C (a / s)) * (X - C (b / s)) : ℂ[X]) = X ^ 2 - C u * X + C v := by
      rintro a b _ _ rfl rfl
      simp only [map_add, map_mul]
      ring
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [pair _ _ s 1 (by field_simp; linear_combination -hs)
        (by field_simp; linear_combination -hI - hs), C_1]
    · rw [pair _ _ (-s) 1 (by field_simp; linear_combination hs)
        (by field_simp; linear_combination -hI - hs), C_1, C_neg]
      ring
    · rw [pair _ _ (s * I) (-1) (by field_simp; linear_combination -I * hs)
        (by field_simp; linear_combination hI + hs), C_neg, C_1]
      ring
    · rw [pair _ _ (-(s * I)) (-1) (by field_simp; linear_combination I * hs)
        (by field_simp; linear_combination hI + hs), C_neg, C_neg, C_1]
      ring
    · rw [pair _ _ 0 (-I) (by ring) (by field_simp; linear_combination -hI + I * hs), C_neg, C_0]
      ring
    · rw [pair _ _ 0 I (by ring) (by field_simp; linear_combination -hI - I * hs), C_0]
      ring
    · linear_combination X ^ 2 * cs
    · simp only [map_mul]
      linear_combination X ^ 2 * C I ^ 2 * cs + 2 * X ^ 2 * cI
    · linear_combination cI

end Arche.Developments.WhichPairs.Claim3
