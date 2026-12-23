import Mathlib

namespace Arche.Lessons.CommutativeRings.Half

open Polynomial Real

private theorem conjugates (p : ℤ[X]) :
    ∃ a b : ℚ, aeval ((1 + √3)/2) p = (a : ℝ) + b * √3 ∧
      aeval ((1 - √3)/2) p = (a : ℝ) - b * √3 := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,h,k⟩ := hp
    obtain ⟨c,d,l,m⟩ := hq
    refine ⟨a+c,b+d, ?_, ?_⟩ <;> simp only [map_add, h,k,l,m, Rat.cast_add] <;> ring
  | monomial n t ih =>
    obtain ⟨a,b,h,k⟩ := ih
    refine ⟨(a+3*b)/2,(a+b)/2, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X]
      push_cast
      linear_combination (b:ℝ)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    · rw [pow_succ, ← mul_assoc, map_mul, k, aeval_X]
      push_cast
      linear_combination (b:ℝ)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

/-- x.ring.comm.half.solution. -/
theorem certificate : IsIntegral ℤ ((1 + √5)/2) ∧ ¬ IsIntegral ℤ ((1 + √3)/2) := by
  constructor
  · refine ⟨X^2 - (X+1), monic_X_pow_sub (by compute_degree!), ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_pow, map_add, aeval_X, map_one]
    linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5) / 4
  intro hz
  have hc : IsIntegral ℤ ((1 - √3)/2) := by
    obtain ⟨p,hp,e⟩ := hz
    obtain ⟨a,b,h,k⟩ := conjugates p
    rw [← aeval_def, h] at e
    have zero : b = 0 := by
      by_contra hb
      have irr : Irrational (√3) := by simpa using Nat.prime_three.irrational_sqrt
      apply irr
      refine ⟨-a/b, ?_⟩
      push_cast
      rw [div_eq_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)]
      linarith
    refine ⟨p,hp,?_⟩
    rw [← aeval_def,k]
    simpa [zero] using e
  have prod := hz.mul hc
  rw [show (1 + √3)/2 * ((1 - √3)/2) = ((-1/2 : ℚ) : ℝ) by
    push_cast
    linear_combination -Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) / 4] at prod
  have rat : IsIntegral ℤ (-1/2 : ℚ) := isIntegral_ratCast_iff.mp prod
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.integer_of_integral rat
  change (n : ℚ) = -1/2 at hn
  have eq : n * 2 = -1 := by exact_mod_cast (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hn
  omega

end Arche.Lessons.CommutativeRings.Half
