import Arche.Lessons.Astra.ClaimsDevNtWholePowersWhichNumbersAreWhole1.Power
import Arche.Lessons.QuadraticIdeals.Integers

namespace Arche.Lessons.Astra.ClaimsDevNtWholePowersWhichNumbersAreWhole1.Quadratic

open Arche.Lessons.QuadraticIdeals.Integers (K traceNorm)

/-- Nonsquareness alone suffices to embed the quadratic algebra into the reals. -/
lemma criterion (d : ℤ) (hd : 2 ≤ d) (ns : ¬ IsSquare d) (x y : ℚ) :
    let a := (x : ℝ) + y * √(d : ℝ)
    let b := (x : ℝ) - y * √(d : ℝ)
    IsIntegral ℤ a ↔ (∃ t : ℤ, a + b = t) ∧ ∃ n : ℤ, a * b = n := by
  have pos : 0 ≤ d := by omega
  have sqd : (√(d : ℝ))^2 = d := Real.sq_sqrt (by exact_mod_cast pos)
  let F : K d →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨√(d : ℝ), by
    simp [Algebra.smul_def, ← sq, sqd]⟩
  have val (z : K d) : F z = (z.re : ℝ) + z.im * √(d : ℝ) := by
    simp [F, QuadraticAlgebra.lift, Algebra.smul_def]
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [val] at hz
    have him : z.im = 0 := by
      by_contra hn
      apply ((irrational_sqrt_intCast_iff_of_nonneg pos).mpr ns).ne_rat (-z.re / z.im)
      push_cast
      rw [eq_div_iff (by exact_mod_cast hn : (z.im : ℝ) ≠ 0)]
      linear_combination hz
    rw [him] at hz
    exact QuadraticAlgebra.ext (by simpa using hz) him
  have h := isIntegral_algHom_iff (F.restrictScalars ℤ) inj (x := (⟨x,y⟩ : K d))
  rw [AlgHom.restrictScalars_apply, val, traceNorm] at h
  dsimp only at h ⊢
  rw [h]
  have tr : (x : ℝ) + y * √(d : ℝ) + (x - y * √(d : ℝ)) = ((2*x : ℚ) : ℝ) := by
    push_cast
    ring
  have norm : ((x : ℝ) + y * √(d : ℝ)) * (x - y * √(d : ℝ)) =
      ((x^2 - d*y^2 : ℚ) : ℝ) := by
    push_cast
    rw [← sq_sub_sq, mul_pow, sqd]
    ring
  rw [tr, norm]
  norm_cast
  exact ⟨fun ⟨u,n,hu,hn⟩ => ⟨⟨u,hu⟩,n,hn⟩, fun ⟨⟨u,hu⟩,n,hn⟩ => ⟨u,n,hu,hn⟩⟩

theorem certificate (d a b c : ℤ) (hd : 2 ≤ d) (ns : ¬ IsSquare d)
    (_hb : b ≠ 0) (_hc : 1 ≤ c) :
    let α := (a + b * √(d : ℝ)) / c
    let β := (a - b * √(d : ℝ)) / c
    IsIntegral ℤ α ↔ ∀ k : ℕ, 1 ≤ k → ∃ z : ℤ, α^k + β^k = z := by
  dsimp only
  rw [← Power.sums]
  simpa only [Rat.cast_div, Rat.cast_intCast, add_div, sub_div, div_mul_eq_mul_div]
    using criterion d hd ns (a / (c : ℚ)) (b / (c : ℚ))

end Arche.Lessons.Astra.ClaimsDevNtWholePowersWhichNumbersAreWhole1.Quadratic
