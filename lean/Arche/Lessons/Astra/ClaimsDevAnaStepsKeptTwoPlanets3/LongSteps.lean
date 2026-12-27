import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets3.LongSteps

open Filter

theorem certificate (h : ℝ) (hh : 0 < h) (q p : ℕ → ℝ)
    (hq : q 0 = 1) (hp : p 0 = 0)
    (stepP : ∀ k, p (k+1) = p k - h * q k)
    (stepQ : ∀ k, q (k+1) = q k + h * p (k+1)) :
    (∀ k, q k^2 + p k^2 - h*q k*p k = 1) ∧
    (h < 2 → ∃ B : ℝ, ∀ k, q k^2 + p k^2 ≤ B) ∧
    (2 ≤ h → Tendsto (fun k => q k^2 + p k^2) atTop atTop) := by
  have inv (k : ℕ) : q k^2 + p k^2 - h*q k*p k = 1 := by
    induction k with
    | zero => simp [hq,hp]
    | succ k => rw [stepQ,stepP]; convert ‹q k^2 + p k^2 - h*q k*p k = 1› using 1; ring
  refine ⟨inv,fun lt => ⟨2/(2-h),fun k => ?_⟩,fun ge => ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < 2-h)).mpr
    nlinarith [inv k, mul_nonneg hh.le (sq_nonneg (q k - p k))]
  · have grow (k : ℕ) : |p k| + 1 ≤ |q k| ∧ 2*(k:ℝ) ≤ |p k| := by
      induction k with
      | zero => simp [hp,hq]
      | succ k ih =>
        have a := abs_sub (p k) (p (k+1))
        rw [show p k - p (k+1) = h * q k by rw [stepP]; ring, abs_mul, abs_of_pos hh] at a
        have b := abs_sub (q (k+1)) (q k)
        rw [show q (k+1) - q k = h * p (k+1) by rw [stepQ]; ring, abs_mul, abs_of_pos hh] at b
        have ap : |q k| + 1 ≤ |p (k+1)| := by
          nlinarith [ih.1, mul_le_mul_of_nonneg_right ge (abs_nonneg (q k))]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_right ge (abs_nonneg (p (k+1)))]
        · push_cast; linarith [ih.1,ih.2]
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    intro k
    nlinarith [(grow k).1,(grow k).2, sq_abs (q k), sq_nonneg (p k), sq_nonneg (|q k|-1)]

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets3.LongSteps
