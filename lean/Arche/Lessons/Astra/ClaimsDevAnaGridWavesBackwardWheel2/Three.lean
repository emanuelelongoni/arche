import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Alias

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Three
open Alias Real
noncomputable section

def gamma (f : ℝ → ℂ) (j : ℤ) :=
  (f 0 * wave (-j) 0 + f (2*π/3) * wave (-j) (2*π/3) +
    f (4*π/3) * wave (-j) (4*π/3)) / 3

def interp (f : ℝ → ℂ) (x : ℝ) :=
  gamma f (-1) * wave (-1) x + gamma f 0 * wave 0 x + gamma f 1 * wave 1 x

theorem three_points (f : ℝ → ℂ) (a : f 0 = 3) (b : f (2*π/3) = 0) (c : f (4*π/3) = 0) :
    (∀ j, gamma f j = 1) ∧ interp f π = -1 ∧
    (∀ x, interp f x = 1 + 2 * (Real.cos x : ℂ)) ∧
    interp f 0 = 3 ∧ interp f (2*π/3) = 0 ∧ interp f (4*π/3) = 0 := by
  have coeff (j : ℤ) : gamma f j = 1 := by norm_num [gamma, wave, a,b,c]
  have form (x : ℝ) : interp f x = 1 + 2 * (Real.cos x : ℂ) := by
    simp only [interp, coeff, one_mul, wave, Complex.ofReal_cos, Complex.cos]
    norm_num
    ring
  refine ⟨coeff, ?_, form, ?_, ?_, ?_⟩
  · norm_num [form]
  · norm_num [form]
  · rw [form, show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [form, show 4*π/3 = π/3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Three
