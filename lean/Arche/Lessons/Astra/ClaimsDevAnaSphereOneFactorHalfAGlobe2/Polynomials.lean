import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear

namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Polynomials

noncomputable section

def Lap (p : ℝ → ℝ → ℝ → ℂ) (x y z : ℝ) : ℂ :=
  deriv (deriv (fun t => p t y z)) x +
  deriv (deriv (fun t => p x t z)) y +
  deriv (deriv (fun t => p x y t)) z

private theorem second (a b c : ℂ) (x : ℝ) :
    deriv (deriv (fun t : ℝ => a * (t : ℂ) ^ 2 + b * t + c)) x = 2 * a := by
  have first : deriv (fun t : ℝ => a * (t : ℂ) ^ 2 + b * t + c) =
      fun t : ℝ => (2 * a) * (t : ℂ) + b := by
    funext t
    have h : HasDerivAt (fun z : ℂ => a * z ^ 2 + b * z + c)
        (a * ((2 : ℂ) * (t : ℂ) ^ (2 - 1) * 1) + b * 1) (t : ℂ) :=
      HasDerivAt.add_const c (HasDerivAt.add
        (HasDerivAt.const_mul a ((hasDerivAt_id (t : ℂ)).pow 2))
        (HasDerivAt.const_mul b (hasDerivAt_id (t : ℂ))))
    rw [h.comp_ofReal.deriv]
    ring
  have h : HasDerivAt (fun z : ℂ => (2 * a) * z + b) (2 * a * 1) (x : ℂ) :=
    HasDerivAt.add_const b (HasDerivAt.const_mul (2 * a) (hasDerivAt_id (x : ℂ)))
  rw [first, h.comp_ofReal.deriv, mul_one]

private theorem second_of_eq (f : ℝ → ℂ) (a b c : ℂ) (x : ℝ)
    (h : ∀ t : ℝ, f t = a * (t : ℂ) ^ 2 + b * t + c) :
    deriv (deriv f) x = 2 * a := by
  rw [funext h, second]

def mixed (x y z : ℝ) : ℂ := (x : ℂ) * y + (y : ℂ) * z
def zSq (_ _ z : ℝ) : ℂ := (z : ℂ) ^ 2
def traceless (x y z : ℝ) : ℂ := 2 * (z : ℂ) ^ 2 - (x : ℂ) ^ 2 - (y : ℂ) ^ 2
def complexSquare (x y _ : ℝ) : ℂ := ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2

theorem order_two : ∀ x y z : ℝ,
    Lap mixed x y z = 0 ∧ Lap zSq x y z = 2 ∧
    Lap traceless x y z = 0 ∧ Lap complexSquare x y z = 0 := by
  intro x y z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Lap
  · rw [second_of_eq _ 0 y ((y : ℂ) * z) x (by intro t; unfold mixed; ring),
      second_of_eq _ 0 ((x : ℂ) + z) 0 y (by intro t; unfold mixed; ring),
      second_of_eq _ 0 y ((x : ℂ) * y) z (by intro t; unfold mixed; ring)]
    norm_num
  · rw [second_of_eq _ 0 0 ((z : ℂ) ^ 2) x (by intro t; unfold zSq; ring),
      second_of_eq _ 0 0 ((z : ℂ) ^ 2) y (by intro t; unfold zSq; ring),
      second_of_eq _ 1 0 0 z (by intro t; unfold zSq; ring)]
    norm_num
  · rw [second_of_eq _ (-1) 0 (2 * (z : ℂ)^2 - (y : ℂ)^2) x
        (by intro t; unfold traceless; ring),
      second_of_eq _ (-1) 0 (2 * (z : ℂ)^2 - (x : ℂ)^2) y
        (by intro t; unfold traceless; ring),
      second_of_eq _ 2 0 (-(x : ℂ)^2 - (y : ℂ)^2) z
        (by intro t; unfold traceless; ring)]
    norm_num
  · rw [second_of_eq _ 1 (2 * Complex.I * y) ((Complex.I * y) ^ 2) x
        (by intro t; unfold complexSquare; ring),
      second_of_eq _ (Complex.I ^ 2) (2 * Complex.I * x) ((x : ℂ) ^ 2) y
        (by intro t; unfold complexSquare; ring),
      second_of_eq _ 0 0 (((x : ℂ) + Complex.I * y) ^ 2) z
        (by intro t; unfold complexSquare; ring)]
    simp

end

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Polynomials
