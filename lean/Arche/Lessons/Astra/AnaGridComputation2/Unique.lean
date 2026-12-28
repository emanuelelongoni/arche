import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation2.Unique

open scoped Real

/-- An exponential mode with nonzero real exponent cannot repeat after one period. -/
private lemma mode (f : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0)
    (df : ∀ t, HasDerivAt f ((a : ℂ) * f t) t)
    (per : Function.Periodic f (2*π)) (x : ℝ) : f x = 0 := by
  let g (t : ℝ) := f t * (Real.exp (-a*t) : ℂ)
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have d := (df t).mul (((hasDerivAt_id' t).const_mul (-a)).exp.ofReal_comp)
    convert d using 1
    push_cast
    ring
  have c := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
    (fun t => (dg t).deriv) (x + 2*π) x
  unfold g at c
  rw [per x] at c
  by_contra hn
  have e := Complex.ofReal_injective (mul_left_cancel₀ hn c)
  have r := Real.exp_injective e
  have : 2*π = 0 := by
    have := mul_left_cancel₀ (neg_ne_zero.mpr ha) r
    linarith
  exact (by positivity : 0 < 2*π).ne' this

theorem zero (d : ℝ → ℂ) (hd : Differentiable ℝ d) (hd' : Differentiable ℝ (deriv d))
    (he : ∀ x, deriv (deriv d) x = d x) (hp : Function.Periodic d (2*π)) : d = 0 := by
  have hp' : Function.Periodic (deriv d) (2*π) := by
    intro x
    rw [← deriv_comp_add_const, show (fun t => d (t + 2*π)) = d from funext hp]
  funext x
  have plus := mode (fun t => d t + deriv d t) 1 one_ne_zero (fun t => by
    convert (hd t).hasDerivAt.add (hd' t).hasDerivAt using 1
    simp [he, add_comm]) (fun t => by simp only [hp t, hp' t]) x
  have minus := mode (fun t => d t - deriv d t) (-1) (by norm_num) (fun t => by
    convert (hd t).hasDerivAt.sub (hd' t).hasDerivAt using 1
    simp [he]) (fun t => by simp only [hp t, hp' t]) x
  change d x = 0
  linear_combination plus / 2 + minus / 2

end Arche.Lessons.Astra.AnaGridComputation2.Unique
