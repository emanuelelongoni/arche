import Mathlib
import Arche.Lessons.Conformal.Picard

namespace Arche.Lessons.Conformal.ExponentialSum
open Complex

lemma oneSide {f g : ℂ → ℂ} (d : Differentiable ℂ f)
    (h : ∀ z, exp (f z) + exp (g z) = 1) : ∀ z, f z = f 0 := by
  have nz (z : ℂ) := exp_ne_zero (f z)
  have no (z : ℂ) : exp (f z) ≠ 1 := by
    intro e
    exact exp_ne_zero (g z) (by linear_combination h z - e)
  have eq := Picard.picard (f := fun z => exp (f z)) (by fun_prop) zero_ne_one nz no
  have vanish (z : ℂ) : deriv f z = 0 := by
    have D := (d z).hasDerivAt.cexp
    have E : (fun x => exp (f x)) = fun _ => exp (f 0) := funext eq
    rw [E] at D
    exact (mul_eq_zero.mp (D.unique (hasDerivAt_const z _))).resolve_left (nz z)
  exact fun z => is_const_of_deriv_eq_zero d vanish z 0

/-- x.ana.conformal.exponential-sum.solution. Apply the omission argument to both summands. -/
theorem exponentialSum {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (h : ∀ z, exp (f z) + exp (g z) = 1) :
    (∀ z, f z = f 0) ∧ (∀ z, g z = g 0) :=
  ⟨oneSide df h,oneSide (g := f) dg (fun z => by rw [add_comm,h])⟩

end Arche.Lessons.Conformal.ExponentialSum
