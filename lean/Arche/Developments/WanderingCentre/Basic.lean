import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
Shared definitions for the certificates of `dev.ana.deriv.taylor.wandering-centre`: the Taylor
polynomial, and its error as a function of the centre.
-/

namespace Arche.Developments.WanderingCentre

open Finset Nat

/-- `T_n(x)`: the value at `x` of the Taylor polynomial of `f` of degree at most `n` with the
centre `a`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), iteratedDeriv k f a / k ! * (x - a) ^ k

/-- `E(t)`: the point `x` is kept, and the error of the guess for `f(x)` is a function of the
centre `t`. -/
noncomputable def error (f : ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ := f x - taylorPoly f n t x

/-- One term more in the polynomial is one term less in the error. -/
lemma error_succ (f : ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    error f (n + 1) x t =
      error f n x t - iteratedDeriv (n + 1) f t / (n + 1)! * (x - t) ^ (n + 1) := by
  rw [error, error, taylorPoly, taylorPoly, sum_range_succ _ (n + 1)]
  ring

/-- At the end of the walk the error is 0. -/
lemma error_self (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : error f n x x = 0 := by
  simp [error, taylorPoly, sum_range_succ']

/-- The walk of the page: every new term cancels what the one before has left, and one term
remains. -/
lemma error_slope (f : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (h : ∀ k ≤ n, DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt (error f n x) (-(iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n)) t := by
  have next : ∀ k ≤ n, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    intro k hk
    rw [iteratedDeriv_succ]
    exact (h k hk).hasDerivAt
  clear h
  induction n with
  | zero =>
    have e : error f 0 x = fun t => f x - iteratedDeriv 0 f t := by
      funext t
      simp [error, taylorPoly]
    rw [e]
    simpa using (next 0 le_rfl).const_sub (f x)
  | succ n ih =>
    have before := ih fun k hk => next k (Nat.le_succ_of_le hk)
    -- the slope of the new term, by the product rule
    have new := ((next (n + 1) le_rfl).div_const ((n + 1)! : ℝ)).mul
      (((hasDerivAt_id' t).const_sub x).pow (n + 1))
    rw [show error f (n + 1) x = fun t => error f n x t -
      iteratedDeriv (n + 1) f t / (n + 1)! * (x - t) ^ (n + 1) from funext (error_succ f n x)]
    convert before.sub new using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring

end Arche.Developments.WanderingCentre
