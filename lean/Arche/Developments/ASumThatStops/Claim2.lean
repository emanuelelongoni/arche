import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.paths.a-sum-that-stops`, stated in the question
about the derivative and in the problem "An equation without an integral".
-/

open Polynomial

/-- If `D^(n+1) g = 0`, then the sum of the `D^k g` for `k ≤ n` solves `f - f' = g`. -/
theorem sum_solves (g : ℝ[X]) (n : ℕ) (h : derivative^[n + 1] g = 0) :
    (∑ k ∈ Finset.range (n + 1), derivative^[k] g) -
      derivative (∑ k ∈ Finset.range (n + 1), derivative^[k] g) = g := by
  have h1 : derivative (∑ k ∈ Finset.range (n + 1), derivative^[k] g) =
      ∑ k ∈ Finset.range (n + 1), derivative^[k + 1] g := by
    rw [derivative_sum]
    exact Finset.sum_congr rfl fun k _ => (Function.iterate_succ_apply' _ _ _).symm
  rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k => derivative^[k] g), h, sub_zero]
  rfl

/-- A polynomial that is its own derivative is `0`. -/
theorem eq_zero_of_eq_derivative (d : ℝ[X]) (h : d = derivative d) : d = 0 := by
  have h1 : ∀ n, derivative^[n] d = d := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← h]
  rw [← h1 (d.natDegree + 1)]
  exact iterate_derivative_eq_zero (Nat.lt_succ_self _)

/-- Two polynomials with the same `f - f'` are equal. -/
theorem unique (f h : ℝ[X]) (e : f - derivative f = h - derivative h) : f = h := by
  refine sub_eq_zero.1 (eq_zero_of_eq_derivative _ ?_)
  rw [derivative_sub]
  linear_combination e

/-- The claim `m2`. `derivative^[k] g` is the `k`-th derivative of `g`. In the last part `f` and `g`
are functions from the real numbers to themselves. -/
theorem certificate :
    (∀ g : ℝ[X], ∃! f : ℝ[X], f - derivative f = g) ∧
    (∀ (g f : ℝ[X]) (n : ℕ), derivative^[n + 1] g = 0 → f - derivative f = g →
      f = ∑ k ∈ Finset.range (n + 1), derivative^[k] g) ∧
    (∀ f : ℝ[X], f - derivative f = X ^ 3 ↔ f = X ^ 3 + 3 * X ^ 2 + 6 * X + 6) ∧
    (∀ n : ℕ, ∃ g : ℝ[X], derivative^[n] g ≠ 0) ∧
    (∀ f g : ℝ → ℝ, Differentiable ℝ f → (∀ x, f x - deriv f x = g x) →
      (∀ c : ℝ, Differentiable ℝ (fun x => f x + c * Real.exp x) ∧
        ∀ x, (f x + c * Real.exp x) - deriv (fun x => f x + c * Real.exp x) x = g x) ∧
      Function.Injective fun (c : ℝ) (x : ℝ) => f x + c * Real.exp x) := by
  refine ⟨fun g => ?_, fun g f n h e => ?_, fun f => ?_, fun n => ⟨X ^ n, ?_⟩,
    fun f g hf h => ⟨fun c => ?_, fun c d e => ?_⟩⟩
  · have h := sum_solves g g.natDegree (iterate_derivative_eq_zero (Nat.lt_succ_self _))
    exact ⟨_, h, fun f hf => unique _ _ (hf.trans h.symm)⟩
  · exact unique _ _ (e.trans (sum_solves g n h).symm)
  · have h : (X ^ 3 + 3 * X ^ 2 + 6 * X + 6 : ℝ[X]) -
        derivative (X ^ 3 + 3 * X ^ 2 + 6 * X + 6) = X ^ 3 := by
      simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X,
        derivative_ofNat, map_natCast]
      push_cast
      ring
    exact ⟨fun e => unique _ _ (e.trans h.symm), fun e => by rw [e, h]⟩
  · rw [iterate_derivative_X_pow_eq_natCast_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
    exact_mod_cast n.factorial_ne_zero
  · have hd : ∀ x, HasDerivAt (fun x => f x + c * Real.exp x) (deriv f x + c * Real.exp x) x :=
      fun x => (hf x).hasDerivAt.add ((Real.hasDerivAt_exp x).const_mul c)
    refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
    rw [(hd x).deriv]
    linear_combination h x
  · have := congrFun e 0
    simpa using this

end Arche.Developments.ASumThatStops.Claim2
