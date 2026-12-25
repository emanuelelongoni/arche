import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Arche.Developments.WanderingCentre.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.deriv.taylor.wandering-centre`, stated in the section
"What one point knows".

`taylor a p` is the polynomial `p(X + a)`: its coefficient of `X^k` is the coefficient of
`(x - a)^k` in `p`.
-/

namespace Arche.Developments.WanderingCentre.Claim2

open Polynomial Nat

/-- After `k` steps a polynomial function is the polynomial after `k` steps. -/
lemma steps (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact (derivative^[k] p).deriv

/-- The calculation of the pause, for every step `k`, every polynomial and every centre: the `k`-th
derivative at `a` is `k!` times the coefficient of `(x - a)^k`. -/
lemma step_eq (p : ℝ[X]) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (fun x => p.eval x) a = k ! * (taylor a p).coeff k := by
  rw [steps, taylor_coeff, ← factorial_smul_hasseDeriv]
  simp

/-- The claim `m2`. Here `iteratedDeriv k f a` is the number `f^(k)(a)`; that `f` has these
derivatives is only needed for this reading, the statement holds for all lists of numbers. -/
theorem certificate (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    -- there is exactly one polynomial of degree at most `n` with the value and the first `n`
    -- derivatives of `f` at `a`
    (∃! p : ℝ[X], p.natDegree ≤ n ∧
      ∀ k ≤ n, iteratedDeriv k (fun x => p.eval x) a = iteratedDeriv k f a) ∧
    -- its coefficient of `(x - a)^k` is `f^(k)(a)/k!`, and its values are those of `T_n`
    (∀ p : ℝ[X], p.natDegree ≤ n →
      (∀ k ≤ n, iteratedDeriv k (fun x => p.eval x) a = iteratedDeriv k f a) →
      (∀ k ≤ n, (taylor a p).coeff k = iteratedDeriv k f a / k !) ∧
      p = ∑ k ∈ Finset.range (n + 1), C (iteratedDeriv k f a / k !) * (X - C a) ^ k ∧
      ∀ x, p.eval x = taylorPoly f n a x) ∧
    -- for every polynomial the `k`-th derivative at `a` is `k!` times that coefficient
    (∀ (p : ℝ[X]) (k : ℕ),
      iteratedDeriv k (fun x => p.eval x) a = k ! * (taylor a p).coeff k) := by
  let T : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (iteratedDeriv k f a / k !) * (X - C a) ^ k
  have shift : taylor a T =
      ∑ k ∈ Finset.range (n + 1), C (iteratedDeriv k f a / k !) * X ^ k := by
    simp [T, map_sum, taylor_mul, taylor_pow, taylor_C]
  have coeffT (k : ℕ) : (taylor a T).coeff k =
      if k ≤ n then iteratedDeriv k f a / k ! else 0 := by
    rw [shift, finsetSum_coeff]
    simp [coeff_C_mul, coeff_X_pow]
  have only (p : ℝ[X]) (hp : p.natDegree ≤ n)
      (h : ∀ k ≤ n, iteratedDeriv k (fun x => p.eval x) a = iteratedDeriv k f a) :
      (∀ k ≤ n, (taylor a p).coeff k = iteratedDeriv k f a / k !) ∧ p = T := by
    have c (k : ℕ) (hk : k ≤ n) : (taylor a p).coeff k = iteratedDeriv k f a / k ! := by
      rw [← h k hk, step_eq]
      field_simp
    refine ⟨c, taylor_injective a ?_⟩
    ext k
    rw [coeffT]
    split_ifs with hk
    · exact c k hk
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
  refine ⟨⟨T, ⟨?_, fun k hk => ?_⟩, fun p hp => (only p hp.1 hp.2).2⟩, fun p hp h => ?_,
    fun p k => step_eq p k a⟩
  · rw [← natDegree_taylor T a, natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeffT, ite_eq_right (by omega)]
  · rw [step_eq, coeffT, ite_eq_left hk]
    field_simp
  · obtain ⟨c, e⟩ := only p hp h
    refine ⟨c, e, fun x => ?_⟩
    rw [e]
    simp [T, taylorPoly, eval_finsetSum]

end Arche.Developments.WanderingCentre.Claim2
