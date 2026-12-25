import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RecurrenceKnows.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.genfun.solutions.recurrence-knows`, stated in the section
"When two roots become one".
-/

open Filter Topology

section Ring

variable {R : Type*} [CommRing R]

/-- All steps are equal: the solutions are `u + v n`. -/
theorem steps (a : ℕ → R) :
    (∀ n, 2 ≤ n → a n = 2 * a (n - 1) - a (n - 2)) ↔ ∃ u v : R, ∀ n, a n = u + v * n := by
  constructor
  · intro h
    have step : ∀ n, a (n + 1) - a n = a 1 - a 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have := h (n + 2) (by omega)
        rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at this
        linear_combination this + ih
    refine ⟨a 0, a 1 - a 0, fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih => push_cast; linear_combination step n + ih
  · rintro ⟨u, v, h⟩ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, h, h, h]
    push_cast; ring

/-- The coefficients of `1 / (1 - X)^m`. -/
theorem power (m : ℕ) (hm : 1 ≤ m) :
    ((1 - PowerSeries.X) ^ m * PowerSeries.mk fun n => ((n + m - 1).choose (m - 1) : R)) = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := (PowerSeries.invOneSubPow R (d + 1)).inv_val
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] at h
  have e : (fun n : ℕ => ((n + (d + 1) - 1).choose (d + 1 - 1) : R)) =
      fun n => ((d + n).choose d : R) := by
    funext n
    rw [show n + (d + 1) - 1 = d + n by omega, Nat.add_sub_cancel]
  rw [e]
  exact h

/-- A double root gives the solution `n λ^(n-1)`. -/
theorem double {c d l : R}
    (h : (Polynomial.X - Polynomial.C l) ^ 2 ∣
      Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X - Polynomial.C d) (n : ℕ) (hn : 2 ≤ n) :
    (n : R) * l ^ (n - 1) =
      c * (((n - 1 : ℕ) : R) * l ^ (n - 1 - 1)) + d * (((n - 2 : ℕ) : R) * l ^ (n - 2 - 1)) := by
  obtain ⟨q, hq⟩ := h
  -- the polynomial and its derivative vanish at the root
  have h0 : l ^ 2 - c * l - d = 0 := by simpa using congrArg (Polynomial.eval l) hq
  have h1 : 2 * l - c = 0 := by
    simpa [Polynomial.derivative_pow] using congrArg (fun p => (Polynomial.derivative p).eval l) hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, Nat.add_sub_cancel]
  cases k with
  | zero => simp; linear_combination h1
  | succ k =>
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination ((k : R) + 1) * l ^ k * h0 + l ^ (k + 1) * h1

end Ring

/-- The difference of the two geometric solutions, divided by `h`, tends to `n`. -/
theorem limit {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    Tendsto (fun h : 𝕜 => ((1 + h) ^ n - 1) / h) (𝓝[≠] 0) (𝓝 (n : 𝕜)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_pow n (1 : 𝕜))
  simpa [div_eq_inv_mul] using h

/-- The claim `m3`. The first, third and fourth part are over any commutative ring; `𝕜` is the field of
the real or the complex numbers. -/
theorem certificate {R : Type*} [CommRing R] {𝕜 : Type*} [RCLike 𝕜] :
    -- the solutions of `a_n = 2 a_(n-1) - a_(n-2)`
    (∀ a : ℕ → R, (∀ n, 2 ≤ n → a n = 2 * a (n - 1) - a (n - 2)) ↔
      ∃ u v : R, ∀ n, a n = u + v * n) ∧
    -- the recurrence with the characteristic polynomial `(T - 1)(T - 1 - h)`
    (∀ h : 𝕜, h ≠ 0 →
      ((Polynomial.X - 1) * (Polynomial.X - 1 - Polynomial.C h) : Polynomial 𝕜) =
        Polynomial.X ^ 2 - Polynomial.C (2 + h) * Polynomial.X - Polynomial.C (-(1 + h)) ∧
      ∀ n, 2 ≤ n → ((1 + h) ^ n - 1) / h =
        (2 + h) * (((1 + h) ^ (n - 1) - 1) / h) + -(1 + h) * (((1 + h) ^ (n - 2) - 1) / h)) ∧
    (∀ n : ℕ, Tendsto (fun h : 𝕜 => ((1 + h) ^ n - 1) / h) (𝓝[≠] 0) (𝓝 (n : 𝕜))) ∧
    -- the coefficients of `1 / (1 - X)^m`
    (∀ m : ℕ, 1 ≤ m →
      ((1 - PowerSeries.X) ^ m * PowerSeries.mk fun n => ((n + m - 1).choose (m - 1) : R)) = 1) ∧
    -- a double root
    (∀ c d l : R, (Polynomial.X - Polynomial.C l) ^ 2 ∣
        Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X - Polynomial.C d →
      ∀ n : ℕ, 2 ≤ n → (n : R) * l ^ (n - 1) =
        c * (((n - 1 : ℕ) : R) * l ^ (n - 1 - 1)) + d * (((n - 2 : ℕ) : R) * l ^ (n - 2 - 1))) := by
  refine ⟨steps, fun h hh => ⟨?_, fun n hn => ?_⟩, limit, power, fun c d l => double⟩
  · simp only [map_add, map_neg, map_one, map_ofNat]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    field_simp
    ring

end Arche.Developments.RecurrenceKnows.Claim3
