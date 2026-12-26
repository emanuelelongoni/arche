import Mathlib

open Polynomial
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Roots

variable {K : Type*} [CommRing K] {m : ℕ}

def characteristic (c : Fin m → K) : K[X] :=
  X^m - ∑ i : Fin m, C (c i) * X^i.val

def solves (c : Fin m → K) (z : ℕ → K) : Prop :=
  ∀ k : ℕ, z (k+m) = ∑ i : Fin m, c i * z (k+i.val)

private lemma euler (w : K) (n : ℕ) :
    w * (derivative (X^n : K[X])).eval w = n * w^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring

/-- Differentiate the shifted characteristic polynomial and multiply by the root.
No division by the root is needed. -/
theorem double_zero (c : Fin m → K) (w : K)
    (h : (X - C w)^2 ∣ characteristic c) :
    solves c (fun k => w^k) ∧ solves c (fun k => k * w^k) := by
  have shift (k : ℕ) : X^k * characteristic c =
      X^(k+m) - ∑ i : Fin m, C (c i) * X^(k+i.val) := by
    simp only [characteristic, mul_sub, Finset.mul_sum, pow_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨q,hq⟩ := h
  have e (k : ℕ) : X^k * characteristic c = (X-C w)^2 * (X^k * q) := by
    rw [hq]
    ring
  constructor
  · intro k
    have z : (X^k * characteristic c).eval w = 0 := by rw [e]; simp
    rw [shift, eval_sub, sub_eq_zero] at z
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using z
  · intro k
    have z : w * (derivative (X^k * characteristic c)).eval w = 0 := by
      rw [e, derivative_mul, derivative_X_sub_C_sq]
      simp
    rw [shift, map_sub, eval_sub, mul_sub, sub_eq_zero, euler, derivative_sum, eval_finsetSum,
      Finset.mul_sum] at z
    refine z.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [derivative_C_mul, eval_mul, eval_C, mul_left_comm, euler]

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Roots
