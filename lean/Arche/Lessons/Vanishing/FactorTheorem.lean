import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring

/-! The factor theorem by the differences of powers `X ^ k - a ^ k`. -/

set_option autoImplicit false

namespace Arche.Lessons.Vanishing.FactorTheorem

open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- The quotient `q_k = ∑ a^i X^(k-1-i)`, with `0 ≤ i ≤ k - 1`. -/
noncomputable def quotient (a : R) (k : ℕ) : R[X] :=
  ∑ i ∈ range k, C (a ^ i) * X ^ (k - 1 - i)

/-- Step 2: multiply out and cancel the terms with `1 ≤ i ≤ k - 1`. -/
theorem powers (a : R) (k : ℕ) (hk : 1 ≤ k) :
    (X : R[X]) ^ k - C (a ^ k) = (X - C a) * quotient a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- The factor X raises each exponent of X by one.
  have byX : X * quotient a (m + 1) = ∑ i ∈ range (m + 1), C (a ^ i) * X ^ (m + 1 - i) := by
    rw [quotient, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e : m + 1 - i = (m + 1 - 1 - i) + 1 := by have := mem_range.mp hi; omega
    rw [e, pow_succ]
    ring
  -- The factor a raises each exponent of a by one, and the index is shifted.
  have byA : C a * quotient a (m + 1) =
      ∑ i ∈ range (m + 1), C (a ^ (i + 1)) * X ^ (m + 1 - (i + 1)) := by
    rw [quotient, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e : m + 1 - (i + 1) = m + 1 - 1 - i := by omega
    rw [e, pow_succ, C_mul]
    ring
  -- The first term of one sum and the last term of the other remain.
  have first : ∑ i ∈ range (m + 1), C (a ^ i) * X ^ (m + 1 - i) =
      ∑ i ∈ range m, C (a ^ (i + 1)) * X ^ (m + 1 - (i + 1)) + (X : R[X]) ^ (m + 1) := by
    rw [sum_range_succ']
    simp
  have last : ∑ i ∈ range (m + 1), C (a ^ (i + 1)) * X ^ (m + 1 - (i + 1)) =
      ∑ i ∈ range m, C (a ^ (i + 1)) * X ^ (m + 1 - (i + 1)) + (C (a ^ (m + 1)) : R[X]) := by
    rw [sum_range_succ]
    simp
  rw [sub_mul, byX, byA, first, last, add_sub_add_left_eq_sub]

/-- Step 3: a polynomial with value 0 at `a` is `X - a` times an explicit quotient. -/
theorem subtract (a : R) (f : R[X]) (root : f.eval a = 0) :
    f = (X - C a) * ∑ k ∈ range f.natDegree, C (f.coeff (k + 1)) * quotient a (k + 1) := by
  have expand : f = ∑ k ∈ range (f.natDegree + 1), C (f.coeff k) * X ^ k :=
    f.as_sum_range_C_mul_X_pow
  -- The value of f at a, written with the coefficients.
  have value : ∑ k ∈ range (f.natDegree + 1), f.coeff k * a ^ k = 0 :=
    (eval_eq_sum_range a).symm.trans root
  have constant : ∑ k ∈ range (f.natDegree + 1), C (f.coeff k) * C (a ^ k) = (0 : R[X]) := by
    rw [← C_0, ← value, map_sum]
    exact sum_congr rfl fun k _ => C_mul.symm
  calc f = (∑ k ∈ range (f.natDegree + 1), C (f.coeff k) * X ^ k) -
        ∑ k ∈ range (f.natDegree + 1), C (f.coeff k) * C (a ^ k) := by
          rw [constant, sub_zero]; exact expand
    _ = ∑ k ∈ range (f.natDegree + 1), C (f.coeff k) * (X ^ k - C (a ^ k)) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun k _ => (mul_sub _ _ _).symm
    -- The terms with k = 0 cancel.
    _ = ∑ k ∈ range f.natDegree, C (f.coeff (k + 1)) * (X ^ (k + 1) - C (a ^ (k + 1))) := by
          rw [sum_range_succ']
          simp
    _ = ∑ k ∈ range f.natDegree, C (f.coeff (k + 1)) * ((X - C a) * quotient a (k + 1)) :=
          sum_congr rfl fun k _ => by rw [powers a (k + 1) (Nat.succ_pos k)]
    _ = (X - C a) * ∑ k ∈ range f.natDegree, C (f.coeff (k + 1)) * quotient a (k + 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- The argument over any commutative ring: no element of the ring is divided by another. -/
theorem factorCommRing (a : R) (f : R[X]) : f.eval a = 0 ↔ ∃ q : R[X], f = (X - C a) * q := by
  constructor
  · intro root
    exact ⟨_, subtract a f root⟩
  · -- Step 1: evaluate the product.
    rintro ⟨q, rfl⟩
    rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- `geo.vanish.factor.proof`. The second clause is the sentence on constant polynomials. -/
theorem factor (K : Type*) [Field K] (a : K) :
    (∀ f : K[X], f.eval a = 0 ↔ (X - C a) ∣ f) ∧
    (∀ c : K, (C c : K[X]).eval a = 0 → (C c : K[X]) = 0 ∧ (X - C a) ∣ (C c : K[X])) := by
  refine ⟨fun f => factorCommRing a f, fun c root => ?_⟩
  -- The natural degree is 0, so the last sum is empty.
  have empty := subtract a (C c) root
  rw [natDegree_C, range_zero, sum_empty, mul_zero] at empty
  exact ⟨empty, (factorCommRing a (C c)).mp root⟩

end Arche.Lessons.Vanishing.FactorTheorem
