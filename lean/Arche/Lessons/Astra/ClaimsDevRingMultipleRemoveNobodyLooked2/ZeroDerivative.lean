import Arche.Lessons.Rings.InseparableShape

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.ZeroDerivative

open Polynomial

theorem certificate :
    (∀ f : (ZMod 3)[X], derivative f = 0 ↔ ∀ i, f.coeff i ≠ 0 → 3 ∣ i) ∧
    derivative (X^6 + 2 * X^3 + 1 : (ZMod 3)[X]) = 0 ∧
    derivative (X^4 + X : (ZMod 3)[X]) = X^3 + 1 ∧
    derivative (X^4 + X : (ZMod 3)[X]) ≠ 0 ∧
    derivative (X^9 + X^3 : (ZMod 3)[X]) = 0 ∧
    derivative (X^3 + X : (ZMod 3)[X]) = 1 ∧
    derivative (X^3 + X : (ZMod 3)[X]) ≠ 0 ∧
    derivative (2 : (ZMod 3)[X]) = 0 := by
  have two : derivative (2 : (ZMod 3)[X]) = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  have three : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have four : ((4 : ℕ) : ZMod 3) = 1 := by decide
  have six : ((6 : ℕ) : ZMod 3) = 0 := by decide
  have nine : ((9 : ℕ) : ZMod 3) = 0 := by decide
  refine ⟨fun _ => Arche.Multiple.vanish 3, ?_, ?_, ?_, ?_, ?_, ?_, two⟩
  all_goals simp only [map_add, derivative_mul, derivative_X_pow, derivative_X,
    derivative_one, two, three, four, six, nine, C_0, C_1, zero_mul, mul_zero,
    one_mul, zero_add, add_zero, Nat.reduceSub, ne_eq, one_ne_zero, not_false_eq_true]
  intro h
  have := congrArg (eval (0 : ZMod 3)) h
  simp at this

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.ZeroDerivative
