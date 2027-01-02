import Arche.Lessons.Rings.SimpleRoots

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Disappears

open Polynomial

/-- Here the derivative itself divides the polynomial. Any gcd therefore gives
the stated answer up to a nonzero constant, excluding the other three choices. -/
theorem certificate :
    let f : (ZMod 3)[X] := X^2 * (X + 1)^3 * (X + 2)^4
    derivative f = X * (X + 1)^3 * (X + 2)^3 ∧
    ∀ D, Arche.Multiple.Greatest D f →
      (∃ c : ZMod 3, c ≠ 0 ∧ f / D = C c * (X * (X + 2))) ∧
      Associated (f / D) (X * (X + 2)) ∧
      ¬ Associated (f / D) (X * (X + 1) * (X + 2)) ∧
      ¬ Associated (f / D) (X + 1) ∧
      ¬ Associated (f / D) (X^2 * (X + 2)^4) := by
  intro f
  have two : derivative (2 : (ZMod 3)[X]) = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  have three : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have four : ((4 : ℕ) : ZMod 3) = 1 := by decide
  have eq : derivative f = X * (X + 1)^3 * (X + 2)^3 := by
    have lin : (2 * (X + 2) + X : (ZMod 3)[X]) = 1 := by
      have z : (3 : (ZMod 3)[X]) = 0 := by
        simpa only [Nat.cast_ofNat, C_ofNat, C_0] using congrArg (C : ZMod 3 →+* (ZMod 3)[X]) three
      calc
        _ = 3 * (X + 1) + 1 := by ring
        _ = 1 := by rw [z, zero_mul, zero_add]
    unfold f
    simp only [derivative_mul, derivative_pow, map_add, derivative_X, derivative_one,
      two, three, four, C_0, C_1, zero_mul, mul_zero, one_mul, add_zero,
      Nat.reduceSub, Nat.cast_ofNat, C_ofNat]
    calc
      _ = X * (X + 1)^3 * (X + 2)^3 * (2 * (X + 2) + X) := by ring
      _ = _ := by rw [lin, mul_one]
  refine ⟨eq, ?_⟩
  intro D hD
  have m : (X + 1 : (ZMod 3)[X]).Monic := by simpa using monic_X_add_C (1 : ZMod 3)
  have n : (X + 2 : (ZMod 3)[X]).Monic := by simpa only [C_ofNat] using monic_X_add_C (2 : ZMod 3)
  have hf : f ≠ 0 := (((monic_X.pow 2).mul (m.pow 3)).mul (n.pow 4)).ne_zero
  have de : D ≠ 0 := ne_zero_of_dvd_ne_zero hf hD.1
  have fact : f = derivative f * (X * (X + 2)) := by rw [eq]; unfold f; ring
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hD.2.1 (hD.2.2 _ ⟨_, fact⟩ dvd_rfl)
  have quot : f / D = X * (X + 2) * (u : (ZMod 3)[X]) := by
    apply mul_left_cancel₀ de
    rw [EuclideanDomain.mul_div_cancel' de hD.1, fact, ← hu]
    ring
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have good : Associated (X * (X + 2)) (f / D) := ⟨u, quot.symm⟩
  refine ⟨⟨c, hc.ne_zero, by rw [quot, e, mul_comm]⟩, good.symm, ?_, ?_, ?_⟩
  · intro h
    have bad := eq_of_monic_of_associated (monic_X.mul n) ((monic_X.mul m).mul n) (good.trans h)
    have hh := congrArg (eval (2 : ZMod 3)) bad
    simp only [eval_mul, eval_X, eval_add, eval_one, eval_ofNat] at hh
    exact absurd hh (by decide)
  · intro h
    have bad := eq_of_monic_of_associated (monic_X.mul n) m (good.trans h)
    have hh := congrArg (eval (0 : ZMod 3)) bad
    simp at hh
  · intro h
    have bad := eq_of_monic_of_associated (monic_X.mul n) ((monic_X.pow 2).mul (n.pow 4)) (good.trans h)
    have hh := congrArg (eval (2 : ZMod 3)) bad
    simp only [eval_mul, eval_X, eval_add, eval_pow, eval_ofNat] at hh
    exact absurd hh (by decide)

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Disappears
