import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check08

open Polynomial

/-- The ideal `(x² - 1)` of `ℚ[x]`. -/
noncomputable def I : Ideal ℚ[X] := Ideal.span {X ^ 2 - 1}

/-- The class of `f` in `ℚ[x]/(x² - 1)` is idempotent. -/
def IdempotentClass (f : ℚ[X]) : Prop :=
  Ideal.Quotient.mk I f * Ideal.Quotient.mk I f = Ideal.Quotient.mk I f

theorem iff_dvd (f : ℚ[X]) : IdempotentClass f ↔ (X ^ 2 - 1) ∣ (f * f - f) := by
  rw [IdempotentClass, ← map_mul, Ideal.Quotient.eq, I, Ideal.mem_span_singleton]

theorem yes (f q : ℚ[X]) (h : f * f - f = (X ^ 2 - 1) * q) : IdempotentClass f :=
  (iff_dvd f).mpr ⟨q, h⟩

theorem no (f : ℚ[X]) (a : ℚ) (ha : a ^ 2 = 1) (h : f.eval a * f.eval a ≠ f.eval a) :
    ¬ IdempotentClass f := by
  rw [iff_dvd]
  rintro ⟨q, hq⟩
  have := congrArg (Polynomial.eval a) hq
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, ha, sub_self, zero_mul] at this
  exact h (sub_eq_zero.mp this)

theorem half : (C (1 / 2 : ℚ)) * 2 = 1 := by
  rw [← C_ofNat, ← C_mul]
  norm_num

/-- With `½` written as the constant polynomial `C (1/2)`: the classes of `(1+x)/2`,
`(1-x³)/2` and `(x+x²)/2` are idempotent, those of `x`, `1+x` and `x/2` are not. -/
theorem certificate :
    IdempotentClass (C (1 / 2) * (1 + X)) ∧
    ¬ IdempotentClass X ∧
    ¬ IdempotentClass (1 + X) ∧
    IdempotentClass (C (1 / 2) * (1 - X ^ 3)) ∧
    IdempotentClass (C (1 / 2) * (X + X ^ 2)) ∧
    ¬ IdempotentClass (C (1 / 2) * X) := by
  have h := half
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine yes _ (C (1 / 2) * C (1 / 2)) ?_
    linear_combination (C (1 / 2 : ℚ) * (1 + X)) * h
  · exact no _ (-1) (by norm_num) (by norm_num)
  · exact no _ 1 (by norm_num) (by norm_num)
  · refine yes _ (C (1 / 2) * C (1 / 2) * (X ^ 4 + X ^ 2 + 1)) ?_
    linear_combination (C (1 / 2 : ℚ) * (1 - X ^ 3)) * h
  · refine yes _ (C (1 / 2) * C (1 / 2) * (X ^ 2 + 2 * X)) ?_
    linear_combination (C (1 / 2 : ℚ) * (X + X ^ 2)) * h
  · exact no _ 1 (by norm_num) (by norm_num)

end Arche.Developments.RingSplittingIdempotentOneElement.Check08
