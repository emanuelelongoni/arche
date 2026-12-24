import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check01

universe u

/-- Declaring `12 = 0` and `18 = 0` in `ℤ`: `6` must become zero under every ring map,
and no `n` with `1 ≤ n < 6` must. -/
theorem certificate :
    (∀ (S : Type u) [Ring S] (f : ℤ →+* S), f 12 = 0 → f 18 = 0 → f 6 = 0) ∧
    (∀ n : ℤ, 1 ≤ n → n < 6 →
      ∃ (S : Type) (_ : Ring S) (f : ℤ →+* S), f 12 = 0 ∧ f 18 = 0 ∧ f n ≠ 0) := by
  constructor
  · intro S _ f h12 h18
    have h : (6 : ℤ) = 18 - 12 := by norm_num
    rw [h, map_sub, h12, h18, sub_zero]
  · intro n h1 h6
    refine ⟨ZMod 6, inferInstance, Int.castRingHom (ZMod 6), by decide, by decide, ?_⟩
    interval_cases n <;> decide

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check01
