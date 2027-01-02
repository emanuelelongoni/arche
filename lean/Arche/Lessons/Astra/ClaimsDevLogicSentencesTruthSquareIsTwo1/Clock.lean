import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesTruthSquareIsTwo1.Clock

theorem certificate (q : ℕ) (hq : 1 ≤ q) :
    ((∃ y : ZMod q, y + y = 1) ↔ Odd q) ∧
    ((∀ y : ZMod q, y * y * y = y) ↔ q ∣ 6) ∧
    ((∀ y : ZMod q, y * y = y) ↔ q ∣ 2) ∧
    (q ≤ 12 →
      ((∃ y : ZMod q, y * y = 1 + 1) ↔ q = 1 ∨ q = 2 ∨ q = 7) ∧
      ((∃ y : ZMod q, y * y + 1 = 0) ↔ q = 1 ∨ q = 2 ∨ q = 5 ∨ q = 10)) := by
  refine ⟨?_, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · simp only [← two_mul, ← isUnit_iff_exists_inv]
    simpa using ZMod.isUnit_iff_coprime 2 q
  · intro h
    apply (ZMod.natCast_eq_zero_iff 6 q).mp
    norm_num
    linear_combination h 2
  · intro h
    have := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases q <;> revert h <;> decide
  · intro h
    apply (ZMod.natCast_eq_zero_iff 2 q).mp
    norm_num
    linear_combination h 2
  · intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    interval_cases q <;> decide
  · intro hu
    interval_cases q <;> decide

end Arche.Lessons.Astra.ClaimsDevLogicSentencesTruthSquareIsTwo1.Clock
