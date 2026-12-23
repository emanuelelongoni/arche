import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
universe u
namespace Arche.Lessons.OrdinalSets.FalseCommutative
/-- logic.sets.false-commutative.witness. Both failures and the valid laws. -/
theorem witness :
    1 + (ω : Ordinal.{u}) ≠ (ω : Ordinal.{u}) + 1 ∧ ((ω : Ordinal.{u}) + 1) * 2 ≠ (ω : Ordinal.{u}) * 2 + 1 * 2 ∧
    ∀ a b c : Ordinal, (a + b) + c = a + (b + c) ∧ c * (a + b) = c * a + c * b := by
  have first : 1 + (ω : Ordinal.{u}) = (ω : Ordinal.{u}) := by
    rw [← iSup_add_natCast]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact (show 1 + (n : Ordinal.{u}) = ↑(1 + n : ℕ) by simp).le.trans
        (natCast_lt_omega0 _).le
    · exact omega0_le.mpr fun n => le_add_self.trans (Ordinal.le_iSup (fun i : ℕ => 1 + (i : Ordinal.{u})) n)
  have last : (ω : Ordinal.{u}) < (ω : Ordinal.{u}) + 1 := lt_succ (ω : Ordinal.{u})
  have left : ((ω : Ordinal.{u}) + 1) * 2 = (ω : Ordinal.{u}) * 2 + 1 := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, mul_add, mul_add, mul_one, mul_one, ← add_assoc, add_assoc (ω : Ordinal.{u}) 1 (ω : Ordinal.{u}), first]
  have right : (ω : Ordinal.{u}) * 2 + 1 * 2 = (ω : Ordinal.{u}) * 2 + 2 := by rw [one_mul]
  refine ⟨?_, ?_, fun a b c => ⟨add_assoc .., mul_add ..⟩⟩
  · rw [first]
    exact last.ne
  · rw [left, right]
    exact ((add_lt_add_iff_left _).mpr (show (1 : Ordinal.{u}) < 2 by simp)).ne

