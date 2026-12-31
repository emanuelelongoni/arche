import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Seven
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate (t : ∀ M : Type, [AddCommGroup M] → M → M)
    (nat : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (m : M),
      f (t M m) = t N (f m)) (h : t ℤ 1 = 7) :
    (∀ (M : Type) [AddCommGroup M] (m : M), t M m = (7:ℤ) • m) ∧
    t (ZMod 12) 2 = 2 ∧ t ℤ 3 = 21 ∧ t (ZMod 4) 3 = 1 := by
  have rule (M : Type) [AddCommGroup M] (m : M) : t M m = (7:ℤ) • m := by
    let f : ℤ →+ M := ⟨⟨fun k => k • m, zero_smul ℤ m⟩, fun a b => add_smul a b m⟩
    simpa [h,f] using (nat f 1).symm
  refine ⟨rule, ?_, ?_, ?_⟩ <;> rw [rule] <;> decide

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Seven
