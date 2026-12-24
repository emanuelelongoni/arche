import Mathlib.Tactic.Ring

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check04

theorem certificate :
    (∀ a k : ℤ, 3 ∣ (a + 3*k)^2 - a^2 ∧ 9 ∣ (a + 3*k)^3 - a^3 ∧
      6 ∣ 2*(a + 3*k) - 2*a) ∧
    (3 : ℤ) ∣ 4 - 1 ∧ ¬ (9 : ℤ) ∣ 4^2 - 1^2 ∧ ¬ (6 : ℤ) ∣ 4 - 1 := by
  refine ⟨fun a k => ⟨⟨2*a*k + 3*k^2, ?_⟩,
    ⟨a^2*k + 3*a*k^2 + 3*k^3, ?_⟩, ⟨k, ?_⟩⟩, by decide⟩ <;> ring

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check04
