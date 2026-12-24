import Mathlib.Tactic.IntervalCases

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check02

def fits (g s h p : ℕ) := (∃ k : ℕ, h = p^k) ∧ ¬ p ∣ g / s

theorem certificate :
    fits 24 8 4 2 ∧ ¬ fits 24 4 2 2 ∧ fits 24 12 3 3 ∧
    ¬ fits 24 8 6 2 ∧ ¬ fits 4 2 2 2 := by
  refine ⟨⟨⟨2,rfl⟩,by decide⟩,fun h => h.2 (by decide),
    ⟨⟨1,rfl⟩,by decide⟩, ?_,fun h => h.2 (by decide)⟩
  rintro ⟨⟨k,h⟩,_⟩
  by_cases hk : k < 3
  · interval_cases k <;> contradiction
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega)
    omega
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check02
