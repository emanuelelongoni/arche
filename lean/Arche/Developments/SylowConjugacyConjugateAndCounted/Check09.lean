import Mathlib.Tactic

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check09

def row (g p n m a : ℕ) := g = p^n*m ∧ ¬ p ∣ m ∧ a ∣ m ∧ a % p = 1 ∧
  ∀ d : ℕ, d ∣ m → d % p = 1 → d ≤ a

theorem certificate :
    row 12 2 2 3 3 ∧ row 12 3 1 4 4 ∧ row 20 5 1 4 1 ∧
    row 20 2 2 5 5 ∧ row 56 7 1 8 8 ∧ row 56 2 3 7 7 := by
  unfold row
  repeat' first | apply And.intro | decide | (intro d h e; have := Nat.le_of_dvd (by decide) h; omega)
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check09
