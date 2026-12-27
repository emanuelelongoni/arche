import Arche.Lessons.CertFour.PermSmall.Shared


namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Shared

open Arche.Lessons.CertFour.PermSmall.Shared

-- Encode a partition by its parts of size at least two. The remaining
-- n - m.sum places are singleton parts.
noncomputable def e (n : ℕ) := Nat.card {m : Multiset ℕ //
  (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + m.card)}

noncomputable def d (n : ℕ) := Nat.card {m : Multiset ℕ //
  (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ DistinctOdd n m}

end Arche.Lessons.Astra.PermutationsClassSplitting1.Shared
