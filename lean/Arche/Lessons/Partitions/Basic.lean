import Mathlib

namespace Arche.Lessons.Partitions.Basic

/-- Parts in decreasing (weak) order, including the empty partition of zero. -/
def IsPartition (n : ℕ) (parts : List ℕ) : Prop :=
  parts.Pairwise (· ≥ ·) ∧ (∀ a ∈ parts, 0 < a) ∧ parts.sum = n

abbrev Partition (n : ℕ) := {parts : List ℕ // IsPartition n parts}

end Arche.Lessons.Partitions.Basic
