import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared
open Set

def shadow (A B : Set ℝ) (t : ℝ) : Set ℝ := {z | ∃ x ∈ A, ∃ y ∈ B, z = x + t*y}

/-- Exactly n pairwise disjoint nondegenerate closed intervals. -/
def Pieces (S : Set ℝ) (n : ℕ) : Prop :=
  ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧
    (∀ i j, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
    S = ⋃ i, Icc (a i) (b i)

noncomputable def splitSet (A : Set ℝ) : Set ℝ := (· / 3) '' A ∪ (fun x ↦ (2 + x) / 3) '' A

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared
