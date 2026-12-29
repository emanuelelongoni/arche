import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Segment
def labels : ℕ → Bool
  | 0 | 1 | 3 => false
  | _ => true

def steps (x : ℕ → Bool) (n : ℕ) (a b : Bool) : ℤ :=
  ∑ i ∈ Finset.range n, if x i = a ∧ x (i+1) = b then 1 else 0

theorem certificate :
    ((Finset.range 5).filter fun i => labels i ≠ labels (i+1)).card = 3 ∧
    steps labels 5 false true = 2 ∧ steps labels 5 true false = 1 ∧
    steps labels 5 false true - steps labels 5 true false = 1 ∧
    ∀ (x : ℕ → Bool) (n : ℕ), x 0 = false → x n = true →
      steps x n false true - steps x n true false = 1 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro x n start finish
  let y (i : ℕ) : ℤ := if x i then 1 else 0
  calc
    _ = ∑ i ∈ Finset.range n, (y (i+1) - y i) := by
      rw [steps,steps,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases h : x i <;> cases g : x (i+1) <;> simp [y,h,g]
    _ = y n - y 0 := Finset.sum_range_sub y n
    _ = 1 := by simp [y,start,finish]
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Segment
