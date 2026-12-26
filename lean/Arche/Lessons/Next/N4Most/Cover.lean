import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-! Sets of real numbers that a cheap list of open intervals covers. -/

open Set

namespace Arche.Lessons.Next.N4Most.Cover

/-- Countably many open intervals `(u i, v i)`, finitely or infinitely many, cover `B`, and their
lengths have a sum less than `ε`. -/
def CoveredBelow (B : Set ℝ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (u v : ι → ℝ), (∀ i, u i < v i) ∧ B ⊆ ⋃ i, Ioo (u i) (v i) ∧
    Summable (fun i => v i - u i) ∧ ∑' i, (v i - u i) < ε

end Arche.Lessons.Next.N4Most.Cover
