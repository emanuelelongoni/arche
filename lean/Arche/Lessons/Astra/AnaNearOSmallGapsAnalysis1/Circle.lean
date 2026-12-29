import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Euclidean
import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.FiniteHull
import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Parallelogram
import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Regular

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Circle
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

/-- Gołąb's bounds and both sharp cases. A polygonal ball can be
specified either by a boundary traversal or by any finite generating set.
The sum is independent of intermediate points along a side. -/
theorem certificate (N : ℂ → ℝ) (h : IsNorm ℝ N) :
    IsLUB (lengths N) (circumference N) ∧
    (6 ≤ circumference N ∧ circumference N ≤ 8) ∧
    (∀ n t p, Polygon n t p → ball N = hull n p → circumference N = travel N n p) ∧
    (∀ S : Set ℂ, S.Finite → ball N = convexHull ℝ S →
      ∃ n t p, Polygon n t p ∧ ball N = hull n p ∧ circumference N = travel N n p) ∧
    (Parallelogram.IsParallelogram (ball N) → circumference N = 8) ∧
    (∀ u v, det u v ≠ 0 → ball N = Six.hex u v → circumference N = 6) ∧
    circumference Euclidean.usual = 2*π ∧
    (3 ≤ circumference N / 2 ∧ circumference N / 2 ≤ 4) := by
  have lo := Six.lower h
  have hi := Four.upper h
  exact ⟨isLUB_csSup (Lists.nonempty h) ⟨8,fun _ => Four.every h⟩,
    ⟨lo,hi⟩,fun _ _ _ => Lists.perimeter h,fun _ => FiniteHull.exists_traversal h,
    Parallelogram.eight h,fun _ _ => Six.six h,Euclidean.length,by linarith,by linarith⟩

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Circle
