import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Acyclic

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Hurewicz

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Straighten Prism Point Absolute Image Addition Recover Acyclic
open Arche.Lessons.Cells.Complex

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- The Hurewicz theorem. The positive degree is written n+1.
Singular.Chains counts vertices, so HRed k has degree k−1 (including
the augmentation). HAbs uses the unshifted degree. The target of hMap
is written multiplicatively only to package it as a group homomorphism
from Mathlib's cubical homotopy group. -/
theorem certificate (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    (∀ n : ℕ, Nonempty (Chart (n+1)) ∧
      ((∀ k : ℕ, 1 ≤ k → k < n+1 → Subsingleton (π_ k X x)) →
        (∀ k : ℕ, k ≤ n+1 → Subsingleton (HRed ℤ X k)) ∧
        ∀ T : Chart (n+1),
          (∀ f : Disk x (n+2), raw X _ (Image.z f) = unitC f.1 - pt x (n+2) ∧
            (hMap T x (piClass T f)).toAdd = project X (n+1) (Image.z f)) ∧
          Function.Surjective (hMap T x) ∧
          (hMap T x).ker = commutator (π_ (n+1) X x) ∧
          (2 ≤ n+1 → Function.Bijective (hMap T x)))) ∧
    (CW.{u,v} X → Subsingleton (π_ 1 X x) → (∀ k, Subsingleton (HRed ℤ X k)) →
      Nonempty (ContinuousMap.HomotopyEquiv X PUnit.{u+1})) := by
  refine ⟨fun n => ⟨chart_exists _,fun h => ⟨?_,fun T => ⟨?_,onto h T,kernel h T,?_⟩⟩⟩,
    point_equivalence x⟩
  · intro k l
    cases k with
    | zero => exact reduced_bottom x
    | succ k => exact reduced_below h (Nat.lt_of_succ_le l)
  · intro f
    exact ⟨rfl,on_class T f⟩
  · intro l
    cases n with
    | zero => omega
    | succ n => exact higher h T

/-- At the first two degrees the vanishing assumption is, respectively,
empty or just simple connectivity for this path connected space. -/
theorem first_homology (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (T : Chart 1) :
    Function.Surjective (hMap T x) ∧ (hMap T x).ker = commutator (π_ 1 X x) := by
  have h : ConnectedBelow x 1 := fun k a b => by omega
  exact ⟨onto h T,kernel h T⟩

theorem second_homology (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (T : Chart 2) (e : Subsingleton (π_ 1 X x)) : Function.Bijective (hMap T x) := by
  apply higher
  intro k a b
  obtain rfl : k = 1 := by omega
  exact e
