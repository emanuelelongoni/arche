import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Recover
import Arche.Lessons.Cells.Whitehead

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Acyclic

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Straighten Prism Deform Point Absolute Image AddPieces ReadCycle Addition Recover
open Arche.Lessons.Cells Complex CubeSphere

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable [PathConnectedSpace X]

/-- If there were a first nonzero group above the fundamental group,
its Hurewicz map would be injective with zero codomain. -/
theorem vanish (h₁ : Subsingleton (π_ 1 X x)) (hH : ∀ k, Subsingleton (HRed ℤ X k))
    (k : ℕ) (hk : 1 ≤ k) : Subsingleton (π_ k X x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => exact h₁
    | n+2 =>
      have e : ConnectedBelow x (n+2) := fun j u l => ih j l u
      obtain ⟨T⟩ := chart_exists (n+2)
      have a := absolute_vanishes (hH (n+3))
      have b := (higher e T).1
      exact ⟨fun p q => b (congrArg Multiplicative.ofAdd
        (a.elim (hurewicz T p) (hurewicz T q)))⟩

/-- Test the weak equivalence in the direction point → X. Only the
chosen point of X is then needed in the definition of WeakEquiv.
Apply Whitehead (b) to the identity of the given CW complex. -/
theorem point_equivalence (x : X) (C : CW.{u,v} X) (h₁ : Subsingleton (π_ 1 X x))
    (hH : ∀ k, Subsingleton (HRed ℤ X k)) :
    Nonempty (ContinuousMap.HomotopyEquiv X PUnit.{u+1}) := by
  let f : C(PUnit.{u+1},X) := ContinuousMap.const _ x
  have w : WeakEquiv f := by
    refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,fun y =>
      ⟨⟦PUnit.unit⟧,Subsingleton.elim _ _⟩⟩,fun k hk a => ?_⟩
    refine ⟨?_,fun y => ⟨⟦GenLoop.const⟧,(vanish h₁ hH k hk).elim _ _⟩⟩
    intro p q _
    induction p using Quotient.ind with | _ p => ?_
    induction q using Quotient.ind with | _ q => ?_
    exact congrArg (Quotient.mk _) (GenLoop.ext p q fun _ => Subsingleton.elim _ _)
  obtain ⟨g,b⟩ := Whitehead.classes_surj w C (ContinuousMap.id _)
  have e : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  exact ⟨⟨g,f,b,by rw [e]⟩⟩
