import Arche.Lessons.Astra.FreeTietze1.Fresh
import Arche.Lessons.Astra.FreeTietze1.Elim
import Arche.Lessons.Astra.FreeTietze1.InfiniteCase
open Filter Topology
namespace Arche.Lessons.Astra.FreeTietze1.Tietze
open Shared Set
noncomputable section
open Classical
variable {A : Type*} {X Y Z : Set A} {R S T : Set (W A)} {w : W A} {z : A}
open Moves Preserve Fresh InfiniteCase

lemma ren : CanRename A := by
  intro X R x y ok hx hy
  obtain ⟨e,_,_,t⟩ := Elim.«renaming» ok hx hy
  exact ⟨e,t⟩

theorem certificate [Infinite A] (ok : Ok X R) (os : Ok Y S) (fx : X.Finite) (fy : Y.Finite)
    (fr : R.Finite) (fs : S.Finite) :
    (Nonempty (P X R ≃* P Y S) ↔ Path X R Y S) ∧
    (∀ θ : P X R ≃* P Y S, Chain X R Y S (bound X Y R S) θ) ∧
    (Disjoint X Y → ∀ θ : P X R ≃* P Y S,
      Chain X R Y S (Y.ncard + (S.ncard + X.ncard) + (X.ncard + (R.ncard + Y.ncard))) θ) ∧
    (∀ x : A, (powers x).Infinite ∧ (single x).Finite ∧
      Nonempty (P {x} (powers x) ≃* P {x} (single x)) ∧
      ¬ Path {x} (powers x) {x} (single x)) := by
  have c := connect ren ok os fx fy fr fs
  refine ⟨⟨fun ⟨e⟩ => forget (c e),?_⟩,c,Union.disjoint ok os fx fy fr fs,?_⟩
  · intro h
    obtain ⟨n,e,_⟩ := compose (X,R) (Y,S) h
    exact ⟨e⟩
  · intro x
    obtain ⟨_,_,inf,fin,_,eq,contra⟩ := InfiniteCase.certificate x
    refine ⟨inf,fin,eq,fun h => ?_⟩
    obtain ⟨n,e,p⟩ := compose ({x},powers x) ({x},single x) h
    exact contra _ _ fin n e p
end
end Arche.Lessons.Astra.FreeTietze1.Tietze
