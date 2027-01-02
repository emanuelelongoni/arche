import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Start
import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Theta

/-! Wilson’s theorem for finite simple graphs. Positions assign each tile its place,
so the relative permutation acts on all places other than the hole. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Wilson

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Start Grow Theta Puzzle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


variable [Fintype V]

/-- **comb.nets.wilson.proof**. At every vertex the loop group is alternating
in the bipartite case and symmetric otherwise. Two positions with this hole can
be reached from each other precisely when the relative order has the allowed sign. -/
theorem wilson (G : SimpleGraph V) (h : TwoConnected G) (nc : ¬ CycleGraph G)
    (ne : ¬ Exceptional G) (v : V) :
    (G.IsBipartite → W G v = alternatingGroup (Places v)) ∧
    (¬ G.IsBipartite → W G v = ⊤) ∧
    ∀ {T : Type*} (a b : T ≃ Places v),
      (Reaches G a b ↔ Reaches G b a) ∧
      (Reaches G a b ↔ ¬ G.IsBipartite ∨ sign (a.symm.trans b : Perm (Places v)) = 1) := by
  have good := start h nc ne
  have all := (grow h (theta good)).2.2 v trivial
  have r := classify h.2.1 h.1 (v := v) all
  refine ⟨r.1,r.2,?_⟩
  intro T a b
  rw [reaches_iff,reaches_iff]
  constructor
  · exact ((W G v).inv_mem_iff (x := (a.symm.trans b : Perm (Places v)))).symm
  · by_cases bip : G.IsBipartite
    · simp [r.1 bip,bip,mem_alternatingGroup]
    · simp [r.2 bip,bip]

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Wilson
