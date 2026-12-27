import Arche.Lessons.GroupProofs.FreeGraphs1.Shared

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w v' w'
variable {X : Type u} {G : XGraph.{u,v,w} X} {D : XGraph.{u,v',w'} X}
  {a : G.V} {b : D.V}

/-- Exactly the identifications made by merging two objects (possibly already equal). -/
def Merge {A : Type*} (p q x y : A) :=
  x = y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)

/-- A fold up to renaming. Orient both steps out of the common vertex,
so the false direction represents a common end. -/
structure Fold (f : BasedHom G a D b) where
  e : G.E
  e' : G.E
  dir : Bool
  different : e ≠ e'
  same : G.lab e = G.lab e'
  source : G.from' (e,dir) = G.from' (e',dir)
  ontoV : Function.Surjective f.onV
  ontoE : Function.Surjective f.onE
  vertices : ∀ x y, f.onV x = f.onV y ↔
    Merge (G.to' (e,dir)) (G.to' (e',dir)) x y
  edges : ∀ x y, f.onE x = f.onE y ↔ Merge e e' x y

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Shared
