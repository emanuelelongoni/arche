import Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph

set_option autoImplicit false

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Coset

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u v w

variable {X : Type u} {m : ℕ} {G : XGraph.{u,v,w} X}

/-- A prefix of one of the drawn walks, together with its endpoint. -/
def PrefixAt (a : G.V) (p : Fin m → List (G.E × Bool)) (x : G.V)
    (l : List (G.E × Bool)) : Prop :=
  G.IsWalk a l x ∧ ∃ i r, p i = l ++ r

/-- Each edge is drawn once. The walks cover all vertices, return to the
base only at their ends and have distinct interior vertices. -/
structure Bouquet (G : XGraph.{u,v,w} X) (a : G.V) (p : Fin m → List (G.E × Bool)) : Prop where
  walk : ∀ i, G.IsWalk a (p i) a
  once : let es := (List.finRange m).flatMap fun i => (p i).map Prod.fst
         es.Nodup ∧ ∀ e : G.E, e ∈ es
  cover : ∀ x, ∃ l, PrefixAt (G := G) a p x l
  base : ∀ l, PrefixAt (G := G) a p a l → l = [] ∨ ∃ i, l = p i
  unique : ∀ x, x ≠ a → ∀ l r,
    PrefixAt (G := G) a p x l → PrefixAt (G := G) a p x r → l = r

variable {a : G.V} {p : Fin m → List (G.E × Bool)} {H : Subgroup (FreeGroup X)}

theorem uses (B : Bouquet G a p) (e : G.E) : ∃ i l d r, p i = l ++ (e,d) :: r := by
  obtain ⟨i, _, he⟩ := List.mem_flatMap.mp (B.once.2 e)
  obtain ⟨⟨f, d⟩, h, rfl⟩ := List.mem_map.mp he
  obtain ⟨l, r, eq⟩ := List.append_of_mem h
  exact ⟨i, l, d, r, eq⟩

/-- Send each vertex to the right coset of the word up to that vertex.
At the base all complete petals give the same coset as the empty prefix. -/
theorem initial (B : Bouquet G a p) (hg : ∀ i, mk (G.label (p i)) ∈ H) :
    Nonempty (BasedHom G a (cosetGraph H) (coset H 1)) := by
  choose path hpath using B.cover
  let f := fun x => coset H (mk (G.label (path x)))
  have returns (l) (hl : PrefixAt (G := G) a p a l) :
      coset H (mk (G.label l)) = coset H 1 := by
    rcases B.base l hl with rfl | ⟨i, rfl⟩
    · rfl
    · rw [coset_eq, one_mul, inv_mem_iff]
      exact hg i
  have prefixVal (x l) (hl : PrefixAt (G := G) a p x l) :
      f x = coset H (mk (G.label l)) := by
    by_cases h : x = a
    · subst x
      exact (returns _ (hpath a)).trans (returns _ hl).symm
    · dsimp [f]
      rw [B.unique x h _ _ (hpath x) hl]
  refine ⟨⟨f, fun e => (f (G.start e), G.lab e), fun _ => rfl, ?_, fun _ => rfl,
    returns _ (hpath a)⟩⟩
  intro e
  change move H (of (G.lab e)) (f (G.start e)) = f (G.stop e)
  obtain ⟨i, l, d, r, eq⟩ := uses B e
  have hw := B.walk i
  rw [eq] at hw
  obtain ⟨z, hl, hz, _⟩ := XGraph.isWalk_append.mp hw
  have before := prefixVal (G.from' (e,d)) l ⟨hz ▸ hl, i, (e,d) :: r, eq⟩
  have after := prefixVal (G.to' (e,d)) (l ++ [(e,d)])
    ⟨XGraph.isWalk_append.mpr ⟨z, hl, hz, rfl⟩, i, r, by simpa using eq⟩
  rw [XGraph.label_append, ← mul_mk] at after
  cases d
  · change f (G.stop e) = _ at before
    change f (G.start e) = coset H (mk (G.label l) * mk [(G.lab e, false)]) at after
    rw [after, before, mk_eq_inv_of, move_coset, inv_mul_cancel_right]
  · change f (G.start e) = _ at before
    change f (G.stop e) = coset H (mk (G.label l) * mk [(G.lab e, true)]) at after
    rw [after, before, mk_eq_of, move_coset]

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Coset
