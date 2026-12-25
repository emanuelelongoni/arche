import Arche.Lessons.Category.EndsExamples

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim8

/-!
Certificate for the claim `m8` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in the
answer to "The two ends of the graphs". A `Graph` has a set `V` of points and a set `E` of arrows, and each
arrow `e` begins at `s e` and ends at `t e`. Nothing else is asked, so several arrows between two points and
loops are allowed. A map of graphs sends points to points and arrows to arrows, so that beginnings go to
beginnings and ends to ends.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Initial Terminal)
open Arche.Lessons.Category.MultigraphCategory (Graph)

universe u w

/-- Claim `m8`. A graph is initial exactly if it has no points, and terminal exactly if it has exactly one
point and exactly one arrow. A graph with one point and no arrow is not terminal, for no graph with an arrow
has a map to it. -/
theorem certificate :
    (∀ G : Graph.{u, w}, Initial G ↔ IsEmpty G.V) ∧
    (∀ G : Graph.{u, w}, Terminal G ↔ (∃! _x : G.V, True) ∧ ∃! _e : G.E, True) ∧
    ∀ G : Graph.{u, w}, (∃! _x : G.V, True) → IsEmpty G.E →
      ¬ Terminal G ∧ ∀ H : Graph.{u, w}, Nonempty H.E → IsEmpty (H ⟶ G) := by
  obtain ⟨initial, terminal, noMap, _⟩ := Arche.Lessons.Category.EndsExamples.graphs.{u, u, w, w}
  have last (G : Graph.{u, w}) : Terminal G ↔ (∃! _x : G.V, True) ∧ ∃! _e : G.E, True :=
    (terminal G).1.trans
      ⟨fun ⟨x, l, hx, hl⟩ => ⟨⟨x, trivial, fun y _ => hx y⟩, ⟨l, trivial, fun e _ => hl e⟩⟩,
        fun ⟨⟨x, _, hx⟩, ⟨l, _, hl⟩⟩ => ⟨x, l, fun y => hx y trivial, fun e => hl e trivial⟩⟩
  refine ⟨fun G => (initial G).1, last, fun G _ none => ⟨fun h => ?_, fun H some => noMap H G some none⟩⟩
  obtain ⟨l, _⟩ := ((last G).mp h).2
  exact none.false l

end Arche.Developments.CountingThrough.Claim8
