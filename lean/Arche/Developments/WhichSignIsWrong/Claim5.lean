import Arche.Lessons.Heights.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim5

open Arche.Lessons.Heights.Basic

/-!
Certificate for the claim `m5` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"Two camps". The group with the two elements `0` and `1` is `ZMod 2`.
-/

/-- The claim `m5`, for every graph, finite or not. -/
theorem certificate {V : Type*} (G : SimpleGraph V) :
    IsDiff G (fun _ _ => (1 : ZMod 2)) ∧
    (FromHeights G (fun _ _ => (1 : ZMod 2)) ↔ G.Colorable 2) ∧
    (∀ (x y : V) (p : G.Walk x y), sum (fun _ _ => (1 : ZMod 2)) p = (p.length : ZMod 2)) := by
  refine ⟨fun _ _ _ => (by decide : (1 : ZMod 2) = -1), ⟨?_, ?_⟩, fun x y p => ?_⟩
  · rintro ⟨h, hh⟩
    refine ⟨SimpleGraph.Coloring.mk (α := Fin 2) h fun {x y} e he => ?_⟩
    have := hh x y e
    rw [show h x = h y from he, sub_self] at this
    exact absurd this (by decide : (1 : ZMod 2) ≠ 0)
  · rintro ⟨C⟩
    have two : ∀ s t : ZMod 2, s ≠ t → 1 = t - s := by decide
    exact ⟨fun x => (C x : Fin 2), fun x y e => two _ _ (C.valid e)⟩
  · induction p with
    | nil => simp
    | cons e p ih => rw [sum_cons, ih, SimpleGraph.Walk.length_cons, Nat.cast_succ, add_comm]

end Arche.Developments.WhichSignIsWrong.Claim5
