import Arche.Lessons.Category.TerminalObjects

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
the first pause of "Two ends". The category is that of all sets of a universe with all maps.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Initial Terminal)

universe u

/-- Claim `m2`. A set is initial if and only if it is empty, and terminal if and only if it has exactly
one element. -/
theorem certificate (S : Type u) :
    (Initial S ↔ IsEmpty S) ∧ (Terminal S ↔ ∃ a : S, ∀ x, x = a) := by
  refine ⟨Arche.Lessons.Category.TerminalObjects.initialSet S,
    (Arche.Lessons.Category.TerminalObjects.terminalSet S).trans ?_⟩
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, fun x => h x trivial⟩, fun ⟨a, h⟩ => ⟨a, trivial, fun x _ => h x⟩⟩

end Arche.Developments.CountingThrough.Claim2
