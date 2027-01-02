import Arche.Lessons.FiniteChance.Space

/-!
# Equally likely points
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.Shared
open Finset Arche.Lessons.FiniteChance

/-- If all points are equally likely, the chance of an event is its share of the points. -/
lemma share {Ω : Type} [Fintype Ω] [Nonempty Ω] (B : Ω → Prop) [DecidablePred B] :
    Space.P (Space.uniform Ω) B = (#{x | B x} : ℝ) / Fintype.card Ω := by
  rw [Space.P, Space.uniformE, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : B x <;> simp [h]

end Arche.Lessons.Next.N12Fair.Shared
