import Arche.Lessons.First.W2Laws.Circuits

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim4
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean
open Arche.Lessons.First.W2Laws

/-!
Certificate for the claim `m4` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the section
"The machines form an algebra".

`{0,1}` is `Fin 2`, and `lat` is the algebra `{0,1}` with minimum and maximum. The proofs are those of the
example `alg.laws.eg-circuits`.
-/

/-- The four maps `x`, `y`, `min(x, y)` and `max(x, y)` on `{0,1}²`. -/
def four : Set (Op (Fin 2) 2) :=
  {fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1), fun a => max (a 0) (a 1)}

/-- The claim `m4`. -/
theorem certificate :
    -- the four are different
    four.ncard = 4 ∧
    -- closed under minimum and maximum, taken at each position
    (∀ f ∈ four, ∀ g ∈ four,
      (fun a => min (f a) (g a)) ∈ four ∧ (fun a => max (f a) (g a)) ∈ four) ∧
    -- exactly the term operations with two places for minimum and maximum
    termOps lat 2 = four :=
  ⟨Circuits.four_card, fun _ hf _ hg => Circuits.four_closed hf hg, Circuits.termOps_lat⟩

end Arche.Developments.BoxOfGates.Claim4
