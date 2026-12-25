import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated in the pause
"In a commutative group answer with `x`". The six symmetries of a triangle are the rearrangements
`Perm (Fin 3)` of its corners, and the three rotations are `alternatingGroup (Fin 3)`. The neutral element
is written `1`.
-/

open Equiv

universe u

/-- A rule: for each group and each element of it an element of the same group. -/
abbrev Rule := ∀ (G : Type u) [Group G], G → G

/-- The group is commutative. -/
def Commutative (G : Type u) [Group G] : Prop := ∀ a b : G, a * b = b * a

open Classical in
/-- "In a commutative group answer with `x`, in all other groups with the neutral element." -/
noncomputable def rule : Rule.{u} := fun G _ x => if Commutative G then x else 1

/-- The rule agrees with the homomorphism `f`: if `x` has the answer `y`, then `f(x)` has the answer
`f(y)`. -/
def AgreesWith (r : Rule.{u}) {G H : Type u} [Group G] [Group H] (f : G →* H) : Prop :=
  ∀ x : G, r H (f x) = f (r G x)

/-- The rotations commute. -/
theorem rotations : Commutative (alternatingGroup (Fin 3)) := by
  unfold Commutative
  decide

/-- The symmetries do not. -/
theorem symmetries : ¬ Commutative (Perm (Fin 3)) := by
  unfold Commutative
  decide

/-- Claim `m1`. The groups have three and six elements, the first is commutative and the second is not.
For every rotation `x` that moves something the answer is `x` in the first group and the neutral element in
the second. There is such a rotation, so the rule does not agree with the inclusion. -/
theorem certificate :
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Nat.card (Perm (Fin 3)) = 6 ∧
    Commutative (alternatingGroup (Fin 3)) ∧ ¬ Commutative (Perm (Fin 3)) ∧
    (∃ x : alternatingGroup (Fin 3), x ≠ 1) ∧
    (∀ x : alternatingGroup (Fin 3), x ≠ 1 →
      rule _ x = x ∧ rule _ (x : Perm (Fin 3)) = 1 ∧
      rule _ ((alternatingGroup (Fin 3)).subtype x) ≠ (alternatingGroup (Fin 3)).subtype (rule _ x)) ∧
    ¬ AgreesWith rule (alternatingGroup (Fin 3)).subtype := by
  have some : ∃ x : alternatingGroup (Fin 3), x ≠ 1 := by decide
  have inA (x : alternatingGroup (Fin 3)) : rule _ x = x := ite_eq_left rotations
  have inS (x : Perm (Fin 3)) : rule _ x = 1 := ite_eq_right symmetries
  have differ (x : alternatingGroup (Fin 3)) (hx : x ≠ 1) :
      rule _ ((alternatingGroup (Fin 3)).subtype x) ≠
        (alternatingGroup (Fin 3)).subtype (rule _ x) := by
    rw [inA, inS]
    exact fun h => hx (Subtype.ext h.symm)
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by rw [Nat.card_eq_fintype_card]; decide,
    rotations, symmetries, some, fun x hx => ⟨inA x, inS x, differ x hx⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := some
  exact differ x hx (h x)

end Arche.Developments.RuleForEveryone.Claim1
