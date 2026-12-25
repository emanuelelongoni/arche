import Arche.Lessons.First.W3Natural.Groups
import Mathlib.GroupTheory.Coset.Card

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.natural.preserves.through-and-back`, stated at "What becomes of
`S₃`?" and in the pause after the false claim. `S₃` is `Perm (Fin 3)` and `A₃` is `alternatingGroup (Fin 3)`,
the rearrangements with sign `1`. `commutator G` is the derived subgroup `G'`, `Group.Abelianization G` is
`G / G'`, and `abel` is the functor `G ↦ G^ab` of the atom `cat.natural.abelianisation`.
-/

open CategoryTheory Equiv
open Arche.Lessons.First.W3Natural.Groups (abel incl derived abel_incl card_rotations)

/-- `S₃^ab` has `6 / 3 = 2` elements. -/
theorem card_ab : Nat.card (Group.Abelianization (Perm (Fin 3))) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator (Perm (Fin 3)))
  have six : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have three : Nat.card (commutator (Perm (Fin 3))) = 3 := by
    rw [derived, Nat.card_eq_fintype_card]
    decide
  rw [six, three] at h
  change Nat.card (Perm (Fin 3) ⧸ commutator (Perm (Fin 3))) = 2
  omega

/-- Claim `m5`. The last part is proved as in the text: `r^ab ∘ i^ab` would be the identity of a group with
three elements, but `i^ab` has only one value. -/
theorem certificate :
    commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
    (∀ p : Perm (Fin 3), p ∈ alternatingGroup (Fin 3) ↔ Perm.sign p = 1) ∧
    Nat.card (Group.Abelianization (Perm (Fin 3))) = 2 ∧
    ¬ ∃ r : Perm (Fin 3) →* alternatingGroup (Fin 3), ∀ x : alternatingGroup (Fin 3), r x = x := by
  refine ⟨derived, by rw [Nat.card_eq_fintype_card]; decide, fun _ => Perm.mem_alternatingGroup,
    card_ab, ?_⟩
  rintro ⟨r, hr⟩
  have back : incl ≫ GrpCat.ofHom r = 𝟙 _ := GrpCat.ext hr
  have kept : abel.map incl ≫ abel.map (GrpCat.ofHom r) = 𝟙 _ := by
    rw [← abel.map_comp, back, abel.map_id]
  have one (z : Group.Abelianization (alternatingGroup (Fin 3))) : z = 1 := by
    have h := ConcreteCategory.congr_hom kept z
    have g := congrArg (abel.map (GrpCat.ofHom r)).hom (abel_incl z)
    exact h.symm.trans (g.trans (map_one (abel.map (GrpCat.ofHom r)).hom))
  have : Subsingleton (Group.Abelianization (alternatingGroup (Fin 3))) :=
    ⟨fun a b => (one a).trans (one b).symm⟩
  have h := card_rotations
  rw [Nat.card_of_subsingleton 1] at h
  exact absurd h (by norm_num)

end Arche.Developments.ThroughAndBack.Claim5
