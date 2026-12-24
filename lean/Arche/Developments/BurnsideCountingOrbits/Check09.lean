import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check09

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-09`.

`S₃ = Equiv.Perm (Fin 3)` acts on itself by conjugation, `g · x = g x g⁻¹`. Cycles are
one-based in the mathematics and zero-based in `Fin 3`: `(1 2) = swap 0 1`, `(1 3) = swap 0 2`,
`(2 3) = swap 1 2`, `(1 2 3) = finRotate 3`, `(1 3 2) = (finRotate 3)⁻¹`.

Claimed: the identity fixes 6 elements; each transposition fixes 2 (and the fixed set of
`(1 2)` is `{e, (1 2)}`); `(1 2 3)` and its inverse fix 3 (the fixed set of `(1 2 3)` is `A₃`);
`g x g⁻¹ = x ↔ g x = x g` in any group; the orbits (conjugacy classes, computed directly as
images of `g ↦ g x g⁻¹`) number 3 and are `{e}`, the transpositions, the 3-cycles; the sum of the
fixed-point counts is `18 = 3 · 6`, that is (number of orbits) · `|S₃|`; and Mathlib's
`ConjClasses S₃` has 3 elements.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The elements of `S₃` fixed by `g` under conjugation. -/
def fixedBy (g : S3) : Finset S3 :=
  Finset.univ.filter (fun x => g * x * g⁻¹ = x)

/-- The orbit of `x` under conjugation, as the image of `g ↦ g x g⁻¹`. -/
def conjClass (x : S3) : Finset S3 :=
  Finset.univ.image (fun g => g * x * g⁻¹)

theorem fixedBy_one_card : (fixedBy 1).card = 6 := by decide

theorem fixedBy_swap01_card : (fixedBy (Equiv.swap 0 1)).card = 2 := by decide
theorem fixedBy_swap02_card : (fixedBy (Equiv.swap 0 2)).card = 2 := by decide
theorem fixedBy_swap12_card : (fixedBy (Equiv.swap 1 2)).card = 2 := by decide

theorem fixedBy_swap01 : fixedBy (Equiv.swap 0 1) = {1, Equiv.swap 0 1} := by decide

theorem fixedBy_rot_card : (fixedBy (finRotate 3)).card = 3 := by decide
theorem fixedBy_rot_inv_card : (fixedBy (finRotate 3)⁻¹).card = 3 := by decide

theorem fixedBy_rot :
    fixedBy (finRotate 3) = {1, finRotate 3, (finRotate 3)⁻¹} := by decide

theorem conj_iff_comm {G : Type} [Group G] (g x : G) : g * x * g⁻¹ = x ↔ g * x = x * g := by
  rw [mul_inv_eq_iff_eq_mul]

theorem classes_card : (Finset.univ.image conjClass).card = 3 := by decide

theorem classes_eq :
    Finset.univ.image conjClass =
      {{1}, {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2},
        {finRotate 3, (finRotate 3)⁻¹}} := by decide

theorem sum_fixed : ∑ g : S3, (fixedBy g).card = 18 := by decide

theorem burnside_total :
    ∑ g : S3, (fixedBy g).card = (Finset.univ.image conjClass).card * Fintype.card S3 := by
  decide

theorem conjClasses_card : Nat.card (ConjClasses S3) = 3 := by
  let _ : DecidableRel (IsConj : S3 → S3 → Prop) :=
    fun a b => decidable_of_iff (∃ c : S3, c * a * c⁻¹ = b) (by rw [isConj_iff])
  rw [Nat.card_eq_fintype_card]
  decide

theorem certificate :
    (fixedBy 1).card = 6 ∧
    ((fixedBy (Equiv.swap 0 1)).card = 2 ∧ (fixedBy (Equiv.swap 0 2)).card = 2 ∧
      (fixedBy (Equiv.swap 1 2)).card = 2 ∧
      fixedBy (Equiv.swap 0 1) = {1, Equiv.swap 0 1}) ∧
    ((fixedBy (finRotate 3)).card = 3 ∧ (fixedBy (finRotate 3)⁻¹).card = 3 ∧
      fixedBy (finRotate 3) = {1, finRotate 3, (finRotate 3)⁻¹}) ∧
    (∀ (G : Type) [Group G] (g x : G), g * x * g⁻¹ = x ↔ g * x = x * g) ∧
    ((Finset.univ.image conjClass).card = 3 ∧
      Finset.univ.image conjClass =
        {{1}, {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2},
          {finRotate 3, (finRotate 3)⁻¹}}) ∧
    (∑ g : S3, (fixedBy g).card = 18 ∧
      ∑ g : S3, (fixedBy g).card = (Finset.univ.image conjClass).card * Fintype.card S3) ∧
    Nat.card (ConjClasses S3) = 3 :=
  ⟨fixedBy_one_card,
   ⟨fixedBy_swap01_card, fixedBy_swap02_card, fixedBy_swap12_card, fixedBy_swap01⟩,
   ⟨fixedBy_rot_card, fixedBy_rot_inv_card, fixedBy_rot⟩,
   fun _ _ g x => conj_iff_comm g x,
   ⟨classes_card, classes_eq⟩,
   ⟨sum_fixed, burnside_total⟩,
   conjClasses_card⟩

end Arche.Developments.BurnsideCountingOrbits.Check09
