import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check01

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-01`.

S3 acts on {1, 2, 3} by evaluation; in Lean the points 1, 2, 3 are 0, 1, 2 of `Fin 3`.
Sorting the six elements by where they send the point 1 (here 0) gives the answer key
and the three piles of two elements. Claimed: the six named permutations are distinct and
are all of S3; the names are right; the answer key; the three piles and their sizes.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The six named permutations, as a list: e, (2 3), (1 2), (1 2 3), (1 3), (1 3 2). -/
def sixList : List S3 :=
  [1, Equiv.swap 1 2, Equiv.swap 0 1, finRotate 3, Equiv.swap 0 2, (finRotate 3)⁻¹]

/-- The six named permutations as a finite set. -/
def six : Finset S3 := sixList.toFinset

/-- The six named permutations are pairwise distinct and are all of S3. -/
theorem six_are_all :
    sixList.Nodup ∧ six = Finset.univ ∧ six.card = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The cycle (1 2 3) is `finRotate 3`: it sends 1 to 2, 2 to 3, 3 to 1. -/
theorem finRotate_names : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by
  decide

/-- The answer key: the image of the point 0 under each of the six elements. -/
theorem answer_key :
    (1 : S3) 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (0 : Fin 3) 1 0 = 1 ∧
      finRotate 3 0 = 1 ∧ Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ (finRotate 3)⁻¹ 0 = 2 := by
  decide

/-- The three piles, each of two elements. -/
theorem piles :
    Finset.univ.filter (fun σ : S3 => σ 0 = 0) = {1, Equiv.swap 1 2} ∧
    Finset.univ.filter (fun σ : S3 => σ 0 = 1) = {Equiv.swap 0 1, finRotate 3} ∧
    Finset.univ.filter (fun σ : S3 => σ 0 = 2) = {Equiv.swap 0 2, (finRotate 3)⁻¹} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem pile_cards :
    (Finset.univ.filter (fun σ : S3 => σ 0 = 0)).card = 2 ∧
    (Finset.univ.filter (fun σ : S3 => σ 0 = 1)).card = 2 ∧
    (Finset.univ.filter (fun σ : S3 => σ 0 = 2)).card = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The whole check. -/
theorem certificate :
    (sixList.Nodup ∧ six = Finset.univ ∧ six.card = 6) ∧
    (finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0) ∧
    ((1 : S3) 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (0 : Fin 3) 1 0 = 1 ∧
      finRotate 3 0 = 1 ∧ Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ (finRotate 3)⁻¹ 0 = 2) ∧
    (Finset.univ.filter (fun σ : S3 => σ 0 = 0) = {1, Equiv.swap 1 2} ∧
      Finset.univ.filter (fun σ : S3 => σ 0 = 1) = {Equiv.swap 0 1, finRotate 3} ∧
      Finset.univ.filter (fun σ : S3 => σ 0 = 2) = {Equiv.swap 0 2, (finRotate 3)⁻¹}) ∧
    ((Finset.univ.filter (fun σ : S3 => σ 0 = 0)).card = 2 ∧
      (Finset.univ.filter (fun σ : S3 => σ 0 = 1)).card = 2 ∧
      (Finset.univ.filter (fun σ : S3 => σ 0 = 2)).card = 2) :=
  ⟨six_are_all, finRotate_names, answer_key, piles, pile_cards⟩

end Arche.Developments.OrbitMapFibres.Check01
