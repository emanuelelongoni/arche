import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Developments.OtherNames.Claim1

/-!
Certificate for the claim `m1` of
`dev.grp.permutations.conjugacy-is-cycle-type.other-names`, stated in the opening and in the section
"Renamings that nobody notices".

The places of the deck are the numbers `0, ..., 7`, the elements of `Fin 8`. The product of
permutations is read from right to left. `c[1, 2, 4]` is the cycle `1 → 2 → 4 → 1`.
-/

/-- The perfect shuffle of 8 cards, as a permutation of the places. The table lists the new places
of the cards in the places `0, ..., 7`. The first part of `certificate` says that it follows the
rule of the claim. -/
def shuffle : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 4, 6, 1, 3, 5, 7]
  invFun := ![0, 4, 1, 5, 2, 6, 3, 7]
  left_inv := by decide
  right_inv := by decide

/-- Ben's renaming: `i` becomes `7 - i`. -/
def ben : Equiv.Perm (Fin 8) where
  toFun i := 7 - i
  invFun i := 7 - i
  left_inv := by decide
  right_inv := by decide

/-- The renaming read off from the two notes written one under the other: it sends
`1, 2, 4, 3, 6, 5, 0, 7` to `0, 1, 2, 3, 4, 5, 6, 7`, in this order. -/
def clara : Equiv.Perm (Fin 8) where
  toFun := ![6, 0, 1, 3, 2, 5, 4, 7]
  invFun := ![1, 2, 4, 3, 6, 5, 0, 7]
  left_inv := by decide
  right_inv := by decide

/-- The shuffle has two cycles of length 3 and no other cycle of length at least 2. -/
theorem cycleType_shuffle : shuffle.cycleType = {3, 3} := by
  have h : shuffle = c[1, 2, 4] * c[3, 6, 5] := by decide
  have h1 : (c[1, 2, 4] : Equiv.Perm (Fin 8)).IsThreeCycle :=
    card_supportFinset_eq_three_iff.1 (by decide)
  have h2 : (c[3, 6, 5] : Equiv.Perm (Fin 8)).IsThreeCycle :=
    card_supportFinset_eq_three_iff.1 (by decide)
  have hd : Equiv.Perm.Disjoint (c[1, 2, 4] : Equiv.Perm (Fin 8)) c[3, 6, 5] := by
    unfold Equiv.Perm.Disjoint
    decide
  rw [h, hd.cycleType_mul, h1.cycleType, h2.cycleType]
  rfl

/-- Exactly 36 permutations commute with the shuffle. -/
theorem card_commute : {s : Equiv.Perm (Fin 8) | s * shuffle = shuffle * s}.ncard = 36 := by
  have h := Equiv.Perm.nat_card_centralizer shuffle
  rw [cycleType_shuffle] at h
  have e : {s : Equiv.Perm (Fin 8) | s * shuffle = shuffle * s} =
      (Subgroup.centralizer {shuffle} : Set (Equiv.Perm (Fin 8))) := by
    ext s
    exact Subgroup.mem_centralizer_singleton_iff.symm
  rw [e]
  exact h.trans (by decide)

/-- The certificate, in the order of the claim. The shuffle follows the rule `i ↦ 2 i` for `i < 4`,
`i ↦ 2 i - 7` for `i ≥ 4`, and is `(1 2 4)(3 6 5)`. Ben's renaming `i ↦ 7 - i` commutes with it and
carries the points of each cycle of length 3 to those of the other. Clara's renaming sends
`1, 2, 4, 3, 6, 5, 0, 7` to `0, ..., 7` and turns the shuffle into `(0 1 2)(3 4 5)`. No renaming
turns it into `(0 1 2 3)(4 5 6)`. Exactly 36 permutations commute with the shuffle, exactly 36
renamings give Clara's note, and exactly 1120 permutations are conjugate to the shuffle. -/
theorem certificate :
    (∀ i : Fin 8, (shuffle i : ℕ) = if (i : ℕ) < 4 then 2 * (i : ℕ) else 2 * (i : ℕ) - 7) ∧
    shuffle = c[1, 2, 4] * c[3, 6, 5] ∧
    ((∀ i : Fin 8, (ben i : ℕ) = 7 - (i : ℕ)) ∧ ben * shuffle = shuffle * ben ∧
      ben '' {1, 2, 4} = {3, 6, 5} ∧ ben '' {3, 6, 5} = {1, 2, 4}) ∧
    (List.map clara [1, 2, 4, 3, 6, 5, 0, 7] = [0, 1, 2, 3, 4, 5, 6, 7] ∧
      clara * shuffle * clara⁻¹ = c[0, 1, 2] * c[3, 4, 5]) ∧
    (¬ ∃ s : Equiv.Perm (Fin 8), s * shuffle * s⁻¹ = c[0, 1, 2, 3] * c[4, 5, 6]) ∧
    {s : Equiv.Perm (Fin 8) | s * shuffle = shuffle * s}.ncard = 36 ∧
    {s : Equiv.Perm (Fin 8) | s * shuffle * s⁻¹ = c[0, 1, 2] * c[3, 4, 5]}.ncard = 36 ∧
    {r : Equiv.Perm (Fin 8) | IsConj shuffle r}.ncard = 1120 := by
  have hc : clara * shuffle * clara⁻¹ = c[0, 1, 2] * c[3, 4, 5] := by decide
  refine ⟨by decide, by decide, ⟨by decide, by decide, ?_, ?_⟩, ⟨by decide, hc⟩, ?_, card_commute,
    ?_, ?_⟩
  · ext x; revert x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · ext x; revert x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · rintro ⟨s, hs⟩
    have h3 : shuffle ^ 3 = 1 := by decide
    have h : (c[0, 1, 2, 3] * c[4, 5, 6] : Equiv.Perm (Fin 8)) ^ 3 = 1 := by
      rw [← hs, conj_pow, h3, mul_one, mul_inv_cancel]
    exact absurd h (by decide)
  · have e : {s : Equiv.Perm (Fin 8) | s * shuffle * s⁻¹ = c[0, 1, 2] * c[3, 4, 5]} =
        (fun g => clara * g) '' {g | g * shuffle = shuffle * g} := by
      ext s
      constructor
      · intro hs
        rw [Set.mem_ofPred_eq, ← hc] at hs
        refine ⟨clara⁻¹ * s, ?_, mul_inv_cancel_left _ _⟩
        calc clara⁻¹ * s * shuffle = clara⁻¹ * (s * shuffle * s⁻¹) * s := by group
          _ = shuffle * (clara⁻¹ * s) := by rw [hs]; group
      · rintro ⟨g, hg, rfl⟩
        rw [Set.mem_ofPred_eq] at hg ⊢
        rw [← hc]
        calc clara * g * shuffle * (clara * g)⁻¹ = clara * (g * shuffle) * g⁻¹ * clara⁻¹ := by group
          _ = clara * shuffle * clara⁻¹ := by rw [hg]; group
    rw [e, Set.ncard_image_of_injective _ (mul_right_injective clara), card_commute]
  · have h := Equiv.Perm.card_isConj_eq shuffle
    rw [cycleType_shuffle] at h
    exact h.trans (by decide)

end Arche.Developments.OtherNames.Claim1
