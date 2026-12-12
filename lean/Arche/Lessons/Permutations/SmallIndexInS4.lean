import Mathlib

namespace Arche.Lessons.Permutations.SmallIndexInS4

/-- Source: grp.permutations.false-small-index-in-s4.witness.
The partner of each point in the partition of `Fin 4` into {0, 2} and {1, 3}. -/
def partner : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- Source: grp.permutations.false-small-index-in-s4.witness.
A permutation preserves the partition exactly when it commutes with the partner map. -/
def D : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.centralizer {partner}

/-- Source: grp.permutations.false-small-index-in-s4.witness.
Membership in the pairing stabilizer means sending partners to partners. -/
theorem mem_D_iff (g : Equiv.Perm (Fin 4)) :
    g ∈ D ↔ ∀ x, g (partner x) = partner (g x) := by
  rw [D, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Equiv.Perm.ext_iff]
  rfl

/-- Source: grp.permutations.false-small-index-in-s4.witness.
The explicit pairing stabilizer has order eight. -/
private theorem card_D : Nat.card D = 8 := by
  let : DecidablePred (fun g : Equiv.Perm (Fin 4) => g ∈ D) := fun g =>
    decidable_of_iff _ (mem_D_iff g).symm
  let : Fintype D := Subtype.fintype (fun g : Equiv.Perm (Fin 4) => g ∈ D)
  rw [Nat.card_eq_fintype_card]
  decide

/-- Source: grp.permutations.false-small-index-in-s4.witness.
The partition stabilizer gives a proper, non-normal subgroup of index three distinct from A₄. -/
theorem pairingStabilizerCounterexample :
    Nat.card D = 8 ∧ D.index = 3 ∧ D ≠ ⊤ ∧
      D ≠ alternatingGroup (Fin 4) ∧ ¬ D.Normal := by
  have hcard := D.index_mul_card
  have hs : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  rw [card_D, hs] at hcard
  have hindex : D.index = 3 := by omega
  refine ⟨card_D, hindex, ?_, ?_, ?_⟩
  · intro h
    simp [h] at hindex
  · intro h
    have := (alternatingGroup.index_eq_two (α := Fin 4))
    rw [← h, hindex] at this
    contradiction
  · intro hn
    have hmem : Equiv.swap (0 : Fin 4) 2 ∈ D := (mem_D_iff _).2 (by decide)
    let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let g : Equiv.Perm (Fin 4) := s * Equiv.swap 0 2 * s⁻¹
    have hout : ¬ ∀ x, g (partner x) = partner (g x) := by decide +revert
    exact hout ((mem_D_iff g).1 (hn.conj_mem _ hmem s))

/-- Source: grp.permutations.false-small-index-in-s4.witness.
A proper subgroup of S₄ of index less than four is A₄ or has order eight. -/
theorem smallIndexInS4 (H : Subgroup (Equiv.Perm (Fin 4))) (hproper : H ≠ ⊤)
    (hsmall : H.index < 4) : H = alternatingGroup (Fin 4) ∨ Nat.card H = 8 := by
  have hlarge := H.one_lt_index_of_ne_top hproper
  have hcases : H.index = 2 ∨ H.index = 3 := by omega
  rcases hcases with h | h
  · exact Or.inl (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h)
  · have hcard := H.index_mul_card
    have hs : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    rw [h, hs] at hcard
    exact Or.inr (by omega)

/-- Source: grp.permutations.false-small-index-in-s4.witness.
A proper subgroup of S₃ of index less than three is A₃. -/
theorem smallIndexInS3 (H : Subgroup (Equiv.Perm (Fin 3))) (hproper : H ≠ ⊤)
    (hsmall : H.index < 3) : H = alternatingGroup (Fin 3) := by
  have hlarge := H.one_lt_index_of_ne_top hproper
  exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)

end Arche.Lessons.Permutations.SmallIndexInS4
