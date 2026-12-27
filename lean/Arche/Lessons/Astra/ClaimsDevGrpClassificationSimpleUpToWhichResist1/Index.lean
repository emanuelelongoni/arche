import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationSimpleUpToWhichResist1.Index

open Arche.Lessons.Catalogue.Sylow.SimpleInAlternating

/-- A proper subgroup gives a faithful action on its cosets by simplicity.
Fewer than k cosets would give at most (k-1)! permutations. -/
lemma lower (k : ℕ) (hk : 5 ≤ k) (H : Subgroup (alternatingGroup (Fin k))) (h : H ≠ ⊤) :
    k ≤ H.index := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simpa using hk)
  have inj := faithful (moves_cosets H (Subgroup.one_lt_index_of_ne_top h))
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_perm, ← Subgroup.index_eq_card] at le
  have card := two_mul_nat_card_alternatingGroup (α := Fin k)
  rw [Nat.card_perm, Nat.card_fin] at card
  by_contra! lt
  have bound := le.trans (Nat.factorial_le (show H.index ≤ k-1 by omega))
  have fac : k.factorial = k * (k-1).factorial := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.factorial_succ (k-1)
  have strict := Nat.mul_lt_mul_of_pos_right (show 2 < k by omega) (Nat.factorial_pos (k-1))
  omega

/-- Claim m2. The image of the conjugation action on the k Sylow subgroups
is either all of the alternating group or a subgroup of index at least k. -/
theorem certificate (k : ℕ) (hk : 5 ≤ k) :
    (∀ H : Subgroup (alternatingGroup (Fin k)), H ≠ ⊤ → k ≤ H.index) ∧
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G], (∃ x y : G, x*y ≠ y*x) →
      ∀ p : ℕ, p.Prime → Nat.card (Sylow p G) = k →
        Nat.card G = k.factorial / 2 ∨ k * Nat.card G ≤ k.factorial / 2 := by
  refine ⟨lower k hk, ?_⟩
  intro G _ _ _ nonab p hp count
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨_,⟨e⟩,embed,_⟩ := evenAction (trivial_by_kernel nonab)
    (show 1 < k by omega) count (moves_sylow (by omega))
  obtain ⟨f,inj,_⟩ := embed e
  have size := f.range.index_mul_card
  have same := Nat.card_congr (MonoidHom.ofInjective inj).toEquiv
  rw [← same, nat_card_alternatingGroup, Nat.card_fin] at size
  by_cases full : f.range = ⊤
  · rw [full, Subgroup.index_top, one_mul] at size
    exact Or.inl size
  · exact Or.inr ((Nat.mul_le_mul_right _ (lower k hk _ full)).trans_eq size)

end Arche.Lessons.Astra.ClaimsDevGrpClassificationSimpleUpToWhichResist1.Index
