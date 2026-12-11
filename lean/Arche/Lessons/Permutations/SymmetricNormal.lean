import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic

namespace Arche.Lessons.Permutations.SymmetricNormal

open Equiv

private theorem pointTypeNontrivial {n : ℕ} (h : 5 ≤ n) : Nontrivial (Fin n) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [Fintype.card_fin]
  omega

theorem alternatingStrictlyBetween {n : ℕ} (h : 5 ≤ n) :
    ⊥ < alternatingGroup (Fin n) ∧ alternatingGroup (Fin n) < ⊤ := by
  have : Nontrivial (Fin n) := pointTypeNontrivial h
  have hcard : 3 ≤ Nat.card (Fin n) := by
    rw [Nat.card_fin]
    omega
  have halt := alternatingGroup.nontrivial_of_three_le_card hcard
  refine ⟨bot_lt_iff_ne_bot.mpr ((alternatingGroup (Fin n)).nontrivial_iff_ne_bot.mp halt), ?_⟩
  have hcoatom : IsCoatom (alternatingGroup (Fin n)) :=
    Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two)
  exact lt_top_iff_ne_top.mpr hcoatom.1

theorem normalSubgroupsFromFive {n : ℕ} (h : 5 ≤ n) (N : Subgroup (Perm (Fin n))) :
    N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤ := by
  have : Nontrivial (Fin n) := pointTypeNontrivial h
  constructor
  · intro hn
    have : N.Normal := hn
    rcases eq_or_ne N ⊥ with heq | hne
    · exact Or.inl heq
    · right
      rcases eq_or_ne N ⊤ with heq | hneTop
      · exact Or.inr heq
      · left
        have hle : alternatingGroup (Fin n) ≤ N :=
          Equiv.Perm.alternatingGroup_le_of_normal (by simpa using h)
            (N.nontrivial_iff_ne_bot.mpr hne)
        have hcoatom : IsCoatom (alternatingGroup (Fin n)) :=
          Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two)
        exact le_antisymm ((isCoatom_iff_ge_of_le.mp hcoatom).2 N hneTop hle) hle
  · rintro (rfl | rfl | rfl) <;> infer_instance

theorem imageOrdersFromFive {n : ℕ} (h : 5 ≤ n) {G : Type*} [Group G]
    (f : Perm (Fin n) →* G) :
    Nat.card f.range = n.factorial ∨ Nat.card f.range = 2 ∨ Nat.card f.range = 1 := by
  have : Nontrivial (Fin n) := pointTypeNontrivial h
  have hker := (normalSubgroupsFromFive h f.ker).mp inferInstance
  rw [← Subgroup.index_ker]
  rcases hker with heq | heq | heq
  · left
    rw [heq, Subgroup.index_bot, Nat.card_perm, Nat.card_fin]
  · right
    left
    rw [heq, alternatingGroup.index_eq_two]
  · right
    right
    rw [heq, Subgroup.index_top]

theorem extraNormalSubgroupAtFour :
    ∃ V : Subgroup (Perm (Fin 4)), V.Normal ∧ Nat.card V = 4 ∧
      V ≠ ⊥ ∧ V ≠ alternatingGroup (Fin 4) ∧ V ≠ ⊤ := by
  let A := alternatingGroup (Fin 4)
  let K := alternatingGroup.kleinFour (Fin 4)
  have hc : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have : K.Characteristic := alternatingGroup.characteristic_kleinFour hc
  let V := K.map A.subtype
  have hV : Nat.card V = 4 :=
    (Nat.card_congr (K.equivMapOfInjective A.subtype Subtype.val_injective).toEquiv).symm.trans
      (alternatingGroup.kleinFour_card_of_card_eq_four hc)
  have hA : Nat.card A = 12 := alternatingGroup.card_of_card_eq_four hc
  refine ⟨V, inferInstance, hV, ?_, ?_, ?_⟩
  · intro heq
    rw [heq, Subgroup.card_bot] at hV
    omega
  · intro heq
    change V = A at heq
    rw [heq] at hV
    omega
  · intro heq
    rw [heq, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hV
    norm_num at hV

end Arche.Lessons.Permutations.SymmetricNormal
