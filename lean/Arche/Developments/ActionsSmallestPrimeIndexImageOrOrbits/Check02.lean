import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum.Prime

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check02
abbrev S := Equiv.Perm (Fin 3)
def pairS : Finset S := {1, Equiv.swap 0 1}

def K : Subgroup S where
  carrier := ↑pairS
  one_mem' := show (1 : S) ∈ pairS by decide
  mul_mem' := by
    have mul : ∀ a ∈ pairS, ∀ b ∈ pairS, a * b ∈ pairS := by decide
    exact fun {a b} ha hb => mul a ha b hb
  inv_mem' := by
    have inv : ∀ a ∈ pairS, a⁻¹ ∈ pairS := by decide
    exact fun {a} ha => inv a ha

lemma indexK : K.index = 3 := by
  rw [Subgroup.index_eq_card_div, Nat.card_perm, Nat.card_fin]
  change 6 / Nat.card (↥pairS) = 3
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

lemma notNormal : ¬ K.Normal := by
  intro normal
  have bad : (Equiv.swap 0 2 : S) * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∉ pairS := by decide
  exact bad (normal.conj_mem _ (show (Equiv.swap 0 1 : S) ∈ pairS by decide) _)

abbrev A := alternatingGroup (Fin 4)

lemma noTwo (L : Subgroup A) (idx : L.index = 2) : False := by
  have top : ⊤ ≤ L := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro c hc
    change Equiv.Perm.IsThreeCycle c.val at hc
    have cube : c ^ 3 = 1 := by
      apply Subtype.ext
      change c.val ^ 3 = 1
      rw [← hc.orderOf, pow_orderOf_eq_one]
    have square : c * c ∈ L := (Subgroup.mul_mem_iff_of_index_two idx).mpr Iff.rfl
    have m : c * c * c ∈ L := by rw [← pow_two, ← pow_succ, cube]; exact L.one_mem
    exact (Subgroup.mul_mem_iff_of_index_two idx |>.mp m).mp square
  have := Subgroup.index_eq_one.mpr (top_unique top)
  omega

theorem certificate :
    (∀ {G : Type*} [Group G] [Finite G], 1 < Nat.card G →
      ∀ H : Subgroup G, H.index = (Nat.card G).minFac → H.Normal) ∧
    (Nat.card S = 6 ∧ K.index = 3 ∧ Nat.Prime 3 ∧ 3 ∣ (6 : ℕ) ∧
      (∀ q : ℕ, q.Prime → q ∣ 6 → q ≤ 3) ∧ ¬ K.Normal) ∧
    (Nat.card A = 12 ∧ Nat.minFac 12 = 2 ∧ ∀ L : Subgroup A, L.index ≠ 2) := by
  refine ⟨fun _ _ idx => Subgroup.normal_of_index_eq_minFac_card idx,
    ⟨?_, indexK, by decide, by decide, ?_, notNormal⟩, ?_, by norm_num, noTwo⟩
  · rw [Nat.card_perm, Nat.card_fin]; rfl
  · intro q h d
    rcases h.dvd_mul.mp (show q ∣ 2 * 3 from d) with e | e
    · exact (Nat.le_of_dvd (by decide) e).trans (by decide)
    · exact Nat.le_of_dvd (by decide) e
  · rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check02
