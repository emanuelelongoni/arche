import Arche.Lessons.Permutations.Conjugacy

namespace Arche.Lessons.Astra.PermutationsConjugacy2.Distinct

open Equiv Equiv.Perm Subgroup
open Arche.Lessons.Permutations.Conjugacy Arche.Lessons.Permutations.OrderAndCycleType
open scoped Nat

variable {n : ℕ} {m : Fin n → ℕ}

/-- Brackets include the singleton cycles. Take one integer exponent per bracket. -/
def word (F : orderCycleTemplateSlots m ≃ Fin n) (e : ConjugacyBrackets m → ℤ) :
    Perm (Fin n) :=
  Finset.univ.noncommProd (fun b => conjugacyBracketCycle F b ^ e b)
    (fun a _ b _ _ => by
      have h : Commute (conjugacyBracketCycle F a) (conjugacyBracketCycle F b) := by
        simpa using conjugacyBracketPowersCommute F a b 1 1
      exact (h.zpow_left _).zpow_right _)

lemma products (F : orderCycleTemplateSlots m ≃ Fin n) :
    (conjugacyRotationSubgroup F : Set (Perm (Fin n))) = Set.range (word F) := by
  ext q
  constructor
  · rintro ⟨d,rfl⟩
    refine ⟨fun b => ((d.toAdd b.1 b.2).val : ℤ), ?_⟩
    exact (show word F _ = _ by unfold word; simp only [zpow_natCast]).trans
      (conjugacyRotationProductOfCycles F d.toAdd).symm
  · rintro ⟨e,rfl⟩
    change word F e ∈ conjugacyRotationSubgroup F
    rw [conjugacyRotationSubgroupGeneratedByCycles, word]
    apply Subgroup.noncommProd_mem
    intro b _
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self b)) _

theorem certificate (p : Perm (Fin n)) (F : orderCycleTemplateSlots m ≃ Fin n)
    (hf : orderCycleTemplateRead F = p) (distinct : ∀ i, m i ≤ 1) :
    (centralizer {p} : Set (Perm (Fin n))) = Set.range (word F) ∧
    (∀ a b : centralizer {p}, Commute a b) ∧
    Nat.card (centralizer {p}) = (∏ b : ConjugacyBrackets m, (b.1.val+1)) ∧
    (conjugatesOf p).ncard = n ! / (∏ b : ConjugacyBrackets m, (b.1.val+1)) ∧
    ((∀ i, m i ≠ 0 → Odd (i.val+1)) → centralizer {p} ≤ alternatingGroup (Fin n)) := by
  have eq : centralizer {p} = conjugacyRotationSubgroup F := by
    rw [← hf]
    exact conjugacyDistinctLengthsNoShuffles F distinct
  have size : Nat.card (centralizer {p}) = ∏ b : ConjugacyBrackets m, (b.1.val+1) := by
    rw [eq, conjugacyCycleLengthProduct]
    exact (conjugacyRotationAndShuffleCardinalities F).1
  refine ⟨?_, ?_, size, ?_, ?_⟩
  · rw [eq, products]
  · rw [eq]
    exact conjugacyRotationSubgroupAbelian F
  · rw [← Subgroup.index_centralizer_eq_ncard, Subgroup.index_eq_card_div, size, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro odd
    rw [eq, conjugacyRotationSubgroupGeneratedByCycles, closure_le]
    rintro _ ⟨b,rfl⟩
    exact mem_alternatingGroup.mpr
      (conjugacyOddBracketCycleSign F b (odd b.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt b.2.isLt))))

end Arche.Lessons.Astra.PermutationsConjugacy2.Distinct
