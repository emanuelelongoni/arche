import Arche.Lessons.Astra.PermutationsClassSplitting1.Shared

namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Count

open Arche.Lessons.CertFour.PermSmall.Shared
open Shared Equiv Equiv.Perm

theorem parity (m : Multiset ℕ) : Even (m.sum + m.card) ↔ Even (m.filter Even).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons]
    split <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Nat.even_iff] at * <;> omega

lemma odd_type {n : ℕ} {m : Multiset ℕ} (h : DistinctOdd n m) : Even (m.sum + m.card) := by
  have empty : m.filter Even = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    obtain ⟨hm,he⟩ := Multiset.mem_filter.mp ha
    exact Nat.not_even_iff_odd.mpr (h.1 a hm) he
  rw [parity,empty]
  simp

/-- All the even types represented in the group. -/
noncomputable def types (n : ℕ) : Finset (Multiset ℕ) :=
  Finset.univ.image (typeA : A n → Multiset ℕ)

lemma mem_types (n : ℕ) (m : Multiset ℕ) : m ∈ types n ↔
    (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + m.card) := by
  rw [types,Finset.mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact type_even x
  · rintro ⟨h,ev⟩
    obtain ⟨g,rfl⟩ := (exists_with_cycleType_iff (Fin n)).mpr (by simpa using h)
    exact ⟨⟨g,mem_alternatingGroup.mpr (by rw [sign_of_cycleType,ev.neg_one_pow])⟩,
      Finset.mem_univ _,rfl⟩

lemma even_card (n : ℕ) : (types n).card = e n := by
  rw [← Set.ncard_coe_finset]
  change _ = {m : Multiset ℕ | (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + m.card)}.ncard
  exact congrArg Set.ncard (Set.ext (mem_types n))

lemma split_card (n : ℕ) : ((types n).filter (DistinctOdd n)).card = d n := by
  rw [← Set.ncard_coe_finset]
  change _ = {m : Multiset ℕ | (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ DistinctOdd n m}.ncard
  apply congrArg Set.ncard
  ext m
  rw [Finset.mem_coe, Finset.mem_filter, mem_types]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,odd_type h.2⟩,h.2⟩⟩

theorem general (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (ConjClasses (alternatingGroup (Fin n))) = e n + d n := by
  have table := tableA hn (types n).toList (Finset.nodup_toList _)
    (fun m h => (mem_types n m).mp (Finset.mem_toList.mp h))
    (fun m h1 h2 h3 => Finset.mem_toList.mpr ((mem_types n m).mpr ⟨⟨h1,h2⟩,h3⟩))
  have rows (m : Multiset ℕ) :
      (rowsA n m).length = 1 + if DistinctOdd n m then 1 else 0 := by
    rw [rowsA]
    split <;> rfl
  rw [table.card,List.length_flatMap,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  simp_rw [rows]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole,
    Nat.cast_id,even_card,split_card]

end Arche.Lessons.Astra.PermutationsClassSplitting1.Count
