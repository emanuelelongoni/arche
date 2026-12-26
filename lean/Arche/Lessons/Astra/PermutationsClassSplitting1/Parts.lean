import Arche.Lessons.Astra.PermutationsClassSplitting1.Shared


namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Parts

open Equiv Equiv.Perm Equiv.Perm.OnCycleFactors
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Permutations.ClassSplitting
variable {n : ℕ}

def good (p : Multiset ℕ) := (∀ a ∈ p, Odd a) ∧ p.Nodup

def fill (n : ℕ) (m : Multiset ℕ) := m + Multiset.replicate (n - m.sum) 1

lemma criterion {m : Multiset ℕ} (hm : ∀ a ∈ m, 2 ≤ a) :
    good (fill n m) ↔ DistinctOdd n m := by
  unfold good fill DistinctOdd
  rw [Multiset.nodup_add]
  constructor
  · rintro ⟨o,nd,nd',_⟩
    have h := Multiset.nodup_iff_count_le_one.mp nd' 1
    rw [Multiset.count_replicate_self] at h
    exact ⟨fun a ha => o a (Multiset.mem_add.mpr (.inl ha)),by omega,nd⟩
  rintro ⟨o,h,nd⟩
  refine ⟨?_,nd,?_,?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with e|e
    · exact o a e
    rw [Multiset.eq_of_mem_replicate e]
    decide
  · apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [Multiset.count_replicate]
    split <;> omega
  · apply Multiset.disjoint_left.mpr
    intro a ha e
    have := hm a ha
    rw [Multiset.eq_of_mem_replicate e] at this
    contradiction

lemma full (x : Perm (Fin n)) : x.partition.parts = fill n x.cycleType := by
  rw [parts_partition,Fintype.card_fin,fill,sum_cycleType]

abbrev Types (n : ℕ) := {m : Multiset ℕ // m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a}

def pad (m : Types n) : Nat.Partition n where
  parts := fill n m.val
  parts_pos := by
    intro a ha
    rcases Multiset.mem_add.mp ha with h|h
    · exact lt_of_lt_of_le (by decide : 0 < 2) (m.property.2 a h)
    rw [Multiset.eq_of_mem_replicate h]
    decide
  parts_sum := by
    simp [fill, Nat.add_sub_of_le m.property.1]

def trim (p : Nat.Partition n) : Types n :=
  ⟨p.parts.filter (fun a => 2 ≤ a), by
     obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le (fun a => 2 ≤ a) p.parts)
     have h := p.parts_sum
     rw [ht,Multiset.sum_add] at h
     omega,
   fun _ h => (Multiset.mem_filter.mp h).2⟩

lemma left (m : Types n) : trim (pad m) = m := by
  apply Subtype.ext
  change (fill n m.val).filter (fun a => 2 ≤ a) = m.val
  rw [fill,Multiset.filter_add,Multiset.filter_eq_self.mpr m.property.2,Multiset.filter_eq_nil.mpr,add_zero]
  intro a ha
  rw [Multiset.eq_of_mem_replicate ha]
  decide

def partitions (n : ℕ) : Types n ≃ Nat.Partition n where
  toFun := pad
  invFun := trim
  left_inv := left
  right_inv p := by
    apply Nat.Partition.ext
    apply Arche.Lessons.Permutations.OrderAndCycleType.orderCycleTypePartsFromWeightAndNonones
    · exact fun _ h => (pad (trim p)).parts_pos h
    · exact fun _ h => p.parts_pos h
    · exact (pad (trim p)).parts_sum.trans p.parts_sum.symm
    · exact congrArg Subtype.val (left (trim p))

end Arche.Lessons.Astra.PermutationsClassSplitting1.Parts
