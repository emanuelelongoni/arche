import Arche.Lessons.Counting.Signs

namespace Arche.Lessons.Next.N7Moves.Subsets
open Finset Arche.Lessons.Counting

variable {ι : Type*} [DecidableEq ι] {G : Type*} [AddCommGroup G]

/-- The cited statement on even and odd subsets, as a sum of signs: only the empty set has a
sum of signs that is not `0`. -/
lemma signs (s : Finset ι) : (∑ D ∈ s.powerset, (-1 : ℤ) ^ #D) = if s = ∅ then 1 else 0 := by
  split_ifs with h
  · simp [h]
  have a := (Signs.switch s (card_pos.mpr (ne_empty_iff_nonempty.mp h))).2.2
  rw [← a, Signs.alt, sum_powerset]
  refine sum_congr rfl fun k _ => ?_
  simpa [nsmul_eq_mul, mul_comm] using sum_powersetCard k s (fun j => (-1 : ℤ) ^ j)

/-- The sets between `C` and `A` are the sets `C ∪ D` with `D ⊆ A \ C`. -/
lemma between {C A : Finset ι} (h : C ⊆ A) (φ : Finset ι → ℤ) :
    ∑ B ∈ A.powerset with C ⊆ B, φ B = ∑ D ∈ (A \ C).powerset, φ (C ∪ D) := by
  symm
  refine sum_bij' (fun D _ => C ∪ D) (fun B _ => B \ C) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D hD
    have := (mem_powerset.mp hD).trans sdiff_subset
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h this), subset_union_left⟩
  · intro B hB
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hB).1) subset_rfl)
  · intro D hD
    have d : Disjoint C D := disjoint_of_subset_right (mem_powerset.mp hD) disjoint_sdiff
    exact union_sdiff_cancel_left d
  · intro B hB
    exact union_sdiff_of_subset (mem_filter.mp hB).2

/-- Step 1. Both sums of signs over the sets between `C` and `A` are `1` if `C = A` and `0`
otherwise. -/
lemma step1 {C A : Finset ι} (h : C ⊆ A) :
    (∑ B ∈ A.powerset with C ⊆ B, (-1 : ℤ) ^ (#A - #B)) = (if C = A then 1 else 0) ∧
    (∑ B ∈ A.powerset with C ⊆ B, (-1 : ℤ) ^ (#B - #C)) = if C = A then 1 else 0 := by
  have e : (A \ C = ∅) ↔ C = A := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun k => h.antisymm k, fun k => k ▸ subset_rfl⟩
  have card (D) (hD : D ∈ (A \ C).powerset) : #(C ∪ D) = #C + #D :=
    card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.mp hD) disjoint_sdiff)
  have cA : #(A \ C) + #C = #A := card_sdiff_add_card_eq_card h
  rw [between h, between h]
  constructor
  · -- the sign is `(-1)^(|A \ C| - |D|)`, which is `(-1)^|A \ C|` times `(-1)^|D|`
    have t : ∀ D ∈ (A \ C).powerset,
        (-1 : ℤ) ^ (#A - #(C ∪ D)) = (-1) ^ #(A \ C) * (-1) ^ #D := by
      intro D hD
      have l := card_le_card (mem_powerset.mp hD)
      rw [card D hD, show #A - (#C + #D) = #(A \ C) - #D by omega, ← pow_add]
      apply neg_one_pow_congr
      simp only [Nat.even_iff]; omega
    rw [sum_congr rfl t, ← mul_sum, signs]
    simp only [e]
    split_ifs with k
    · simp [k]
    · simp
  · have t : ∀ D ∈ (A \ C).powerset, (-1 : ℤ) ^ (#(C ∪ D) - #C) = (-1) ^ #D := by
      intro D hD
      rw [card D hD, Nat.add_sub_cancel_left]
    rw [sum_congr rfl t, signs]
    simp only [e]

/-- Inserting one sum into the other: `h C` gets the sum of the signs between `C` and `A`. -/
lemma insert_sum (A : Finset ι) (h : Finset ι → G) (u v : Finset ι → Finset ι → ℤ) :
    ∑ B ∈ A.powerset, u A B • ∑ C ∈ B.powerset, v B C • h C =
      ∑ C ∈ A.powerset, (∑ B ∈ A.powerset with C ⊆ B, u A B * v B C) • h C := by
  simp only [smul_sum, sum_smul, smul_smul]
  apply sum_comm'
  intro B C
  simp only [mem_powerset, mem_filter]
  exact ⟨fun k => ⟨k, k.2.trans k.1⟩, fun k => k.1⟩

/-- comb.moves.subsets.proof. -/
theorem subsets (S : Finset ι) (f g : Finset ι → G) :
    (∀ A ⊆ S, f A = ∑ B ∈ A.powerset, g B) ↔
      ∀ A ⊆ S, g A = ∑ B ∈ A.powerset, (-1 : ℤ) ^ (#A - #B) • f B := by
  have only (A : Finset ι) (h : Finset ι → G) :
      ∑ C ∈ A.powerset, (if C = A then (1 : ℤ) else 0) • h C = h A := by
    simp [ite_smul]
  constructor
  · -- Step 2
    intro hf A hA
    have i := insert_sum A g (fun A B => (-1 : ℤ) ^ (#A - #B)) (fun _ _ => 1)
    simp only [one_smul, mul_one] at i
    rw [sum_congr rfl fun B hB => by rw [hf B ((mem_powerset.mp hB).trans hA)], i,
      sum_congr rfl fun C hC => by rw [(step1 (mem_powerset.mp hC)).1], only]
  · -- Step 3
    intro hg A hA
    have i := insert_sum A f (fun _ _ => 1) (fun B C => (-1 : ℤ) ^ (#B - #C))
    simp only [one_smul, one_mul] at i
    rw [sum_congr rfl fun B hB => hg B ((mem_powerset.mp hB).trans hA), i,
      sum_congr rfl fun C hC => by rw [(step1 (mem_powerset.mp hC)).2], only]

/-- The remark of comb.moves.subsets.proof: inclusion and exclusion is a case of the statement.
`g B` counts the `x` for which `B` is exactly the set of the `i` with `x ∉ A i`. -/
theorem inclusionExclusion {X : Type*} [DecidableEq X] (Y : Finset X) (S : Finset ι)
    (A : ι → Finset X) :
    (∀ I ⊆ S, (#{x ∈ Y | ∀ i ∈ S \ I, x ∈ A i} : ℤ) =
      ∑ B ∈ I.powerset, (#{x ∈ Y | {i ∈ S | x ∉ A i} = B} : ℤ)) ∧
    (#{x ∈ Y | ∀ i ∈ S, x ∉ A i} : ℤ) =
      ∑ J ∈ S.powerset, (-1 : ℤ) ^ #J * #{x ∈ Y | ∀ i ∈ J, x ∈ A i} := by
  have hf : ∀ I ⊆ S, (#{x ∈ Y | ∀ i ∈ S \ I, x ∈ A i} : ℤ) =
      ∑ B ∈ I.powerset, (#{x ∈ Y | {i ∈ S | x ∉ A i} = B} : ℤ) := by
    intro I _
    have k := card_eq_sum_card_fiberwise (s := {x ∈ Y | ∀ i ∈ S \ I, x ∈ A i})
      (t := I.powerset) (f := fun x => {i ∈ S | x ∉ A i}) (by
        intro x hx
        have hx := (mem_filter.mp hx).2
        refine mem_powerset.mpr fun i hi => ?_
        by_contra n
        exact (mem_filter.mp hi).2 (hx i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1, n⟩)))
    rw [k]
    push_cast
    refine sum_congr rfl fun B hB => ?_
    congr 2
    rw [filter_filter]
    refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨fun i hi => ?_, h⟩⟩
    by_contra n
    exact (mem_sdiff.mp hi).2 (mem_powerset.mp hB (h ▸ mem_filter.mpr ⟨(mem_sdiff.mp hi).1, n⟩))
  refine ⟨hf, ?_⟩
  have m := (subsets S (fun I => (#{x ∈ Y | ∀ i ∈ S \ I, x ∈ A i} : ℤ))
    (fun B => (#{x ∈ Y | {i ∈ S | x ∉ A i} = B} : ℤ))).mp hf S subset_rfl
  have l : {x ∈ Y | {i ∈ S | x ∉ A i} = S} = {x ∈ Y | ∀ i ∈ S, x ∉ A i} :=
    filter_congr fun x _ => filter_eq_self
  simp only [l] at m
  rw [m]
  refine sum_bij' (fun B _ => S \ B) (fun J _ => S \ J) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun B hB => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hB)
  · exact fun B hB => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hB)
  · intro B hB
    rw [card_sdiff_of_subset (mem_powerset.mp hB), smul_eq_mul]

end Arche.Lessons.Next.N7Moves.Subsets
