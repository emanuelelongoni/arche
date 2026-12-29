import Arche.Lessons.Astra.PermutationsGrpPermutations2.Shared

/-! Read consecutive letters on a cycle factor of x. The supports of distinct
factors are disjoint, and the length of a factor is the size of its support. -/

noncomputable section
namespace Arche.Lessons.Astra.PermutationsGrpPermutations2.Factors

open Equiv Equiv.Perm Subgroup Arche.Lessons.PermutationGroups.Jordan
open Shared
variable {α : Type*} [Fintype α] [DecidableEq α]


variable {x p q : Perm α} {a b : α}

lemma points (hp : p ∈ x.cycleFactorsFinset) (ha : a ∈ p.supportFinset)
    {i j : ℕ} (hi : i < p.supportFinset.card) (hj : j < p.supportFinset.card)
    (ne : i ≠ j) : (x ^ i) a ≠ (x ^ j) a :=
  ((isCycleOn_supportFinset_of_mem_cycleFactorsFinset hp).injOn_pow_apply ha).ne hi hj ne

lemma segment (hp : p ∈ x.cycleFactorsFinset) (ha : a ∈ p.supportFinset)
    (h : 4 ≤ p.supportFinset.card) : [a,x a,x (x a),x (x (x a))].Nodup := by
  have n (i j : ℕ) (l : i < 4) (m : j < 4) (k : i ≠ j) :=
    points hp ha (l.trans_le h) (m.trans_le h) k
  have d : [(x ^ 0) a,(x ^ 1) a,(x ^ 2) a,(x ^ 3) a].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,not_false_eq_true]
    repeat' first | constructor | apply n <;> decide
  simpa only [pow_succ',pow_zero,mul_one,Perm.one_apply,Perm.mul_apply] using d

lemma apart (hp : p ∈ x.cycleFactorsFinset) (hq : q ∈ x.cycleFactorsFinset)
    (ne : p ≠ q) (ha : a ∈ p.supportFinset) (hb : b ∈ q.supportFinset) : a ≠ b := by
  have d := (x.cycleFactorsFinset_pairwise_disjoint hp hq ne).disjoint_supportFinset
  rintro rfl
  exact Finset.disjoint_left.mp d ha hb

lemma successor (hp : p ∈ x.cycleFactorsFinset) (ha : a ∈ p.supportFinset) :
    x a ∈ p.supportFinset := (mem_cycleFactorsFinset_supportFinset hp a).mpr ha

lemma moved (hp : p ∈ x.cycleFactorsFinset) (ha : a ∈ p.supportFinset) : a ≠ x a :=
  (mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hp ha)).symm

lemma back (hp : p ∈ x.cycleFactorsFinset) (ha : a ∈ p.supportFinset)
    (h : p.supportFinset.card = 2) : x (x a) = a := by
  have e := (isCycleOn_supportFinset_of_mem_cycleFactorsFinset hp).pow_card_apply ha
  rwa [h,pow_two,Perm.mul_apply] at e

lemma all_pairs (h : ∀ p ∈ x.cycleFactorsFinset, p.supportFinset.card = 2) : x ^ 2 = 1 := by
  ext a
  rw [pow_two,Perm.mul_apply,Perm.one_apply]
  by_cases ha : x a = a
  · rw [ha,ha]
  obtain ⟨p,hp,hap⟩ := mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp
    (mem_supportFinset_iff.mpr ha)
  exact back hp hap (h _ hp)

lemma even_number (even : sign x = 1)
    (h : ∀ p ∈ x.cycleFactorsFinset, p.supportFinset.card = 2) :
    Even x.cycleFactorsFinset.card := by
  have type : x.cycleType = Multiset.replicate x.cycleType.card 2 := by
    apply Multiset.eq_replicate_of_mem
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (show k ∈ x.cycleFactorsFinset.val.map
      (Finset.card ∘ supportFinset) from hk)
    exact h p hp
  have n : x.cycleType.card = x.cycleFactorsFinset.card := by
    rw [cycleType_def,Multiset.card_map]; rfl
  have s : x.cycleType.sum = x.cycleFactorsFinset.card * 2 := by
    rw [type,Multiset.sum_replicate,n,smul_eq_mul]
  rw [sign_of_cycleType,s,n,neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1),
    Nat.even_iff] at even
  rw [Nat.even_iff]
  omega

variable {N : Subgroup (alternatingGroup α)}

lemma case3 (hx : x ∈ imageOf N) (hp : p ∈ x.cycleFactorsFinset) (len : p.supportFinset.card = 3)
    (other : ∀ q ∈ x.cycleFactorsFinset, q ≠ p → q.supportFinset.card = 2) :
    Found N := by
  have rest : (x * p⁻¹) ^ 2 = 1 := by
    apply all_pairs
    rw [cycleFactorsFinset_mul_inv_mem_eq_sdiff hp]
    intro q hq
    obtain ⟨hm,ne⟩ := Finset.mem_sdiff.mp hq
    exact other q hm (by simpa using ne)
  have e : x ^ 2 = p * p := by
    have eq := (disjoint_mul_inv_of_mem_cycleFactorsFinset hp).commute.mul_pow 2
    rwa [inv_mul_cancel_right,rest,one_mul,pow_two p] at eq
  have m := (imageOf N).pow_mem hx 2
  rw [e] at m
  exact ⟨_,m,(card_supportFinset_eq_three_iff.mp len).isThreeCycle_sq⟩

end Arche.Lessons.Astra.PermutationsGrpPermutations2.Factors
