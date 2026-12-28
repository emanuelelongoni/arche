import Arche.Developments.HundredBoxes.Claim3

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsAverageNumberOfCyclesHundredBoxes1.Cutoff
open Equiv Finset Arche.Developments.HundredBoxes.Claim3

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Generalize Claim3.noLong. Distinct forbidden lengths cannot coexist since each exceeds n/2. -/
lemma total (n m : ℕ) (hX : Fintype.card X = n) (half : n ≤ 2*m) :
    (#{s : Perm X | ∀ C ∈ cycles s, #C ≤ m} : ℚ) =
      n.factorial * (1 - ∑ j ∈ Icc (m+1) n, 1 / (j : ℚ)) := by
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Perm X)))
    (fun s => ∀ C ∈ cycles s, #C ≤ m)
  rw [card_univ, Fintype.card_perm, hX] at split
  have bad : ({s : Perm X | ¬ ∀ C ∈ cycles s, #C ≤ m} : Finset (Perm X)) =
      (Icc (m + 1) n).biUnion fun k => {s : Perm X | ∃ x, #(cyc s x) = k} := by
    ext s
    simp only [cycles, mem_filter, mem_univ, true_and, mem_image, forall_exists_index,
      forall_apply_eq_imp_iff, not_forall, not_le, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, ⟨hx, hX ▸ card_le_univ _⟩, x, rfl⟩
    · rintro ⟨k, ⟨h, _⟩, x, rfl⟩
      exact ⟨x, h⟩
  have disj : ((Icc (m + 1) n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k => ({s : Perm X | ∃ x, #(cyc s x) = k} : Finset (Perm X)) := by
    intro k hk l hl hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨x, hx⟩ := (mem_filter.1 h1).2
    obtain ⟨y, hy⟩ := (mem_filter.1 h2).2
    have hk := mem_Icc.1 (mem_coe.1 hk)
    have hl := mem_Icc.1 (mem_coe.1 hl)
    have := (cyc_eq_iff _ _ _).2 (same s (x := x) (y := y) (by omega))
    exact hne (by rw [← hx, ← hy, this])
  have count : (#{s : Perm X | ¬ ∀ C ∈ cycles s, #C ≤ m} : ℚ) =
      n.factorial * (∑ j ∈ Icc (m+1) n, 1 / (j : ℚ)) := by
    rw [bad, card_biUnion disj, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_Icc.1 hk
    have h := long (X := X) k (by omega) (by omega) (by omega)
    rw [hX] at h
    have hk0 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    rw [← h]
    push_cast
    field_simp
  have split' := congrArg (Nat.cast (R := ℚ)) split
  push_cast at split'
  rw [count] at split'
  linear_combination split'

theorem certificate (n k : ℕ) (hX : Fintype.card X = n) (hn : 1 ≤ n)
    (half : n ≤ 2*k) (hk : k ≤ n) :
    (#{s : Perm X | ∀ C ∈ cycles s, #C ≤ k} : ℚ) =
      n.factorial * (1 - ∑ j ∈ Icc (k+1) n, 1 / (j : ℚ)) ∧
    ∀ x : X, (#{s : Perm X | #(cyc s x) ≤ k} : ℚ) / Fintype.card (Perm X) = k / (n : ℚ) := by
  refine ⟨total n k hX half, ?_⟩
  intro x
  have h : ({s : Perm X | #(cyc s x) ≤ k} : Finset (Perm X)) =
      (Icc 1 k).biUnion fun j => {s : Perm X | #(cyc s x) = j} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    exact ⟨fun u => ⟨_, ⟨cyc_pos s x, u⟩, rfl⟩, fun ⟨j, hj, e⟩ => e ▸ hj.2⟩
  rw [h, card_biUnion]
  · rw [sum_congr rfl fun j hj => uniform x (mem_Icc.1 hj).1
        ((mem_Icc.1 hj).2.trans (by omega)), sum_const, Nat.card_Icc, smul_eq_mul,
        Nat.add_sub_cancel, Fintype.card_perm, hX]
    have he := Nat.mul_factorial_pred (show n ≠ 0 by omega)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show k * (n-1).factorial * n = k * n.factorial by rw [← he]; ring)
  · intro j _ l _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro s h1 h2
    exact ne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)

end Arche.Lessons.Astra.ClaimsDevGrpPermutationsAverageNumberOfCyclesHundredBoxes1.Cutoff
