import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Average

open Shared Finset

noncomputable section
open scoped Classical

variable {n : ℕ}

/-- An indicator, used only at positions j of the suffix beginning at i. -/
def least (r : Row n) (i j : Fin n) : ℚ :=
  if ∀ k ∈ Ici i, r j ≤ r k then 1 else 0

lemma oneLeast (r : Row n) (i : Fin n) : ∑ j ∈ Ici i, least r i j = 1 := by
  obtain ⟨m,hm,hmin⟩ := exists_min_image (Ici i) r ⟨i,mem_Ici.mpr le_rfl⟩
  rw [sum_eq_single_of_mem m hm]
  · exact ite_eq_left hmin
  intro j hj ne
  exact ite_eq_right fun h => ne (r.injective (le_antisymm (h m hm) (hmin j hj)))

lemma atStart (r : Row n) (i : Fin n) :
    least r i i = if Ends r i then 1 else 0 := by
  have eq : (∀ k ∈ Ici i, r i ≤ r k) ↔ Ends r i := by
    constructor
    · exact fun h k hk => lt_of_le_of_ne (h k (mem_Ici.mpr hk.le)) (r.injective.ne hk.ne)
    · intro h k hk
      rcases (mem_Ici.mp hk).eq_or_lt with he|hlt
      · rw [he]
      · exact (h k hlt).le
  simp only [least,eq]

/-- Swap i with j. The suffix stays the same set of positions. -/
lemma uniform (i j : Fin n) (hj : j ∈ Ici i) :
    ∑ r : Row n, least r i j = ∑ r : Row n, least r i i := by
  let s := Equiv.swap i j
  have keep (k : Fin n) (hk : k ∈ Ici i) : s k ∈ Ici i := by
    unfold s
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | exact hj | exact hk | exact mem_Ici.mpr le_rfl
  rw [← Equiv.sum_comp (Equiv.mulRight s) (fun r : Row n => least r i i)]
  apply sum_congr rfl
  intro r _
  have eq : (∀ k ∈ Ici i, r j ≤ r k) ↔ (∀ k ∈ Ici i, r (s i) ≤ r (s k)) := by
    rw [show s i = j from Equiv.swap_apply_left i j]
    refine ⟨fun h k hk => h _ (keep k hk),fun h k hk => ?_⟩
    simpa only [s,Equiv.swap_apply_self] using h _ (keep k hk)
  change least r i j = least (r * s) i i
  simp only [least,Equiv.Perm.mul_apply,eq]
  split
  · symm; exact ite_eq_left (by assumption)
  · symm; exact ite_eq_right (by assumption)

lemma perPosition (i : Fin n) :
    (∑ r : Row n, least r i i) / Fintype.card (Row n) = (↑(n - i.val) : ℚ)⁻¹ := by
  have h : (∑ j ∈ Ici i, ∑ r : Row n, least r i j) = (Fintype.card (Row n) : ℚ) := by
    rw [sum_comm]
    simp [oneLeast]
  rw [sum_congr rfl (fun j hj => uniform i j hj),sum_const,Fin.card_Ici,nsmul_eq_mul] at h
  have hn : (↑(n-i.val) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt i.isLt).ne'
  have hc : (Fintype.card (Row n) : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hc,← h,inv_mul_cancel_left₀ hn]

lemma count (r : Row n) : (turns r : ℚ) = ∑ i, least r i i := by
  simp_rw [atStart]
  rw [sum_boole]
  rfl

/-- Each plan lists all rows once. Each position ends a turn with
probability the reciprocal of the number of positions still to read. -/
theorem certificate (p : Plan n) :
    (∑ a : Row n, (turns (rows p a) : ℚ)) / Fintype.card (Row n) = harmonic n := by
  rw [Equiv.sum_comp (rows p) (fun r : Row n => (turns r : ℚ))]
  simp_rw [count]
  rw [sum_comm,Finset.sum_div]
  simp_rw [perPosition]
  rw [← Equiv.sum_comp Fin.revPerm,harmonic,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fin.revPerm_apply,Fin.val_rev,show n - (n - (i.val+1)) = i.val+1 by omega]

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Average
