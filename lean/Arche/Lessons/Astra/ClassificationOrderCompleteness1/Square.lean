import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Square
open Subgroup Equiv.Perm

abbrev S := Equiv.Perm (Fin 4)
abbrev A := alternatingGroup (Fin 4)

lemma card : Nat.card A = 12 := alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)

lemma squares (M : Subgroup S) (h : Nat.card M = 12) (x : S) : x^2 ∈ M := by
  have idx : M.index = 2 := by
    rw [index_eq_card_div,h,Nat.card_perm,Nat.card_fin]
    rfl
  have := M.normal_of_index_eq_two idx
  have eq : Nat.card (S ⧸ M) = 2 := idx
  have p : QuotientGroup.mk' M x ^ Nat.card (S ⧸ M) = 1 := pow_card_eq_one'
  rw [eq,← map_pow] at p
  exact (QuotientGroup.eq_one_iff _).mp p

lemma three (M : Subgroup S) (h : Nat.card M = 12) (x : S) (hx : x.IsThreeCycle) :
    x ∈ M ⊓ A := by
  have e : x ^ 3 = 1 := hx.orderOf ▸ pow_orderOf_eq_one x
  have sq : (x^2)^2 = x := by
    rw [← pow_mul,show 2*2 = 3+1 by rfl,pow_succ,e,one_mul]
  exact ⟨sq ▸ squares M h (x^2),hx.mem_alternatingGroup⟩

def cycles := Finset.univ.filter fun x : S => x.supportFinset.card = 3

set_option maxHeartbeats 2000000 in
lemma eight : cycles.card = 8 ∧ (1 : S) ∉ cycles := by decide +kernel

theorem unique (M : Subgroup S) (h : Nat.card M = 12) : M = A := by
  have low : 9 ≤ Nat.card ↥(M ⊓ A : Subgroup S) := by
    classical
    have le : insert (1 : S) cycles ⊆ (↑(M ⊓ A : Subgroup S) : Set S).toFinset := by
      intro x hx
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl|hc
      · exact one_mem _
      · exact three M h x (card_supportFinset_eq_three_iff.mp (Finset.mem_filter.mp hc).2)
    have bound := Finset.card_le_card le
    rw [Finset.card_insert_of_notMem eight.2,eight.1,← Set.ncard_eq_toFinset_card'] at bound
    exact bound
  have dv : Nat.card ↥(M ⊓ A : Subgroup S) ∣ Nat.card A := card_dvd_of_le inf_le_right
  rw [card] at dv
  have high := Nat.le_of_dvd (by decide : 0 < 12) dv
  have eq : Nat.card ↥(M ⊓ A : Subgroup S) = 12 := by
    generalize Nat.card ↥(M ⊓ A : Subgroup S) = k at *
    interval_cases k <;> first | rfl | exact absurd dv (by decide)
  have l : M ⊓ A = M := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h,eq])
  exact l.symm.trans (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [card,eq]))

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Square
