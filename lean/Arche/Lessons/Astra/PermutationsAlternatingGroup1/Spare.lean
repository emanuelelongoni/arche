import Mathlib

namespace Arche.Lessons.Astra.PermutationsAlternatingGroup1.Spare
open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma align {a b c d e f : α} (h : [a,b,c].Nodup) (k : [d,e,f].Nodup) :
    ∃ σ : Perm α, σ a = d ∧ σ b = e ∧ σ c = f := by
  simp at h k
  let π := swap a d
  have pa : π a = d := swap_apply_left _ _
  let τ := swap (π b) e * π
  have ta : τ a = d := by
    change swap (π b) e (π a) = _
    rw [swap_apply_of_ne_of_ne (π.injective.ne h.1.1) (by rw [pa]; exact k.1.1),pa]
  have tb : τ b = e := swap_apply_left _ _
  refine ⟨swap (τ c) f * τ, ?_, ?_, swap_apply_left _ _⟩
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (τ.injective.ne h.1.2) (by rw [ta]; exact k.1.2),ta]
  · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (τ.injective.ne h.2) (by rw [tb]; exact k.2),tb]

private lemma relabel {x y : Perm α} (hx : x.IsThreeCycle) (hy : y.IsThreeCycle) :
    ∃ σ : Perm α, σ * x * σ⁻¹ = y := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < x.supportFinset.card by rw [hx.card_supportFinset]; decide)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < y.supportFinset.card by rw [hy.card_supportFinset]; decide)
  obtain ⟨σ,p,q,r⟩ := align (hx.nodup_iff_mem_supportFinset.mpr ha)
    (hy.nodup_iff_mem_supportFinset.mpr hb)
  refine ⟨σ, ?_⟩
  conv_lhs => arg 1; arg 2; rw [hx.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha]
  rw [← mul_assoc, mul_swap_eq_swap_mul σ, mul_assoc _ σ, mul_swap_eq_swap_mul σ,
    mul_assoc, mul_inv_cancel_right, p,q,r]
  exact (hy.eq_swap_mul_swap_iff_mem_supportFinset.mpr hb).symm

theorem parity (h : 5 ≤ Fintype.card α) (x y : Perm α) (hx : x.IsThreeCycle) (hy : y.IsThreeCycle) :
    ∃ g : Perm α, sign g = 1 ∧ g * x * g⁻¹ = y := by
  obtain ⟨σ,eq⟩ := relabel hx hy
  rcases Int.units_eq_one_or (sign σ) with even|odd
  · exact ⟨σ,even,eq⟩
  have room : 1 < x.supportFinsetᶜ.card := by rw [Finset.card_compl, hx.card_supportFinset]; omega
  obtain ⟨d,hd,e,he,de⟩ := Finset.one_lt_card.mp room
  have away : Equiv.Perm.Disjoint (swap d e) x := by
    rw [disjoint_iff_disjoint_supportFinset, supportFinset_swap de,
      Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨Finset.mem_compl.mp hd, Finset.mem_compl.mp he⟩
  refine ⟨σ * swap d e, by rw [map_mul, odd, sign_swap de, Int.units_mul_self],?_⟩
  rw [mul_assoc σ (swap d e), away.commute.eq, ← mul_assoc, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right,eq]

end Arche.Lessons.Astra.PermutationsAlternatingGroup1.Spare
