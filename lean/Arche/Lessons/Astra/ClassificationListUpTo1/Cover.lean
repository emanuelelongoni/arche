import Arche.Lessons.Astra.ClassificationListUpTo1.Shared

namespace Arche.Lessons.Astra.ClassificationListUpTo1.Cover

open Arche.Drills.Items TwentyEightGroups TwoRunsPSquaredQ Shared

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
lemma cyclic {n : ℕ} (h : Nat.card G = n) (c : IsCyclic G) : Nonempty (G ≃* C n) :=
  ⟨mulEquivOfCyclicCardEq (h.trans (card_C n).symm)⟩

-- A nonidentity element generates a nontrivial subgroup of order dividing p.
lemma prime {p : ℕ} (h : Nat.card G = p) (hp : p.Prime) : Nonempty (G ≃* C p) := by
  have hn : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (h.symm ▸ hp.one_lt)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have hd := orderOf_dvd_natCard g
  rw [h] at hd
  rcases (Nat.dvd_prime hp).mp hd with h1|he
  · exact (hg (orderOf_eq_one_iff.mp h1)).elim
  · exact cyclic h (isCyclic_of_orderOf_eq_card g (he.trans h.symm))

lemma triangle : Nonempty (Equiv.Perm (Fin 3) ≃* DihedralGroup 3) := by
  have h : Nat.card (Equiv.Perm (Fin 3)) = 2*3 := by rw [Nat.card_perm,Nat.card_fin]; decide
  rcases order_two_p Nat.prime_three (by decide) h with hc|he
  · have e := cyclic_comm hc (Equiv.swap 0 1) (Equiv.swap 1 2)
    exfalso; revert e; decide
  · exact he

theorem cover (n : Nat.card G ≤ 15) : ∃ i, Nonempty (G ≃* M i) := by
  have hn : 0 < Nat.card G := Nat.card_pos
  interval_cases h : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨0,cyclic h inferInstance⟩
  · exact ⟨1,prime h (by decide)⟩
  · exact ⟨2,prime h (by decide)⟩
  · rcases order_sq Nat.prime_two h with e|e
    · exact ⟨3,e⟩
    · exact ⟨4,e⟩
  · exact ⟨5,prime h (by decide)⟩
  · rcases order_two_p Nat.prime_three (by decide) h with c|e
    · exact ⟨6,cyclic h c⟩
    · obtain ⟨e⟩ := e
      obtain ⟨s⟩ := triangle
      exact ⟨7,⟨e.trans s.symm⟩⟩
  · exact ⟨8,prime h (by decide)⟩
  · rcases list8 h with e|e|e|e|e
    · exact ⟨9,e⟩
    · exact ⟨10,e⟩
    · exact ⟨11,e⟩
    · exact ⟨12,e⟩
    · exact ⟨13,e⟩
  · rcases order_sq Nat.prime_three h with e|e
    · exact ⟨14,e⟩
    · exact ⟨15,e⟩
  · rcases order_two_p Nat.prime_five (by decide) h with c|e
    · exact ⟨16,cyclic h c⟩
    · exact ⟨17,e⟩
  · exact ⟨18,prime h (by decide)⟩
  · rcases list12 h with e|e|e|e|e
    · exact ⟨19,e⟩
    · exact ⟨20,e⟩
    · exact ⟨22,e⟩
    · exact ⟨23,e⟩
    · exact ⟨21,e⟩
  · exact ⟨24,prime h (by decide)⟩
  · rcases order_two_p (p:=7) (by decide) (by decide) h with c|e
    · exact ⟨25,cyclic h c⟩
    · exact ⟨26,e⟩
  · exact ⟨27,cyclic h (fifteen_cyclic h)⟩

end Arche.Lessons.Astra.ClassificationListUpTo1.Cover
