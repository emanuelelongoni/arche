import Mathlib

namespace Arche.Lessons.Astra.NilpotentGrpNilpotent1.Primes
open Subgroup

theorem certificate {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card G) : p ∣ Nat.card (G ⧸ frattini G) := by
  let := Fact.mk hp
  by_contra h
  let P : Sylow p (frattini G) := Classical.arbitrary _
  have hi : ¬ p ∣ (P.toSubgroup.map (frattini G).subtype).index := by
    rw [index_map_subtype]
    exact hp.not_dvd_mul P.not_dvd_index h
  let Q := (P.isPGroup.map (frattini G).subtype).toSylow hi
  have := frattini_nilpotent (G := G)
  have := P.characteristic_of_normal inferInstance
  have : Q.toSubgroup.Normal := by
    change (P.toSubgroup.map (frattini G).subtype).Normal
    infer_instance
  obtain ⟨H,hH⟩ := exists_right_complement'_of_coprime Q.card_coprime_index
  have hs : H ⊔ frattini G = ⊤ :=
    top_unique (hH.symm.sup_eq_top.ge.trans (sup_le_sup_left (map_subtype_le P.toSubgroup) H))
  have he := hH.disjoint.eq_bot
  rw [frattini_nongenerating hs, inf_top_eq] at he
  exact Q.ne_bot_of_dvd_card hd he

end Arche.Lessons.Astra.NilpotentGrpNilpotent1.Primes
