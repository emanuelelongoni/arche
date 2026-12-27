import Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Down

open Subgroup Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP

/-- Descend by choosing a maximal subgroup inside the current group, then
view it in the ambient group so that every term of the chain lives there. -/
theorem step {G : Type*} [Group G] [Finite G] {p n : ℕ} [hp : Fact p.Prime]
    (M : Subgroup G) (hM : Nat.card M = p ^ n) (H : Subgroup G) (hlt : H < M) :
    ∃ K : Subgroup G, H ≤ K ∧ K < M ∧ (K.subgroupOf M).Normal ∧ Nat.card K = p ^ (n - 1) := by
  have proper : H.subgroupOf M ≠ ⊤ := fun e => hlt.not_ge (subgroupOf_eq_top.mp e)
  have nontriv : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact proper (Subsingleton.elim _ _)
  obtain ⟨⟨existsMax, _⟩, indexMax, normalMax⟩ :=
    normaliser_of_a_maximal_subgroup (IsPGroup.of_card hM)
  obtain ⟨L, hL, hHL⟩ := existsMax _ proper
  obtain ⟨hn, _⟩ := normalMax L hL
  have back : (L.map M.subtype).subgroupOf M = L :=
    comap_map_eq_self_of_injective M.subtype_injective L
  refine ⟨L.map M.subtype, ?_, ?_, by rwa [back], ?_⟩
  · rw [← map_subgroupOf_eq_of_le hlt.le, map_subtype_le_map_subtype]
    exact hHL
  · exact lt_of_le_of_ne (map_subtype_le L) fun e =>
      hL.1 (back.symm.trans (subgroupOf_eq_top.mpr e.ge))
  · have card := L.card_mul_index
    rw [(indexMax L).mp hL, hM] at card
    rw [card_map_of_injective M.subtype_injective]
    cases n with
    | zero =>
      rw [pow_zero] at hM
      exact False.elim ((not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp hM).1) nontriv)
    | succ k =>
      rw [pow_succ] at card
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos card

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Down
