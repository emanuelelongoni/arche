import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.PGroups.CyclicByMaximalSubgroups
import Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP
import Arche.Lessons.PGroups.PCentre
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The minimal normal subgroups of a finite `p`-group

They are the subgroups of order `p` of the centre.
-/

namespace Arche.Lessons.PGroups.MinimalNormalSubgroups

open Subgroup GroupSeries.Defs

/-- Every subgroup of the centre is normal. -/
theorem normal_of_central {G : Type*} [Group G] {M : Subgroup G} (h : M ≤ center G) : M.Normal :=
  ⟨fun m hm g => by rw [mem_center_iff.1 (h hm) g, mul_inv_cancel_right]; exact hm⟩

/-- Statement 1, one direction: a central subgroup of order `p` is minimal normal. -/
theorem minimal_of_central {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {M : Subgroup G}
    (h : M ≤ center G) (hM : Nat.card M = p) : MinimalNormal M := by
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ hp.out.ne_zero)
  refine ⟨normal_of_central h, fun e => ?_, fun K _ hK => ?_⟩
  · rw [e, card_bot] at hM; exact hp.out.one_lt.ne hM
  · -- Lagrange
    have : Nat.card K ∣ p := hM ▸ card_dvd_of_le hK
    rcases hp.out.eq_one_or_self_of_dvd _ this with e | e
    · exact .inl (card_eq_one.1 e)
    · exact .inr (eq_of_le_of_card_ge hK (hM.trans e.symm).le)

/-- A normal subgroup `N ≠ 1` contains a central element of order `p`. -/
theorem exists_central {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) {N : Subgroup G} (hN : N.Normal) (h1 : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ center G ∧ orderOf z = p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨w, hw, hw1⟩ := ((N ⊓ center G).bot_or_exists_ne_one).resolve_left
    (PCentre.normalFixed hn N h1).2.2
  -- a power of `w` has order `p`
  obtain ⟨k, hk⟩ := MaximalSubgroupsHaveIndexP.exists_power hG hw1
  exact ⟨w ^ k, pow_mem hw.1 k, pow_mem hw.2 k, hk⟩

/-- `grp.pgroups.minimal-normal-order-p.proof-central-subgroups-of-order-p`. -/
theorem central_subgroups_of_order_p {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) :
    (∀ M : Subgroup G, MinimalNormal M ↔ M ≤ center G ∧ Nat.card M = p) ∧
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∃ M ≤ N, MinimalNormal M) ∧
    (IsCyclic (center G) → ∃ M : Subgroup G, MinimalNormal M ∧
      (∀ M' : Subgroup G, MinimalNormal M' → M' = M) ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N) := by
  have one (M : Subgroup G) : MinimalNormal M ↔ M ≤ center G ∧ Nat.card M = p := by
    refine ⟨fun ⟨nor, ne, min⟩ => ?_, fun h => minimal_of_central h.1 h.2⟩
    obtain ⟨z, hzM, hzZ, hz⟩ := exists_central hG nor ne
    have le : zpowers z ≤ center G := zpowers_le.2 hzZ
    have e : zpowers z = M := (min _ (normal_of_central le) (zpowers_le.2 hzM)).resolve_left
      fun h => by
        rw [zpowers_eq_bot] at h
        rw [h, orderOf_one] at hz
        exact hp.out.one_lt.ne hz
    exact ⟨e ▸ le, by rw [← e, Nat.card_zpowers, hz]⟩
  have two (N : Subgroup G) (hN : N.Normal) (ne : N ≠ ⊥) : ∃ M ≤ N, MinimalNormal M := by
    obtain ⟨z, hzN, hzZ, hz⟩ := exists_central hG hN ne
    exact ⟨zpowers z, zpowers_le.2 hzN,
      (one _).2 ⟨zpowers_le.2 hzZ, by rw [Nat.card_zpowers, hz]⟩⟩
  refine ⟨one, two, fun cyc => ?_⟩
  -- the centre is not trivial, so it contains a subgroup of order `p`, and only one
  have hZ : Nontrivial (center G) := hG.center_nontrivial
  obtain ⟨M, hMZ, hM⟩ := two (center G) inferInstance (nontrivial_iff_ne_bot _ |>.1 hZ)
  have uniq (M' : Subgroup G) (hM' : MinimalNormal M') : M' = M := by
    obtain ⟨a, b⟩ := (one M).1 hM
    obtain ⟨a', b'⟩ := (one M').1 hM'
    have e : M'.subgroupOf (center G) = M.subgroupOf (center G) := by
      refine CyclicByMaximalSubgroups.unique_of_order ?_
      rw [Nat.card_congr (subgroupOfEquivOfLe a).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe a').toEquiv, b, b']
    rwa [subgroupOf_inj, inf_eq_left.2 a, inf_eq_left.2 a'] at e
  refine ⟨M, hM, uniq, fun N hN ne => ?_⟩
  obtain ⟨M', le, h'⟩ := two N hN ne
  exact uniq M' h' ▸ le

end Arche.Lessons.PGroups.MinimalNormalSubgroups
