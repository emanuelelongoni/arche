import Arche.Developments.SylowOrderPqHowManyGroups.Claim01
import Arche.Developments.SylowOrderPqHowManyGroups.Check02

namespace Arche.Developments.SylowOrderPqHowManyGroups.Check03

open Subgroup

/-- If a finite group has only one subgroup of prime order `p`, it has `p - 1` elements of
order `p`. -/
lemma elements_of_unique {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Subgroup G)
    (hP : Nat.card P = p) (h : ∀ K : Subgroup G, Nat.card K = p → K = P) :
    Nat.card {g : G // orderOf g = p} = p - 1 := by
  have hs : {g : G | orderOf g = p} = (P : Set G) \ {1} := by
    ext g
    constructor
    · intro hg
      have h1 : zpowers g = P := h _ (by rw [Nat.card_zpowers]; exact hg)
      refine ⟨h1 ▸ mem_zpowers g, ?_⟩
      rintro rfl
      exact hp.one_lt.ne' (by simpa using hg.symm)
    · rintro ⟨hg, h1⟩
      have hd := orderOf_dvd_natCard (⟨g, hg⟩ : P)
      rw [hP, orderOf_mk] at hd
      exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h2 => h1 (orderOf_eq_one_iff.mp h2))
  change Nat.card {g : G | orderOf g = p} = _
  rw [hs, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem P.one_mem, ← Nat.card_coe_set_eq]
  exact congrArg (· - 1) hP

instance fact_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Every group with `39` elements that is not abelian has `13` subgroups of order `3` and `26`
elements of order `3`, one subgroup of order `13` and `12` elements of order `13`, one subgroup of
order `39` and no element of order `39`. And there is such a group. -/
theorem certificate :
    (∀ (G : Type*) [Group G], Nat.card G = 39 → (∃ a b : G, a * b ≠ b * a) →
      (Nat.card {H : Subgroup G // Nat.card H = 3} = 13 ∧ Nat.card {g : G // orderOf g = 3} = 26) ∧
      (Nat.card {H : Subgroup G // Nat.card H = 13} = 1 ∧ Nat.card {g : G // orderOf g = 13} = 12) ∧
      (Nat.card {H : Subgroup G // Nat.card H = 39} = 1 ∧ Nat.card {g : G // orderOf g = 39} = 0)) ∧
    ∃ (G : Type) (_ : Group G), Nat.card G = 39 ∧ ∃ a b : G, a * b ≠ b * a := by
  constructor
  · intro G _ hG hab
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hnc : ¬ IsCyclic G := by
      rintro h
      obtain ⟨a, b, hab⟩ := hab
      exact hab (IsCyclic.commGroup.mul_comm a b)
    obtain ⟨⟨a, b, s, ha, hb, hs⟩, h⟩ :=
      Claim01.certificate (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) hG hnc
    obtain ⟨hu, bij, -⟩ := h a b s ha hb hs
    have n3 : Nat.card {H : Subgroup G // Nat.card H = 3} = 13 := by
      have := Nat.card_congr (bij.equiv _)
      rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod] at this
      exact this.symm
    have ca : Nat.card (zpowers a) = 13 := by rw [Nat.card_zpowers, ha]
    have n13 : Nat.card {H : Subgroup G // Nat.card H = 13} = 1 :=
      Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun H K => Subtype.ext ((hu _ H.2).trans (hu _ K.2).symm)⟩, ⟨⟨_, ca⟩⟩⟩
    have n39 : Nat.card {H : Subgroup G // Nat.card H = 39} = 1 := by
      have top (H : Subgroup G) (hH : Nat.card H = 39) : H = ⊤ :=
        eq_top_of_card_eq H (hH.trans hG.symm)
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun H K => Subtype.ext ((top _ H.2).trans (top _ K.2).symm)⟩,
          ⟨⟨⊤, card_top.trans hG⟩⟩⟩
    have e13 : Nat.card {g : G // orderOf g = 13} = 12 :=
      elements_of_unique (by norm_num) _ ca hu
    have none39 (g : G) : orderOf g ≠ 39 := fun h =>
      hnc (isCyclic_of_orderOf_eq_card g (h.trans hG.symm))
    have e39 : Nat.card {g : G // orderOf g = 39} = 0 := by
      have : IsEmpty {g : G // orderOf g = 39} := ⟨fun g => none39 _ g.2⟩
      exact Nat.card_of_isEmpty
    refine ⟨⟨n3, ?_⟩, ⟨n13, e13⟩, ⟨n39, e39⟩⟩
    -- the orders `1`, `3`, `13`, `39` use up the `39` elements
    classical
    have : Fintype G := Fintype.ofFinite G
    have sum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
      (f := orderOf) (t := ({1, 3, 13, 39} : Finset ℕ)) (by
        intro g _
        have hd := orderOf_dvd_natCard g
        rw [hG] at hd
        have h1 : Nat.divisors 39 = {1, 3, 13, 39} := by decide
        have h2 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
        rwa [h1] at h2)
    have conv (n : ℕ) : (Finset.univ.filter fun g : G => orderOf g = n).card =
        Nat.card {g : G // orderOf g = n} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e1 : Nat.card {g : G // orderOf g = 1} = 1 := by simp [orderOf_eq_one_iff]
    simp only [conv, Finset.card_univ] at sum
    rw [← Nat.card_eq_fintype_card, hG, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, e1, e13,
      e39] at sum
    omega
  · refine ⟨Check02.aff 13 3, inferInstance, ?_,
      Check02.not_comm_aff 13 3 3 (by decide) (by decide)⟩
    rw [Check02.card_aff, Nat.card_eq_fintype_card]
    decide

end Arche.Developments.SylowOrderPqHowManyGroups.Check03
