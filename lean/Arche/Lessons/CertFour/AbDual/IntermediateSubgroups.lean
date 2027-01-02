import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.IntermediateSubgroups
open Shared

/-- The converse of Lagrange's theorem for finite abelian groups (`grp.abelian.converse-of-lagrange`):
split off an element of prime order and induct in the quotient. -/
theorem converse_of_lagrange (n : ℕ) : ∀ (Q : Type*) [CommGroup Q] [Finite Q], Nat.card Q = n →
    ∀ d : ℕ, d ∣ n → ∃ S : Subgroup Q, Nat.card S = d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ _ hQ d hd
    by_cases hd1 : d = 1
    · exact ⟨⊥, by rw [hd1, Subgroup.card_bot]⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have := Fact.mk hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) p (hQ ▸ hpd.trans hd)
    let N := Subgroup.zpowers x
    have hN : Nat.card N = p := by rw [Nat.card_zpowers, hx]
    have h1 : Nat.card (Q ⧸ N) * p = n := by
      rw [← hN, ← hQ, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
    have hpos : 0 < Nat.card (Q ⧸ N) := Nat.card_pos
    have hlt : Nat.card (Q ⧸ N) < n := by
      rw [← h1]
      exact lt_mul_of_one_lt_right hpos hp.one_lt
    obtain ⟨e, rfl⟩ := hpd
    have he : e ∣ Nat.card (Q ⧸ N) := by
      rw [← h1, mul_comm p e] at hd
      exact Nat.dvd_of_mul_dvd_mul_right hp.pos hd
    obtain ⟨S, hS⟩ := ih _ hlt (Q ⧸ N) rfl e he
    refine ⟨S.comap (QuotientGroup.mk' N), ?_⟩
    have h2 := Subgroup.relIndex_ker (K := S.comap (QuotientGroup.mk' N)) (QuotientGroup.mk' N)
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective N), hS] at h2
    have h3 : N ≤ S.comap (QuotientGroup.mk' N) := by
      intro y hy
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]
      exact one_mem S
    have h4 := Subgroup.relIndex_mul_card N (S.comap (QuotientGroup.mk' N))
    rw [inf_eq_left.2 h3] at h4
    rw [← h4, h2, hN, mul_comm]

/-- Source: `grp.abelian.intermediate-subgroups.proof-converse-in-the-quotient`. -/
theorem intermediateSubgroups (G : Type*) [CommGroup G] [Finite G] (H K : Subgroup G)
    (hHK : H ≤ K) :
    H.relIndex K = Nat.card K / Nat.card H ∧
      ∀ d : ℕ, 0 < d → d ∣ H.relIndex K →
        ∃ L : Subgroup G, H ≤ L ∧ L ≤ K ∧ H.relIndex L = d := by
  refine ⟨?_, fun d _ hd => ?_⟩
  · have h := Subgroup.relIndex_mul_card H K
    rw [inf_eq_left.2 hHK] at h
    rw [← h, Nat.mul_div_cancel _ Nat.card_pos]
  · -- a subgroup `Q` of order `d` in `K / H`
    let N : Subgroup K := H.subgroupOf K
    have hcard : Nat.card (K ⧸ N) = H.relIndex K := (Subgroup.index_eq_card N).symm
    obtain ⟨Q, hQ⟩ := converse_of_lagrange _ (K ⧸ N) hcard d hd
    -- its preimage in `K`
    let M : Subgroup K := Q.comap (QuotientGroup.mk' N)
    refine ⟨M.map K.subtype, ?_, ?_, ?_⟩
    · intro h hh
      refine ⟨⟨h, hHK hh⟩, ?_, rfl⟩
      change QuotientGroup.mk' N ⟨h, hHK hh⟩ ∈ Q
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hh)]
      exact one_mem Q
    · rintro _ ⟨k, -, rfl⟩
      exact k.2
    · rw [← Subgroup.relIndex_comap]
      have h2 := Subgroup.relIndex_ker (K := M) (QuotientGroup.mk' N)
      rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective N), hQ] at h2
      exact h2

end Arche.Lessons.CertFour.AbDual.IntermediateSubgroups
