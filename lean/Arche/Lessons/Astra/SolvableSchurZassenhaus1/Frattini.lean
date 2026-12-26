import Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals
import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Frattini

open Subgroup
open scoped SemidirectProduct
universe u

variable {G : Type u} [Group G] [Finite G]

private theorem order_suffices {N : Subgroup G} (co : (Nat.card N).Coprime N.index)
    (L : Subgroup G) (H : Subgroup L) (size : Nat.card H = N.index) :
    ∃ B, N.IsComplement' B := by
  refine ⟨H.map L.subtype, isComplement'_of_coprime ?_ ?_⟩
  · rw [card_subtype, size, N.card_mul_index]
  · rwa [card_subtype, size]

private theorem split {n : ℕ} (size : Nat.card G = n) (N : Subgroup G) [N.Normal]
    (co : (Nat.card N).Coprime N.index) : ∃ H, N.IsComplement' H := by
  revert G
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro G _ _ rfl N _ co
    by_cases base : N = ⊥
    · subst N
      exact ⟨⊤, isComplement'_bot_top⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd (N.one_lt_card_iff_ne_bot.mpr base).ne'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := N)
    let S := P.toSubgroup.map N.subtype
    let L := normalizer (S : Set G)
    have factor : L ⊔ N = ⊤ := P.normalizer_sup_eq_top
    by_cases whole : L = ⊤
    · -- The Sylow subgroup is normal. Divide by its characteristic centre.
      have : S.Normal := normalizer_eq_top_iff.mp whole
      have : Nontrivial S := by
        rw [S.nontrivial_iff_ne_bot, ← S.one_lt_card_iff_ne_bot, show Nat.card S = _ from card_subtype N P.toSubgroup]
        exact P.toSubgroup.one_lt_card_iff_ne_bot.mpr (P.ne_bot_of_dvd_card dvd)
      let Z := (center S).map S.subtype
      have zle : Z ≤ N := (map_subtype_le _).trans (map_subtype_le _)
      have zsize : 1 < Nat.card Z := by
        rw [show Nat.card Z = _ from card_subtype S (center S)]
        exact (center S).one_lt_card_iff_ne_bot.mpr (P.isPGroup.map N.subtype).bot_lt_center.ne'
      let π := QuotientGroup.mk' Z
      have surj := QuotientGroup.mk'_surjective Z
      have small : Nat.card (G ⧸ Z) < Nat.card G := by
        rw [← index_eq_card, ← Z.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) zsize
      have idx : (N.map π).index = N.index :=
        N.index_map_eq surj (by rw [QuotientGroup.ker_mk']; exact zle)
      have hall : (Nat.card (N.map π)).Coprime (N.map π).index := by
        rw [idx]
        exact co.coprime_dvd_left (N.card_map_dvd π)
      have : (N.map π).Normal := Subgroup.Normal.map inferInstance π surj
      obtain ⟨B,hB⟩ := ih _ small rfl (N.map π) hall
      let K := B.comap π
      have lift : (Z.subgroupOf K).index = N.index := by
        change Z.relIndex K = _
        have ker : (⊥ : Subgroup (G ⧸ Z)).comap π = Z :=
          (MonoidHom.comap_bot π).trans (QuotientGroup.ker_mk' Z)
        rw [← ker, relIndex_comap, show K.map π = B from map_comap_eq_self_of_surjective surj B,
          relIndex_bot_left, ← hB.symm.index_eq_card, idx]
      have hZ : (Nat.card (Z.subgroupOf K)).Coprime (Z.subgroupOf K).index := by
        rw [lift]
        exact co.coprime_dvd_left ((card_comap_dvd_of_injective Z K.subtype
          K.subtype_injective).trans (card_dvd_of_le zle))
      obtain ⟨H,hH⟩ := (Transversals.certificate (Z.subgroupOf K) hZ).1
      exact order_suffices co K H (hH.symm.index_eq_card.symm.trans lift)
    · -- Frattini's factorisation gives the same index inside a proper normalizer.
      have small : Nat.card L < Nat.card G := by
        have h := card_lt_of_lt (lt_top_iff_ne_top.mpr whole)
        rwa [Subgroup.card_top] at h
      have idx : (N.subgroupOf L).index = N.index := by
        change N.relIndex L = _
        rw [← relIndex_sup_right, factor, relIndex_top_right]
      have hall : (Nat.card (N.subgroupOf L)).Coprime (N.subgroupOf L).index := by
        rw [idx]
        exact co.coprime_dvd_left (card_comap_dvd_of_injective N L.subtype L.subtype_injective)
      obtain ⟨H,hH⟩ := ih _ small rfl (N.subgroupOf L) hall
      exact order_suffices co L H (hH.symm.index_eq_card.symm.trans idx)

/-- The action in the semidirect product is conjugation, and the isomorphism
from the complement to the quotient sends each element to its coset. -/
theorem certificate (N : Subgroup G) [N.Normal] (co : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, N.IsComplement' H ∧
      Nonempty (N ⋊[N.normalizerMonoidHom.comp (inclusion
        (show H ≤ normalizer (N : Set G) by rw [N.normalizer_eq_top]; exact le_top))] H ≃* G) ∧
      ∃ e : H ≃* G ⧸ N, ∀ h : H, e h = QuotientGroup.mk' N (h : G) := by
  obtain ⟨H,h⟩ := split rfl N co
  exact ⟨H,h,⟨SemidirectProduct.mulEquivSubgroup h⟩, h.symm.QuotientMulEquiv.symm, fun _ => rfl⟩

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Frattini
