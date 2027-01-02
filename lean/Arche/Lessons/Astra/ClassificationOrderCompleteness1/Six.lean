import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Shared
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Outside
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Central

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Six

open Arche.Lessons.Products.SemidirectOrderTwelve Subgroup

theorem completeness {G : Type*} [Group G] (hG : Nat.card G = 12) : Listed G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases Action.certificate hG with ⟨_,hn⟩|⟨_,_,_,ha,_⟩
  swap
  · exact .inr (.inr (.inr (.inr ha)))
  obtain ⟨N⟩ := Sylow.nonempty (p := 3) (G := G)
  have := hn N
  obtain ⟨c,hc⟩ := Central.six hG N.toSubgroup (Count.card3 hG N)
  rcases Outside.cases hG hc with ab|⟨b,hb,inv⟩|⟨b,hb,inv⟩
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    by_cases cyc : IsCyclic P
    · exact .inl (((Shared.cyclicRow hG N P cyc).2.resolve_right fun h => h.1 ab).2)
    · exact .inr (.inl (((Shared.kleinRow hG N P cyc).2.resolve_right fun h => h.1 ab).2))
  · obtain ⟨f,_⟩ := (Dihedral.recognise (by decide : 3 ≤ 6) hG hc hb inv).2
    exact .inr (.inr (.inl ⟨f⟩))
  · obtain ⟨P,hP⟩ := Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared.memSome
      (p := 2) (k := 2) (g := b) hb
    have cyc : IsCyclic P := by
      apply P.toSubgroup.isCyclic_iff_exists_zpowers_eq.mpr
      exact ⟨b,Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hP)
        (by rw [Count.card2 hG P,Nat.card_zpowers,hb])⟩
    have nc : ¬ IsMulCommutative G := by
      intro ab
      rw [isMulCommutative_iff.mp ab b c,mul_inv_cancel_right] at inv
      have d := orderOf_dvd_of_pow_eq_one
        (show c^2 = 1 by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr inv)
      rw [hc] at d
      exact (by decide : ¬ 6 ∣ 2) d
    have dic := ((Shared.cyclicRow hG N P cyc).2.resolve_left fun h => nc h.1).2
    exact .inr (.inr (.inr (.inl dic)))

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Six
