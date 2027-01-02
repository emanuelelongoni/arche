import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Rank
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups

namespace Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.OddCriterion
open PgroupsOrderPSquared1.Subgroups

theorem criterion {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [hp : Fact p.Prime] (odd : Odd p) (pg : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔ IsCyclic G := by
  constructor
  · rintro ⟨P,hP,hu⟩
    by_contra nc
    obtain ⟨N,_,_,⟨e⟩⟩ := Rank.rank odd pg nc
    let f := N.subtype.comp e.symm.toMonoidHom
    have inj : Function.Injective f := N.subtype_injective.comp e.symm.injective
    have ss : Subsingleton (Subs (C p × C p) p) := by
      constructor
      intro A B
      have eq (D : Subs (C p × C p) p) : D.val.map f = P :=
        hu _ ((Subgroup.card_map_of_injective inj).trans D.property)
      exact Subtype.ext (Subgroup.map_injective inj ((eq A).trans (eq B).symm))
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have le := Finite.card_le_one_iff_subsingleton.mpr ss
    rw [(PgroupsOrderPSquared1.Subgroups.certificate.{0} p hp.out).2.1.2.1] at le
    have := hp.out.pos
    omega
  · intro cyc
    let _ := IsCyclic.commGroup (α := G)
    obtain ⟨n,card⟩ := pg.exists_card_eq
    refine PGroups.AbelianUniqueSubgroupOfOrderP.converse hp.out ?_ card cyc
    have l : 1 < Nat.card G := Finite.one_lt_card
    cases n with
    | zero => rw [card,pow_zero] at l;omega
    | succ => omega

end Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.OddCriterion
