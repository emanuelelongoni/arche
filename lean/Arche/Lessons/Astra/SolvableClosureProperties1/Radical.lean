import Arche.Lessons.Astra.SolvableClosureProperties1.Components
namespace Arche.Lessons.Astra.SolvableClosureProperties1.Radical
open Subgroup
variable {G : Type*} [Group G]

def Greatest (R : Subgroup G) : Prop :=
  R.Normal ∧ Group.IsSolvable R ∧
    ∀ S : Subgroup G, S.Normal → Group.IsSolvable S → S ≤ R

theorem certificate (G : Type*) [Group G] [Finite G] :
    ∃ R : Subgroup G, Greatest R ∧ (∀ S, Greatest S → S = R) ∧
      R.Characteristic ∧ (∀ [R.Normal], ∀ S : Subgroup (G ⧸ R),
        S.Normal → Group.IsSolvable S → S = ⊥) := by
  let s := {R : Subgroup G | R.Normal ∧ Group.IsSolvable R}
  obtain ⟨R,⟨rn,rs⟩,largest⟩ := Set.exists_max_image s (fun H => Nat.card H)
    (Set.toFinite _) ⟨⊥,inferInstance,inferInstance⟩
  let π := QuotientGroup.mk' R
  have all (S : Subgroup G) (sn : S.Normal) (ss : Group.IsSolvable S) : S ≤ R := by
    have sol := (Components.hk S R ss rs).1
    have eq := Subgroup.eq_of_le_of_card_ge (show R ≤ S ⊔ R from le_sup_right)
      (largest _ ⟨inferInstance,sol⟩)
    exact le_sup_left.trans_eq eq.symm
  refine ⟨R,⟨rn,rs,all⟩,fun S hs =>
    le_antisymm (all S hs.1 hs.2.1) (hs.2.2 R rn rs),?_,?_⟩
  · refine characteristic_iff_map_le.mpr fun e => all _ (rn.map _ e.surjective) ?_
    exact Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective R)
  · intro _ S sn ss
    let T := S.comap π
    have h : R ≤ T := by
      intro x hx
      change π x ∈ S
      rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact S.one_mem
    let f : T →* S := (π.comp T.subtype).codRestrict S (fun x => x.property)
    have sol : Group.IsSolvable T := by
      apply Group.isSolvable_of_ker_le_range (inclusion h) f
      intro x hx
      have e : π x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      exact ⟨⟨x.val,(QuotientGroup.eq_one_iff _).mp e⟩,rfl⟩
    have sub := all T (sn.comap π) sol
    have e : T.map π = S := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective R) S
    exact e.symm.trans ((T.map_eq_bot_iff).mpr (sub.trans_eq (QuotientGroup.ker_mk' R).symm))
end Arche.Lessons.Astra.SolvableClosureProperties1.Radical
