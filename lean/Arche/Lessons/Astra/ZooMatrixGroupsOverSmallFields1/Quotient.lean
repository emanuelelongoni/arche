import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Special
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.CertFour.PermSmall.A4NoSix

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Quotient

open Special Arche.Lessons.Linear
open scoped MatrixGroups

lemma image_card {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (H : Subgroup X)
    (h : f.ker ≤ H) : Nat.card f.ker * Nat.card (H.map f) = Nat.card H := by
  have hc := Subgroup.card_ker_mul_card_range (f.comp H.subtype)
  have he : (f.comp H.subtype).range = H.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hk : (f.comp H.subtype).ker = f.ker.subgroupOf H := rfl
  rwa [he,hk,Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at hc

theorem no_twelve (H : Subgroup G) : Nat.card H ≠ 12 := by
  intro hh
  let := Fintype.ofFinite H
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := H) (p := 2) (by rw [← Nat.card_eq_fintype_card,hh]; decide)
  rw [← Subgroup.orderOf_coe] at hx
  have hi := (InvolutionsAndQuaternionsInSL2.orderTwoOdd (by decide : (2:F) ≠ 0) x.val).mp hx
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hq : q.ker = Subgroup.center G := QuotientGroup.ker_mk' _
  have hk : q.ker ≤ H := by
    rw [hq]
    intro g hg
    rcases (SylowOfSL2.memCentreIff _).mp hg with rfl|rfl
    · exact H.one_mem
    · rw [← hi]
      exact x.property
  have hc := image_card q H hk
  have h2 : Nat.card q.ker = 2 := by
    rw [hq]
    have he : (Subgroup.center G : Set G) = {1,-1} :=
      Set.ext fun g ↦ SylowOfSL2.memCentreIff g
    change (Subgroup.center G : Set G).ncard = 2
    rw [he,Set.ncard_pair ne.symm]
  rw [h2,hh] at hc
  obtain ⟨e⟩ := (Arche.Lessons.CertFour.LinIwasawa.SmallFields.three
    (F := F) (by simp [F])).2.2.2
  apply Arche.Lessons.CertFour.PermSmall.A4NoSix.bySquares.2.1
    ((H.map q).map e.toMonoidHom)
  rw [Subgroup.card_map_of_injective e.injective]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Quotient
