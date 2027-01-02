import Mathlib

namespace Arche.Lessons.Astra.SeriesSubnormalSeries1.Unique

open Subgroup

section
variable {G : Type*} [Group G] [Finite G] {H L : Subgroup G}

private lemma only [H.Normal] (cop : (Nat.card H).Coprime H.index)
    (K : Subgroup G) (eq : Nat.card K = Nat.card H) : K = H := by
  let q := QuotientGroup.mk' H
  have d₁ : Nat.card (K.map q) ∣ Nat.card H := (K.card_map_dvd q).trans eq.dvd
  have d₂ : Nat.card (K.map q) ∣ H.index := by
    rw [index_eq_card]
    exact (K.map q).card_subgroup_dvd_card
  have small := Nat.eq_one_of_dvd_coprimes cop d₁ d₂
  have le := K.map_eq_bot_iff.mp ((card_le_one_iff_eq_bot (K.map q)).mp small.le)
  unfold q at le
  rw [QuotientGroup.ker_mk'] at le
  exact eq_of_le_of_card_ge le eq.ge

private lemma characteristic [H.Normal] (cop : (Nat.card H).Coprime H.index) : H.Characteristic :=
  characteristic_iff_map_eq.mpr fun e => only cop _ (card_map_of_injective e.injective)

private lemma climb (cop : (Nat.card H).Coprime H.index) (sub : L.IsSubnormal)
    (le : H ≤ L) (norm : (H.subgroupOf L).Normal) : H.Normal := by
  induction sub with
  | top =>
    exact ⟨fun x hx y => (normal_subgroupOf_iff le).mp norm x y hx (mem_top y)⟩
  | step L M lm _ nl ih =>
    have rel : (Nat.card (H.subgroupOf L)).Coprime (H.subgroupOf L).index := by
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
      exact cop.coprime_dvd_right (relIndex_dvd_index_of_le le)
    have charL := characteristic rel
    apply ih (le.trans lm)
    apply (normal_subgroupOf_iff (le.trans lm)).mpr
    intro x y hx hy
    let e := subgroupOfEquivOfLe lm
    let a : MulAut L := (e.symm.trans (MulAut.conjNormal (H := L.subgroupOf M) (⟨y, hy⟩ : M))).trans e
    have mem : a ⟨x, le hx⟩ ∈ (H.subgroupOf L).map a.toMonoidHom :=
      ⟨⟨x, le hx⟩, hx, rfl⟩
    rw [characteristic_iff_map_eq.mp charL a] at mem
    exact mem

theorem certificate (G : Type*) [Group G] [Finite G] :
    (∀ H : Subgroup G, H.IsSubnormal → (Nat.card H).Coprime H.index →
      H.Normal ∧ H.Characteristic ∧ ∀ K : Subgroup G, Nat.card K = Nat.card H → K = H) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∀ P : Sylow p G, (P : Subgroup G).IsSubnormal →
      (P : Subgroup G).Normal) := by
  have main (H : Subgroup G) (sub : H.IsSubnormal) (cop : (Nat.card H).Coprime H.index) :
      H.Normal ∧ H.Characteristic ∧ ∀ K : Subgroup G, Nat.card K = Nat.card H → K = H := by
    have nn := climb cop sub le_rfl (by rw [subgroupOf_self]; infer_instance)
    exact ⟨nn, characteristic cop, only cop⟩
  exact ⟨main, fun _ _ P sub => (main P sub P.card_coprime_index).1⟩


end
end Arche.Lessons.Astra.SeriesSubnormalSeries1.Unique
