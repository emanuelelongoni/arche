import Arche.Developments.DoubleCosetsCount.Check01
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.SylowSylowSubgroups1.Transpositions

open Equiv
open scoped Pointwise

abbrev S3 := Perm (Fin 3)
def s : S3 := swap 0 1
def a : S3 := swap 0 2
abbrev H : Subgroup S3 := Subgroup.zpowers s
abbrev K : Subgroup S3 := Subgroup.zpowers a
abbrev J : Subgroup S3 := H ⊔ K

def PElement {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ orderOf g = p ^ k

private theorem s_order : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
private theorem a_order : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
private theorem product_order : orderOf (s * a) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

private theorem card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem s_mem : s ∈ J :=
  (show H ≤ J from le_sup_left) (Subgroup.mem_zpowers s)
private theorem a_mem : a ∈ J :=
  (show K ≤ J from le_sup_right) (Subgroup.mem_zpowers a)
private theorem product_mem : s * a ∈ J := J.mul_mem s_mem a_mem

theorem generated_is_top : J = ⊤ := by
  have hd2 := J.orderOf_dvd_natCard s_mem
  have hd3 := J.orderOf_dvd_natCard product_mem
  rw [s_order] at hd2
  rw [product_order] at hd3
  have hd6 : 6 ∣ Nat.card J :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hd2 hd3
  apply J.eq_top_of_card_eq
  apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card J)
  rwa [card_S3]

theorem no_two_group : ¬ IsPGroup 2 J := by
  intro hp
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hne : (⟨s * a, product_mem⟩ : J) ≠ 1 := by
    intro he
    have hc : s * a = 1 := congrArg Subtype.val he
    exact (by decide : s * a ≠ 1) hc
  have hd := hp.dvd_orderOf hne
  rw [← Subgroup.orderOf_coe, product_order] at hd
  norm_num at hd

def productFinset : Finset S3 := {1, s, a, (finRotate 3)⁻¹}

theorem pointwise_product :
    s * a = (finRotate 3)⁻¹ ∧
    (H : Set S3) * (K : Set S3) = (productFinset : Set S3) ∧
    ((H : Set S3) * (K : Set S3)).ncard = 4 ∧
    (∀ L : Subgroup S3, (L : Set S3) ≠ (H : Set S3) * (K : Set S3)) ∧
    a * s * a⁻¹ ∉ H := by
  have C := Arche.Developments.DoubleCosetsCount.Check01.image_one
  have hH : ∀ x : S3, x ∈ Arche.Developments.DoubleCosetsCount.Check01.H ↔ x ∈ H :=
    Arche.Developments.DoubleCosetsCount.Check01.subgroups_identified.1
  have hK : ∀ x : S3, x ∈ Arche.Developments.DoubleCosetsCount.Check01.K ↔ x ∈ K :=
    Arche.Developments.DoubleCosetsCount.Check01.subgroups_identified.2
  have he : (H : Set S3) * (K : Set S3) = (productFinset : Set S3) := by
    ext x
    change x ∈ (H : Set S3) * (K : Set S3) ↔ x ∈ productFinset
    rw [Set.mem_mul]
    change Arche.Developments.DoubleCosetsCount.Check01.D 1 = productFinset ∧ _ at C
    rw [← C.1, Arche.Developments.DoubleCosetsCount.Check01.D, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨(y, z), Finset.mem_product.mpr ⟨(hH y).mpr hy, (hK z).mpr hz⟩, by simp⟩
    · rintro ⟨⟨y, z⟩, h, rfl⟩
      obtain ⟨hy, hz⟩ := Finset.mem_product.mp h
      exact ⟨y, (hH y).mp hy, z, (hK z).mp hz, by simp⟩
  have hc : ((H : Set S3) * (K : Set S3)).ncard = 4 := by
    rw [he, Set.ncard_coe_finset]
    decide
  refine ⟨by decide, he, hc, ?_, ?_⟩
  · intro L hl
    have hd := Subgroup.card_subgroup_dvd_card L
    change (L : Set S3).ncard ∣ Nat.card S3 at hd
    rw [hl, hc, card_S3] at hd
    norm_num at hd
  · intro hw
    have hm := (hH _).mpr hw
    exact (by decide : a * s * a⁻¹ ∉ Arche.Developments.DoubleCosetsCount.Check01.H) hm

private theorem small_prime_power (n p : ℕ) (hn : 0 < n) (hlt : n < 6)
    (hp : p.Prime) (hd : p ∣ n) : ∃ k : ℕ, n = p ^ k := by
  have hpl := hp.two_le
  have hpn := Nat.le_of_dvd hn hd
  interval_cases n <;> interval_cases p <;> norm_num at * <;>
    first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem no_smaller {G : Type*} [Group G] [Finite G] (hc : Nat.card G < 6)
    (p : ℕ) (hp : p.Prime) (L : Subgroup G) (g : G) (hg : PElement p g) :
    IsPGroup p (L ⊔ Subgroup.zpowers g : Subgroup G) := by
  obtain ⟨k, hk, he⟩ := hg
  have hd : p ∣ Nat.card G :=
    (dvd_pow_self p (by omega : k ≠ 0)).trans (he ▸ orderOf_dvd_natCard g)
  obtain ⟨d, hd⟩ := small_prime_power _ p Nat.card_pos hc hp hd
  exact (IsPGroup.of_card hd).to_subgroup _

theorem abelian_case {G : Type*} [CommGroup G] [Finite G] (p : ℕ)
    (L : Subgroup G) (hL : IsPGroup p L) (g : G) (hg : PElement p g) :
    IsPGroup p (L ⊔ Subgroup.zpowers g : Subgroup G) := by
  obtain ⟨k, _, hk⟩ := hg
  have hg' : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card ((Nat.card_zpowers g).trans hk)
  exact hL.to_sup_of_normal_left hg'

universe u

theorem witness :
    Nat.card S3 = 6 ∧ orderOf s = 2 ∧ orderOf a = 2 ∧ orderOf (s * a) = 3 ∧
    s * a ≠ a * s ∧ IsPGroup 2 H ∧ PElement 2 a ∧
    s ∈ J ∧ s * a ∈ J ∧ J = ⊤ ∧ ¬ IsPGroup 2 J ∧
    (s * a = (finRotate 3)⁻¹ ∧
      (H : Set S3) * (K : Set S3) = (productFinset : Set S3) ∧
      ((H : Set S3) * (K : Set S3)).ncard = 4 ∧
      (∀ L : Subgroup S3, (L : Set S3) ≠ (H : Set S3) * (K : Set S3)) ∧
      a * s * a⁻¹ ∉ H) ∧
    (∀ {G : Type u} [Group G] [Finite G], Nat.card G < 6 →
      ∀ p : ℕ, p.Prime → ∀ (L : Subgroup G), IsPGroup p L → ∀ g : G, PElement p g →
        IsPGroup p (L ⊔ Subgroup.zpowers g : Subgroup G)) ∧
    (∀ {G : Type u} [CommGroup G] [Finite G], ∀ (p : ℕ) (L : Subgroup G),
      IsPGroup p L → ∀ g : G, PElement p g →
        IsPGroup p (L ⊔ Subgroup.zpowers g : Subgroup G)) := by
  have hH : IsPGroup 2 H := IsPGroup.of_card (n := 1) ((Nat.card_zpowers s).trans s_order)
  exact ⟨card_S3, s_order, a_order, product_order, by decide, hH, ⟨1, le_rfl, a_order⟩,
    s_mem, product_mem, generated_is_top, no_two_group, pointwise_product,
    fun h p hp L _ g hg => no_smaller h p hp L g hg, fun p L => abelian_case p L⟩

end Arche.Lessons.Astra.SylowSylowSubgroups1.Transpositions
