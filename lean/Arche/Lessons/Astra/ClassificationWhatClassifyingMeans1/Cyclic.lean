import Mathlib

namespace Arche.Lessons.Astra.ClassificationWhatClassifyingMeans1.Cyclic
open Subgroup

variable {G H : Type*} [Group G] [Group H]

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev Z := Multiplicative ℤ

def Examples : Prop :=
  (∀ n : ℕ, 0 < n → IsCyclic (C n) ∧ Nat.card (C n) = n) ∧
  (IsCyclic Z ∧ Infinite Z) ∧
  (Nat.card (C 4) = 4 ∧ Nat.card (C 2 × C 2) = 4 ∧
    ¬ Nonempty (C 4 ≃* (C 2 × C 2)))

private lemma size (n : ℕ) : Nat.card (C n) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

private lemma examples : Examples := by
  refine ⟨fun n _ => ⟨inferInstance,size n⟩,⟨inferInstance,inferInstance⟩,
    size 4,by rw [Nat.card_prod,size],?_⟩
  rintro ⟨e⟩
  let a : C 4 := Multiplicative.ofAdd 1
  have kill : ∀ y : C 2 × C 2, y ^ 2 = 1 := by decide
  have h := kill (e a)
  rw [← map_pow, ← map_one e, e.injective.eq_iff] at h
  have d := orderOf_dvd_of_pow_eq_one h
  rw [show orderOf a = 4 from (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 4)] at d
  exact (by decide : ¬ (4:ℕ) ∣ 2) d

private lemma onto (g : G) (hg : zpowers g = ⊤) : ∀ x : G, ∃ k : ℤ, g ^ k = x :=
  fun x => mem_zpowers_iff.mp (hg.symm ▸ mem_top x)

private lemma byGen (g : G) (h : H) (hg : zpowers g = ⊤) (hh : zpowers h = ⊤)
    (card : Nat.card G = Nat.card H) :
    ∃ e : G ≃* H, ∀ k : ℤ, e (g ^ k) = h ^ k := by
  have same := (orderOf_eq_card_of_zpowers_eq_top hg).trans
    (card.trans (orderOf_eq_card_of_zpowers_eq_top hh).symm)
  have iffPow (k l : ℤ) : g ^ k = g ^ l ↔ h ^ k = h ^ l := by
    rw [← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, same,
      orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]
  choose rep hr using onto g hg
  let f (x : G) := h ^ rep x
  have rule (k : ℤ) : f (g ^ k) = h ^ k := (iffPow _ _).mp (hr _)
  have inj : Function.Injective f := by
    intro x y e
    exact (hr x).symm.trans (((iffPow _ _).mpr e).trans (hr y))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨k,rfl⟩ := onto h hh y
    exact ⟨_,rule k⟩
  have mul (x y : G) : f (x*y) = f x * f y := by
    obtain ⟨k,rfl⟩ := onto g hg x
    obtain ⟨l,rfl⟩ := onto g hg y
    rw [← zpow_add, rule, rule, rule, zpow_add]
  exact ⟨{ Equiv.ofBijective f ⟨inj,sur⟩ with map_mul' := mul },rule⟩

private def epsilon (g : G) : Z →* G where
  toFun k := g ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' a b := zpow_add _ a.toAdd b.toAdd

private lemma epsSur {A : Type*} [Group A] (a : A) (ha : zpowers a = ⊤) :
      Function.Surjective (epsilon a) := by
    intro x
    obtain ⟨k,hk⟩ := onto a ha x
    exact ⟨Multiplicative.ofAdd k,hk⟩
private lemma epsKer {A : Type*} [Group A] (a : A) (ha : zpowers a = ⊤) (k : Z) :
      k ∈ (epsilon a).ker ↔ (Nat.card A : ℤ) ∣ k.toAdd := by
    rw [← orderOf_eq_card_of_zpowers_eq_top ha, orderOf_dvd_iff_zpow_eq_one]
    rfl
private lemma byQuotient (g : G) (h : H) (hg : zpowers g = ⊤) (hh : zpowers h = ⊤)
    (card : Nat.card G = Nat.card H) : Nonempty (G ≃* H) := by
  have eq : (epsilon g).ker = (epsilon h).ker := by
    ext k
    rw [epsKer g hg,epsKer h hh,card]
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective _ (epsSur g hg)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (epsSur h hh)))⟩

def Claim (G H : Type*) [Group G] [Group H] : Prop :=
  (Nonempty (G ≃* H) → Nat.card G = Nat.card H) ∧
  (IsCyclic G → IsCyclic H → Nat.card G = Nat.card H → Nonempty (G ≃* H)) ∧
  Examples

theorem generator (G H : Type*) [Group G] [Group H] : Claim G H := by
  refine ⟨fun ⟨e⟩ => Nat.card_congr e.toEquiv,?_,examples⟩
  intro a b card
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp a
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp b
  obtain ⟨e,_⟩ := byGen g h hg hh card
  exact ⟨e⟩

theorem quotient (G H : Type*) [Group G] [Group H] : Claim G H := by
  refine ⟨fun ⟨e⟩ => Nat.card_congr e.toEquiv,?_,examples⟩
  intro a b card
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp a
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp b
  exact byQuotient g h hg hh card

end Arche.Lessons.Astra.ClassificationWhatClassifyingMeans1.Cyclic

