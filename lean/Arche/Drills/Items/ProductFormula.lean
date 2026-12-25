import Mathlib

/-! Certificates for the fixed drills of `grp.cosets.product-formula`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.ProductFormula

/-- The pairs with product `g` correspond to the elements of `H ∩ K`: from one such pair `(h, k)` the
others are `(hx, x⁻¹k)`. -/
theorem fibre {G : Type*} [Group G] (H K : Subgroup G) (g : G) (hg : g ∈ (H : Set G) * (K : Set G)) :
    Nonempty ((H ⊓ K : Subgroup G) ≃ {p : H × K // (p.1 : G) * p.2 = g}) := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  refine ⟨Equiv.ofBijective (fun x => ⟨(⟨h * x, H.mul_mem hh x.2.1⟩,
    ⟨(x : G)⁻¹ * k, K.mul_mem (K.inv_mem x.2.2) hk⟩), by simp [mul_assoc]⟩) ⟨?_, ?_⟩⟩
  · intro x y e
    have : h * (x : G) = h * y := congrArg (fun p => (p.1.1 : G)) e
    exact Subtype.ext (mul_left_cancel this)
  · rintro ⟨⟨⟨h', hh'⟩, ⟨k', hk'⟩⟩, e⟩
    have e : h' * k' = h * k := e
    have e' : h⁻¹ * h' = k * k'⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    refine ⟨⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', e' ▸ K.mul_mem hk (K.inv_mem hk')⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · simp
    · change (h⁻¹ * h')⁻¹ * k = k'
      rw [e']; simp

/-- `|H| · |K| = |HK| · |H ∩ K|`. -/
theorem product {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card H * Nat.card K =
      Nat.card ((H : Set G) * (K : Set G) : Set G) * Nat.card (H ⊓ K : Subgroup G) := by
  let f : H × K → ((H : Set G) * (K : Set G) : Set G) :=
    fun p => ⟨(p.1 : G) * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩
  have e : ∀ y, {p : H × K // f p = y} ≃ (H ⊓ K : Subgroup G) := fun y =>
    (Equiv.subtypeEquivRight fun p => Subtype.ext_iff).trans (fibre H K y y.2).some.symm
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _)))

/-- A cyclic group with `n` elements has a subgroup with `m` elements for each `m` that divides
`n`. -/
theorem cyclic (n d m : ℕ) (hn : n ≠ 0) (h : n / Nat.gcd n d = m) :
    ∃ H : Subgroup (Multiplicative (ZMod n)), Nat.card H = m := by
  refine ⟨Subgroup.zpowers (Multiplicative.ofAdd ((d : ℕ) : ZMod n)), ?_⟩
  rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hn, h]

/-- `|H ∩ K|` divides `|H|` and `|K|`. -/
theorem meet_dvd {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H ∧ Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card K :=
  ⟨Subgroup.card_dvd_of_le inf_le_left, Subgroup.card_dvd_of_le inf_le_right⟩

/-- Subgroups with 10 and 6 elements have 1 or 2 elements in common, and if 1, then 60 products. -/
theorem one_or_two {G : Type*} [Group G] (H K : Subgroup G) (hH : Nat.card H = 10)
    (hK : Nat.card K = 6) :
    (Nat.card (H ⊓ K : Subgroup G) = 1 ∨ Nat.card (H ⊓ K : Subgroup G) = 2) ∧
    (Nat.card (H ⊓ K : Subgroup G) = 1 →
      Nat.card ((H : Set G) * (K : Set G) : Set G) = 60) := by
  have p := product H K
  obtain ⟨a, b⟩ := meet_dvd H K
  rw [hH] at a p
  rw [hK] at b p
  have d := Nat.dvd_gcd a b
  refine ⟨(Nat.dvd_prime Nat.prime_two).mp d, fun h => ?_⟩
  rw [h] at p
  omega

/-- Subgroups with 10 and 6 elements exist in the cyclic group with 30. -/
theorem ten_and_six : ∃ H K : Subgroup (Multiplicative (ZMod 30)),
    Nat.card (Multiplicative (ZMod 30)) = 30 ∧ Nat.card H = 10 ∧ Nat.card K = 6 := by
  obtain ⟨H, hH⟩ := cyclic 30 3 10 (by decide) (by decide)
  obtain ⟨K, hK⟩ := cyclic 30 5 6 (by decide) (by decide)
  exact ⟨H, K, by simp, hH, hK⟩

/-- `grp.cosets.product-formula/must-meet`: subgroups with 10 and 6 elements in a group with 30 have
exactly 2 elements in common. The number divides 10 and 6, so it is 1 or 2, and 1 would give 60
products. Such subgroups exist in the cyclic group with 30 elements. -/
theorem must_meet :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card G = 30 → Nat.card H = 10 →
      Nat.card K = 6 → Nat.card (H ⊓ K : Subgroup G) = 2) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card H = 10 → Nat.card K = 6 →
      (Nat.card (H ⊓ K : Subgroup G) = 1 ∨ Nat.card (H ⊓ K : Subgroup G) = 2) ∧
      (Nat.card (H ⊓ K : Subgroup G) = 1 →
        Nat.card ((H : Set G) * (K : Set G) : Set G) = 60)) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 30)), Nat.card (Multiplicative (ZMod 30)) = 30 ∧
      Nat.card H = 10 ∧ Nat.card K = 6) := by
  refine ⟨fun G _ H K hG hH hK => ?_, fun G _ H K => one_or_two H K, ten_and_six⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨h | h, s⟩ := one_or_two H K hH hK
  · have le := Finite.card_subtype_le (· ∈ (H : Set G) * (K : Set G))
    have := s h
    change Nat.card ((H : Set G) * (K : Set G) : Set G) ≤ _ at le
    omega
  · exact h

/-- `grp.cosets.product-formula/plain-count`: for subgroups with 6 and 10 elements and 2 in common
there are 60 pairs and 30 products, and each product comes from exactly 2 pairs. Such subgroups
exist in the cyclic group with 30 elements. -/
theorem plain_count :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card H = 6 → Nat.card K = 10 →
      Nat.card (H ⊓ K : Subgroup G) = 2 →
      Nat.card (H × K) = 60 ∧ Nat.card ((H : Set G) * (K : Set G) : Set G) = 30 ∧
      ∀ g ∈ (H : Set G) * (K : Set G), Nat.card {p : H × K // (p.1 : G) * p.2 = g} = 2) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 30)), Nat.card H = 6 ∧ Nat.card K = 10 ∧
      Nat.card (H ⊓ K : Subgroup (Multiplicative (ZMod 30))) = 2) := by
  constructor
  · intro G _ H K hH hK h
    have p := product H K
    rw [hH, hK, h] at p
    refine ⟨by rw [Nat.card_prod, hH, hK], by omega, fun g hg => ?_⟩
    rw [← h]
    exact (Nat.card_congr (fibre H K g hg).some).symm
  · obtain ⟨K, H, hG, hK, hH⟩ := ten_and_six
    exact ⟨H, K, hH, hK, by rw [inf_comm]; exact must_meet.{0, 0}.1 _ K H hG hK hH⟩

/-- `grp.cosets.product-formula/no-common-divisor`: subgroups with 8 and 9 elements of any group,
finite or not, have one element in common, and `HK` has 72. Such subgroups exist. -/
theorem no_common_divisor :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card H = 8 → Nat.card K = 9 →
      Nat.card (H ⊓ K : Subgroup G) = 1 ∧
      Nat.card ((H : Set G) * (K : Set G) : Set G) = 72) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 72)), Nat.card H = 8 ∧ Nat.card K = 9) := by
  constructor
  · intro G _ H K hH hK
    have p := product H K
    obtain ⟨a, b⟩ := meet_dvd H K
    rw [hH] at a p
    rw [hK] at b p
    have h : Nat.card (H ⊓ K : Subgroup G) = 1 := Nat.dvd_one.mp (Nat.dvd_gcd a b)
    rw [h] at p
    exact ⟨h, by omega⟩
  · obtain ⟨H, hH⟩ := cyclic 72 9 8 (by decide) (by decide)
    obtain ⟨K, hK⟩ := cyclic 72 8 9 (by decide) (by decide)
    exact ⟨H, K, hH, hK⟩

/-- `grp.cosets.product-formula/any-subsets`: the formula fails for subsets with a common element. In
`ℤ`, written additively, `S = T = {0, 1}` has the sums `0, 1, 2`, while the formula gives 2; `1` is a
sum in two ways, `0` and `2` in one. The quotient is taken in the rational numbers. -/
theorem any_subsets :
    (¬ ∀ (G : Type) [Group G] [DecidableEq G] (S T : Finset G), (S ∩ T).Nonempty →
      ((S * T).card : ℚ) = S.card * T.card / (S ∩ T).card) ∧
    (let S : Finset ℤ := {0, 1};
      S + S = {0, 1, 2} ∧ (S + S).card = 3 ∧ (S.card * S.card / (S ∩ S).card : ℚ) = 2 ∧
      ((S ×ˢ S).filter fun p => p.1 + p.2 = 1).card = 2 ∧
      ((S ×ˢ S).filter fun p => p.1 + p.2 = 0).card = 1 ∧
      ((S ×ˢ S).filter fun p => p.1 + p.2 = 2).card = 1) := by
  constructor
  · intro H
    let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}
    have h := H (Multiplicative ℤ) S S (by decide)
    rw [show (S * S).card = 3 by decide, show (S ∩ S).card = 2 by decide,
      show S.card = 2 by decide] at h
    norm_num at h
  · intro S
    have two : S.card = 2 := by decide
    have meet : (S ∩ S).card = 2 := by decide
    exact ⟨by decide, by decide, by rw [two, meet]; norm_num, by decide, by decide, by decide⟩

/-- `grp.cosets.product-formula/infinite-h`: `hK = h'K` exactly when `h⁻¹h' ∈ H ∩ K`, so the left
cosets `hK` with `h ∈ H` correspond to the left cosets of `H ∩ K` in `H`, by `h(H ∩ K) ↦ hK`. This
holds for all subgroups. For infinite `H` and finite `K` they are infinitely many, and each product
is written in `|H ∩ K|` ways, a finite positive number. -/
theorem infinite_h {G : Type*} [Group G] (H K : Subgroup G) :
    (∀ h ∈ H, ∀ h' ∈ H, h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ H ⊓ K) ∧
    (∃ e : H ⧸ (H ⊓ K).subgroupOf H ≃ {C : Set G // ∃ h ∈ H, C = h • (K : Set G)},
      ∀ h : H, (e (h : H ⧸ (H ⊓ K).subgroupOf H) : Set G) = (h : G) • (K : Set G)) ∧
    (Infinite H → Finite K →
      Infinite {C : Set G // ∃ h ∈ H, C = h • (K : Set G)} ∧
      0 < Nat.card (H ⊓ K : Subgroup G) ∧
      ∀ g ∈ (H : Set G) * (K : Set G),
        Nat.card {p : H × K // (p.1 : G) * p.2 = g} = Nat.card (H ⊓ K : Subgroup G)) := by
  have crit : ∀ h ∈ H, ∀ h' ∈ H, h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ H ⊓ K := by
    intro h hh h' hh'
    rw [leftCoset_eq_iff]
    exact ⟨fun k => ⟨H.mul_mem (H.inv_mem hh) hh', k⟩, fun k => k.2⟩
  have key : ∀ a b : H, (a : H ⧸ (H ⊓ K).subgroupOf H) = b ↔
      (a : G) • (K : Set G) = (b : G) • (K : Set G) := by
    intro a b
    rw [QuotientGroup.eq, crit a a.2 b b.2, Subgroup.mem_subgroupOf]
    rfl
  let f : H ⧸ (H ⊓ K).subgroupOf H → {C : Set G // ∃ h ∈ H, C = h • (K : Set G)} :=
    Quotient.lift (fun h : H => ⟨(h : G) • (K : Set G), h, h.2, rfl⟩) fun a b hab =>
      Subtype.ext ((key a b).mp (Quotient.sound hab))
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      exact fun e => (key _ _).mpr (congrArg Subtype.val e)
    · rintro ⟨_, h, hh, rfl⟩
      exact ⟨((⟨h, hh⟩ : H) : H ⧸ (H ⊓ K).subgroupOf H), rfl⟩
  refine ⟨crit, ⟨Equiv.ofBijective f bij, fun h => rfl⟩, fun infH finK => ?_⟩
  have finI : Finite (H ⊓ K : Subgroup G) :=
    Finite.of_injective (Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K))
      (Subgroup.inclusion_injective _)
  refine ⟨?_, Nat.card_pos, fun g hg => (Nat.card_congr (fibre H K g hg).some).symm⟩
  rw [← (Equiv.ofBijective f bij).infinite_iff]
  by_contra fin
  have : Finite (H ⧸ (H ⊓ K).subgroupOf H) := not_infinite_iff_finite.mp fin
  have : Finite ((H ⊓ K).subgroupOf H) :=
    Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).symm.toEquiv
  have : Finite H := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
    (s := (H ⊓ K).subgroupOf H)).symm
  exact not_finite H

end Arche.Drills.Items.ProductFormula
