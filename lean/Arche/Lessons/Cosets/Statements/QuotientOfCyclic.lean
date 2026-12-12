import Mathlib

namespace Arche.Lessons.Cosets.Statements.QuotientOfCyclic

open Subgroup

variable {G : Type*} [Group G]


private theorem quotientOrderByPowerMembership (N : Subgroup G) [N.Normal] (g : G) :
    (∀ m : ℕ, orderOf (g : G ⧸ N) ∣ m ↔ g ^ m ∈ N) ∧
    (∀ k : ℕ, 0 < k → (orderOf (g : G ⧸ N) = k ↔
      g ^ k ∈ N ∧ ∀ j : ℕ, j < k → 0 < j → g ^ j ∉ N)) := by
  have pow_iff (m : ℕ) : (g : G ⧸ N) ^ m = 1 ↔ g ^ m ∈ N := by
    rw [← QuotientGroup.mk_pow]
    exact QuotientGroup.eq_one_iff _
  refine ⟨fun m => orderOf_dvd_iff_pow_eq_one.trans (pow_iff m), ?_⟩
  intro k hk
  rw [orderOf_eq_iff hk, pow_iff k]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun _ => forall_congr' fun _ => not_congr (pow_iff j)

private theorem quotientGeneratedByCosetsOfGenerators (N : Subgroup G) [N.Normal]
    (S : Set G) (generates : closure S = ⊤) :
    closure (QuotientGroup.mk' N '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, generates, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)

private theorem quotientCyclicGenerator (N : Subgroup G) [N.Normal] (g : G) (generates : zpowers g = ⊤) :
    zpowers (g : G ⧸ N) = ⊤ := by
  rw [zpowers_eq_closure] at generates ⊢
  simpa only [Set.image_singleton, _root_.QuotientGroup.mk'_apply] using
    quotientGeneratedByCosetsOfGenerators N {g} generates

private theorem powersInCyclicSubgroupByExponent (g : G) {m : ℕ} (dv : m ∣ orderOf g)
    (k : ℤ) : g ^ k ∈ zpowers (g ^ m) ↔ (m : ℤ) ∣ k := by
  constructor
  · intro hm
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hm
    have equality : g ^ ((m : ℤ) * j) = g ^ k := by
      rw [zpow_mul, zpow_natCast, hj]
    have eq := zpow_eq_zpow_iff_modEq.mp equality
    have castDvd : (m : ℤ) ∣ (orderOf g : ℤ) := by exact_mod_cast dv
    have reduction := eq.of_dvd castDvd
    have multiple : (m : ℤ) * j ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact Int.modEq_zero_iff_dvd.mp (reduction.symm.trans multiple)
  · rintro ⟨j, rfl⟩
    exact mem_zpowers_iff.mpr ⟨j, by rw [zpow_mul, zpow_natCast]⟩

private theorem quotientOrderOfCyclicGeneratorByLeastPower (g : G) {m : ℕ}
    (dv : m ∣ orderOf g) (pos : 0 < m) [Knormal : (zpowers (g ^ m)).Normal] :
    orderOf (g : G ⧸ zpowers (g ^ m)) = m := by
  let K := zpowers (g ^ m)
  have cond (k : ℕ) : g ^ k ∈ K ↔ m ∣ k := by
    change g ^ k ∈ zpowers (g ^ m) ↔ m ∣ k
    rw [← zpow_natCast g k, powersInCyclicSubgroupByExponent g dv]
    exact Int.natCast_dvd_natCast
  apply ((quotientOrderByPowerMembership K g).2 m pos).mpr
  refine ⟨(cond m).mpr dvd_rfl, ?_⟩
  intro j less jpos hj
  exact (not_le_of_gt less) (Nat.le_of_dvd jpos ((cond j).mp hj))

private theorem cyclicQuotientCardFromGenerator (N : Subgroup G) [N.Normal] (g : G)
    (generates : zpowers g = ⊤) :
    Nat.card (G ⧸ N) = orderOf (g : G ⧸ N) := by
  have gen := quotientCyclicGenerator N g generates
  exact (orderOf_eq_card_of_zpowers_eq_top gen).symm

private theorem finiteCyclicQuotientByLeastExponent (g : G) [Finite G] (generates : zpowers g = ⊤)
    (d : ℕ) (dvd : d ∣ Nat.card G) :
    let m := Nat.card G / d
    let K := zpowers (g ^ m)
    letI : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
    letI : CommGroup G := IsCyclic.commGroup
    Nat.card K = d ∧ (∀ H : Subgroup G, Nat.card H = d → H = K) ∧
      zpowers (g : G ⧸ K) = ⊤ ∧ orderOf (g : G ⧸ K) = m ∧ Nat.card (G ⧸ K) = m := by
  let m := Nat.card G / d
  let K := zpowers (g ^ m)
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
  let : CommGroup G := IsCyclic.commGroup
  have gorder : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top generates
  have posG : 0 < Nat.card G := Nat.card_pos
  have factor : m * d = Nat.card G := Nat.div_mul_cancel dvd
  have mpos : 0 < m := Nat.pos_of_ne_zero (fun e => posG.ne' (by simp [← factor, e]))
  have mdvd : m ∣ orderOf g := ⟨d, gorder.trans factor.symm⟩
  have kcard : Nat.card K = d := by
    change Nat.card (zpowers (g ^ m)) = d
    rw [Nat.card_zpowers, orderOf_pow' g mpos.ne', Nat.gcd_eq_right mdvd, gorder, ← factor,
       Nat.mul_comm m d, Nat.mul_div_cancel _ mpos]
  have ord := quotientOrderOfCyclicGeneratorByLeastPower g mdvd mpos
  refine ⟨kcard, fun H h => IsCyclic.subgroup_eq_iff_card_eq.mpr (h.trans kcard.symm),
    quotientCyclicGenerator K g generates, ord, ?_⟩
  exact (cyclicQuotientCardFromGenerator K g generates).trans ord

private theorem infiniteCyclicQuotientByLeastExponent (g : G) (generates : zpowers g = ⊤)
    (infiniteOrder : orderOf g = 0) {m : ℕ} (mpos : 0 < m) :
    let K := zpowers (g ^ m)
    letI : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
    letI : CommGroup G := IsCyclic.commGroup
    zpowers (g : G ⧸ K) = ⊤ ∧ orderOf (g : G ⧸ K) = m ∧ Nat.card (G ⧸ K) = m := by
  let K := zpowers (g ^ m)
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
  let : CommGroup G := IsCyclic.commGroup
  have dvd : m ∣ orderOf g := infiniteOrder ▸ dvd_zero m
  have ord := quotientOrderOfCyclicGeneratorByLeastPower g dvd mpos
  exact ⟨quotientCyclicGenerator K g generates, ord, (cyclicQuotientCardFromGenerator K g generates).trans ord⟩

private theorem integerQuotientResidueRepresentative (n : ℕ) (a : ℤ) :
    Int.quotientZMultiplesNatEquivZMod n (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = (a : ZMod n) := by
  rfl

private theorem integerQuotientGeneratedByOne (n : ℕ) :
    AddSubgroup.zmultiples ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) g
  apply AddSubgroup.mem_zmultiples_iff.mpr
  use a
  change a • ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) =
    (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))
  rw [← QuotientAddGroup.mk_zsmul]
  simp

private theorem integerQuotientOrderAndZeroModel (n : ℕ) [NeZero n] :
    addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n ∧
      Nat.card (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n := by
  let e := Int.quotientZMultiplesNatEquivZMod n
  have mapone : e ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = 1 := by
    simpa using integerQuotientResidueRepresentative n 1
  have h := addOrderOf_injective e.toAddMonoidHom e.injective ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))
  rw [show e.toAddMonoidHom ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = 1 from mapone, ZMod.addOrderOf_one] at h
  exact ⟨h.symm, (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card n))⟩

private def integerQuotientByZero :
    ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ) ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (show AddSubgroup.zmultiples (0 : ℤ) = ⊥ by ext x; simp)).trans
    QuotientAddGroup.quotientBot

/-- Source: grp.cosets.quotient-of-cyclic. -/
theorem quotientOfCyclic :
    (∀ n : ℕ, 0 < n →
      let Q := ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)
      let coset := QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ))
      Nat.card Q = n ∧ AddSubgroup.zmultiples (coset 1) = ⊤ ∧
      (∃ e : Q ≃+ ZMod n, ∀ a : ℤ, e (coset a) = (a : ZMod n)) ∧
      Function.Bijective (fun k : Fin n => coset (k.val : ℤ)) ∧
      (∀ a b : Fin n, coset (a.val : ℤ) + coset (b.val : ℤ) =
        coset (((a.val + b.val) % n : ℕ) : ℤ))) ∧
    (∃ e : ℤ ≃+ (ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ)),
      ∀ a : ℤ, e a = (a : ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ))) ∧
    (∀ {G : Type*} [Group G] (g : G), zpowers g = ⊤ → ∀ (_hG : Finite G) (d : ℕ), d ∣ Nat.card G →
      let m := Nat.card G / d
      let K := zpowers (g ^ m)
      ∃ normal : K.Normal,
        letI := normal
        Nat.card K = d ∧ (∀ H : Subgroup G, Nat.card H = d → H = K) ∧
        Nat.card (G ⧸ K) = m ∧ zpowers (g : G ⧸ K) = ⊤) ∧
    (∀ {G : Type*} [Group G] (g : G), zpowers g = ⊤ → Infinite G → ∀ m : ℕ, 0 < m →
      let K := zpowers (g ^ m)
      ∃ normal : K.Normal,
        letI := normal
        Nat.card (G ⧸ K) = m ∧ zpowers (g : G ⧸ K) = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn Q coset
    let : NeZero n := ⟨hn.ne'⟩
    let e := Int.quotientZMultiplesNatEquivZMod n
    refine ⟨(integerQuotientOrderAndZeroModel n).2, integerQuotientGeneratedByOne n,
      ⟨e, integerQuotientResidueRepresentative n⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b same
      apply Fin.ext
      have hs := congrArg (ZMod.val ∘ e) same
      change ((a.val : ℤ) : ZMod n).val = ((b.val : ℤ) : ZMod n).val at hs
      simpa only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hs
    · intro x
      refine ⟨⟨(e x).val, ZMod.val_lt _⟩, e.injective ?_⟩
      change (((e x).val : ℤ) : ZMod n) = e x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro a b
      apply e.injective
      rw [map_add]
      change ((a.val : ℤ) : ZMod n) + ((b.val : ℤ) : ZMod n) =
        ((((a.val + b.val) % n : ℕ) : ℤ) : ZMod n)
      simp [Nat.cast_add]
  · refine ⟨integerQuotientByZero.symm, fun a => ?_⟩
    apply integerQuotientByZero.injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  · intro G _ g gen finite d hd m K
    let := finite
    let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩
    let : CommGroup G := IsCyclic.commGroup
    obtain ⟨hK, unique, genQ, _, cardQ⟩ := finiteCyclicQuotientByLeastExponent g gen d hd
    exact ⟨inferInstance, hK, unique, cardQ, genQ⟩
  · intro G _ g gen infinite m hm K
    let := infinite
    let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, gen⟩
    let : CommGroup G := IsCyclic.commGroup
    have order : orderOf g = 0 := (orderOf_eq_card_of_zpowers_eq_top gen).trans Nat.card_eq_zero_of_infinite
    obtain ⟨genQ, _, cardQ⟩ := infiniteCyclicQuotientByLeastExponent g gen order hm
    exact ⟨inferInstance, cardQ, genQ⟩

end Arche.Lessons.Cosets.Statements.QuotientOfCyclic
