import Mathlib

namespace Arche.Lessons.Foundations.GeneratorsAndTotient

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

-- grp.foundations.generators-of-cyclic.proof-order-of-power
theorem generatorByOrderOfPower [Finite G] (g : G) (generates : zpowers g = ⊤) (k : ℕ) :
    zpowers (g ^ k) = ⊤ ↔ (orderOf g).Coprime k := by
  have gCard := orderOf_eq_card_of_zpowers_eq_top generates
  have finite : IsOfFinOrder g := isOfFinOrder_of_finite _
  have npos := orderOf_pos_iff.mpr finite
  have order (x : G) : zpowers x = ⊤ ↔ orderOf x = Nat.card G := by
    refine ⟨orderOf_eq_card_of_zpowers_eq_top, fun h => ?_⟩
    have eq : (zpowers x : Set G) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, show (zpowers x : Set G).ncard = orderOf x from Nat.card_zpowers x, h]
    exact SetLike.coe_injective eq
  rw [order, ← gCard, finite.orderOf_pow, Nat.Coprime]
  have factored := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf g) k)
  constructor
  · intro h
    rw [h] at factored
    exact Nat.eq_of_mul_eq_mul_left npos (factored.trans (Nat.mul_one _).symm)
  · intro h
    rw [h, Nat.div_one]

private theorem generatesIffRecovers (g : G) (k : ℤ) :
    zpowers (g ^ k) = zpowers g ↔ ∃ u : ℤ, g ^ (k * u) = g := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := mem_zpowers_iff.mp (h.symm ▸ mem_zpowers g)
    exact ⟨u, (zpow_mul g k u).trans hu⟩
  · rintro ⟨u, hu⟩
    apply le_antisymm
    · exact zpowers_le.mpr (zpow_mem (mem_zpowers g) k)
    · apply zpowers_le.mpr
      exact mem_zpowers_iff.mpr ⟨u, (zpow_mul g k u).symm.trans hu⟩

-- grp.foundations.generators-of-cyclic.proof-bezout-recovers-g
theorem generatorByBezout (g : G) (k : ℤ) :
    zpowers (g ^ k) = zpowers g ↔ k.gcd (orderOf g : ℤ) = 1 := by
  rw [generatesIffRecovers]
  constructor
  · rintro ⟨u, hu⟩
    have period : (orderOf g : ℤ) ∣ k * u - 1 :=
      orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (by simpa using hu)
    obtain ⟨v, hv⟩ := period
    have divides : (↑(k.gcd (orderOf g : ℤ)) : ℤ) ∣ (1 : ℤ) := by
      convert dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left k (orderOf g : ℤ)) u)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right k (orderOf g : ℤ)) v) using 1
      omega
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) divides
  · intro h
    refine ⟨Int.gcdA k (orderOf g : ℤ), ?_⟩
    have bezout := Int.gcd_eq_gcd_ab k (orderOf g : ℤ)
    rw [h, Nat.cast_one] at bezout
    have div : (orderOf g : ℤ) ∣ k * Int.gcdA k (orderOf g : ℤ) - 1 :=
      ⟨-(Int.gcdB k (orderOf g : ℤ)), by linarith⟩
    simpa using (orderOf_dvd_sub_iff_zpow_eq_zpow (x := g)).mp div

theorem infiniteGeneratorByRecovering (g : G) (infinite : orderOf g = 0) (k : ℤ) :
    zpowers (g ^ k) = zpowers g ↔ k = 1 ∨ k = -1 := by
  rw [generatesIffRecovers]
  constructor
  · rintro ⟨u, hu⟩
    have h : (orderOf g : ℤ) ∣ k * u - 1 :=
      orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (by simpa using hu)
    rw [infinite, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨u, h.symm⟩)
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by norm_num⟩

-- In Proof A the infinite-order direction uses the earlier power criterion.
theorem infiniteGeneratorByEarlierPowerCriterion (g : G) (k : ℤ)
    (earlier : g ∈ zpowers (g ^ k) → k = 1 ∨ k = -1) :
    zpowers (g ^ k) = zpowers g ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro eq
    exact earlier (eq.symm ▸ mem_zpowers g)
  · rintro (rfl | rfl)
    · rw [zpow_one]
    · rw [zpow_neg_one, zpowers_inv]

theorem infiniteGeneratorNeInverse (g : G) (infinite : orderOf g = 0) : g ≠ g⁻¹ := by
  intro eq
  have square : g ^ 2 = 1 := by
    calc
      g ^ 2 = g * g := pow_two _
      _ = g * g⁻¹ := congrArg (g * ·) eq
      _ = 1 := mul_inv_cancel g
  have divides := orderOf_dvd_of_pow_eq_one square
  rw [infinite, zero_dvd_iff] at divides
  omega

noncomputable def generatorsCorrespondToSingletons :
    {x : G // zpowers x = ⊤} ≃ {s : Set G // (∃ x : G, s = {x}) ∧ closure s = ⊤} := by
  classical
  let singleton (x : {x : G // zpowers x = ⊤}) :
      {s : Set G // (∃ x : G, s = {x}) ∧ closure s = ⊤} :=
    ⟨{x.val}, ⟨x.val, rfl⟩, by simpa [zpowers_eq_closure] using x.property⟩
  apply Equiv.ofBijective singleton
  constructor
  · intro a b h
    have same : ({a.val} : Set G) = {b.val} := congrArg Subtype.val h
    exact Subtype.ext (Set.singleton_injective same)
  · rintro ⟨s, ⟨x, rfl⟩, gen⟩
    exact ⟨⟨x, by simpa [zpowers_eq_closure] using gen⟩, rfl⟩

-- grp.foundations.elements-of-order-d-in-cyclic.proof-solve-for-the-exponent
theorem orderBySolvingForExponent (g : G) (finite : IsOfFinOrder g)
    {d k : ℕ} (divides : d ∣ orderOf g) (bound : k < orderOf g) :
    orderOf (g ^ k) = d ↔ ∃ r : ℕ, r < d ∧ k = r * (orderOf g / d) ∧ d.Coprime r := by
  let n := orderOf g
  let m := n / d
  have npos : 0 < n := orderOf_pos_iff.mpr finite
  have dpos := Nat.pos_of_dvd_of_pos divides npos
  have dm : d * m = n := Nat.mul_div_cancel' divides
  have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd npos divides) dpos
  have orderEq : orderOf (g ^ k) = n / n.gcd k := IsOfFinOrder.orderOf_pow g k finite
  have gcdEq : orderOf (g ^ k) = d ↔ n.gcd k = m := by
    rw [orderEq]
    constructor
    · intro h
      have c := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
      rw [h] at c
      exact Nat.eq_of_mul_eq_mul_left dpos (c.trans dm.symm)
    · intro h
      rw [h]
      exact Nat.div_div_self divides npos.ne'
  rw [gcdEq]
  constructor
  · intro h
    have div : m ∣ k := h ▸ Nat.gcd_dvd_right n k
    obtain ⟨r, hr⟩ := div
    have rlt : r < d := by
      apply (Nat.mul_lt_mul_left mpos).mp
      rw [← hr, mul_comm m d, dm]
      exact bound
    have coprime : d.Coprime r := by
      rw [← dm, mul_comm d m, hr, Nat.gcd_mul_left] at h
      exact Nat.eq_of_mul_eq_mul_left mpos (h.trans (Nat.mul_one _).symm)
    exact ⟨r, rlt, hr.trans (mul_comm _ _), coprime⟩
  · rintro ⟨r, _, hk, hc⟩
    rw [← dm, mul_comm d m, hk, mul_comm r m, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

private theorem finitePowerNames [Finite G] (g : G) (generates : zpowers g = ⊤) :
    Function.Bijective (fun k : Fin (orderOf g) => g ^ (k : ℕ)) := by
  classical
  have finite : IsOfFinOrder g := isOfFinOrder_of_finite _
  constructor
  · intro a b eq
    apply Fin.ext
    have same := finite.pow_eq_pow_iff_modEq.mp eq
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using same
  · intro x
    have member : x ∈ zpowers g := by simp [generates]
    have displayed := finite.mem_zpowers_iff_mem_range_orderOf.mp member
    obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp displayed
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, eq⟩

-- Generator count from the distinct representatives used in both proofs.
theorem countGeneratorsByExponents [Finite G] (g : G) (generates : zpowers g = ⊤) :
    Nat.card {x : G // zpowers x = ⊤} = (orderOf g).totient := by
  classical
  let e := Equiv.ofBijective _ (finitePowerNames g generates)
  rw [Nat.totient_eq_card_lt_and_coprime]
  apply Nat.card_congr
  have restricted : {k : Fin (orderOf g) // (orderOf g).Coprime (k : ℕ)} ≃
      {x : G // zpowers x = ⊤} :=
    e.subtypeEquiv (fun k => (generatorByOrderOfPower g generates k).symm)
  exact restricted.symm.trans
    { toFun := fun k => ⟨k.val.val, k.val.isLt, k.property⟩
      invFun := fun k => ⟨⟨k.val, k.property.1⟩, k.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

-- The bijection r ↦ g^(r(n/d)) in the proof solving for the exponent.
theorem countOrderBySolvingForExponent [Finite G] (g : G) (generates : zpowers g = ⊤)
    {d : ℕ} (divides : d ∣ orderOf g) :
    Nat.card {x : G // orderOf x = d} = d.totient := by
  classical
  let n := orderOf g
  let m := n / d
  have finite : IsOfFinOrder g := isOfFinOrder_of_finite _
  have npos : 0 < n := orderOf_pos_iff.mpr finite
  have dpos := Nat.pos_of_dvd_of_pos divides npos
  have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd npos divides) dpos
  have dm : d * m = n := Nat.mul_div_cancel' divides
  have bound (r : ℕ) (hr : r < d) : r * m < n :=
    (Nat.mul_lt_mul_of_pos_right hr mpos).trans_le dm.le
  let f (r : { r : ℕ // r < d ∧ d.Coprime r }) : {x : G // orderOf x = d} :=
    ⟨g ^ (r.val * m),
      (orderBySolvingForExponent g finite divides (bound r.val r.property.1)).mpr
        ⟨r.val, r.property.1, rfl, r.property.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      have powersEq : g ^ (a.val * m) = g ^ (b.val * m) := congrArg Subtype.val eq
      have exponentEq := (finitePowerNames g generates).injective
        (a₁ := ⟨a.val * m, bound _ a.property.1⟩)
        (a₂ := ⟨b.val * m, bound _ b.property.1⟩) powersEq
      apply Subtype.ext
      exact Nat.eq_of_mul_eq_mul_right mpos (congrArg Fin.val exponentEq)
    · intro x
      obtain ⟨k, hk⟩ := (finitePowerNames g generates).surjective x.val
      change g ^ (k : ℕ) = x.val at hk
      have orderEq : orderOf (g ^ (k : ℕ)) = d := by rw [hk]; exact x.property
      obtain ⟨r, hr, hExp, hc⟩ := (orderBySolvingForExponent g finite divides k.isLt).mp orderEq
      refine ⟨⟨r, hr, hc⟩, Subtype.ext ?_⟩
      change g ^ (r * (orderOf g / d)) = x.val
      rw [← hExp, hk]
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr (Equiv.ofBijective f bij).symm

open Finset

private theorem listedPowers [Finite G] (g x : G) (hg : zpowers g = ⊤)
    (hn : 0 < orderOf g) : ∃ k < orderOf g, g ^ k = x := by
  have hx : x ∈ zpowers g := hg ▸ mem_top _
  have hx' := (mem_powers_iff_mem_zpowers).2 hx
  obtain ⟨k, hk⟩ := hx'
  refine ⟨k % orderOf g, Nat.mod_lt _ hn, ?_⟩
  rw [pow_mod_orderOf]
  exact hk

private theorem zpowersAtTopIffAmbient (H : Subgroup G) (x : H) :
    zpowers x = ⊤ ↔ zpowers (x : G) = H := by
  have injective := Subgroup.map_injective (f := H.subtype) Subtype.val_injective
  rw [← injective.eq_iff, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, H.range_subtype]
  rfl

private theorem ambientGeneratorsCount [Finite G] (H : Subgroup G) (hcyc : IsCyclic H) :
    Nat.card {x : G // zpowers x = H} = (Nat.card H).totient := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  rw [← orderOf_eq_card_of_zpowers_eq_top hg, ← countGeneratorsByExponents g hg]
  let toGenerator (x : {x : G // zpowers x = H}) : {x : H // zpowers x = ⊤} := by
    obtain ⟨x, hgen⟩ := x
    have hx : x ∈ H := by
      rw [← hgen]
      exact mem_zpowers x
    exact ⟨⟨x, hx⟩, (zpowersAtTopIffAmbient H ⟨x, hx⟩).mpr hgen⟩
  let fromGenerator (x : {x : H // zpowers x = ⊤}) : {x : G // zpowers x = H} :=
    ⟨x.val.val, (zpowersAtTopIffAmbient H x.val).mp x.property⟩
  exact Nat.card_congr ⟨toGenerator, fromGenerator, fun _ => rfl, fun _ => rfl⟩

-- grp.foundations.elements-of-order-d-in-cyclic.proof-generators-of-the-unique-subgroup
theorem cyclicOrdersDivideByPowers [Finite G] (g : G) (hg : zpowers g = ⊤) (x : G) :
    orderOf x ∣ orderOf g := by
  obtain ⟨k, _, rfl⟩ := listedPowers g x hg (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g))
  rw [orderOf_pow]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private theorem canonicalPowerOrder [Finite G] (g : G) {d : ℕ} (hd : d ∣ orderOf g) :
    orderOf (g ^ (orderOf g / d)) = d := by
  have hn : orderOf g ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)).ne'
  rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hn]

theorem elementsByUniqueSubgroup [Finite G] (g : G) (hg : zpowers g = ⊤)
    {d : ℕ} (hd : d ∣ orderOf g) (x : G) :
    orderOf x = d ↔ zpowers x = zpowers (g ^ (orderOf g / d)) := by
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩
  rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, canonicalPowerOrder g hd]

theorem countElementsByUniqueSubgroup [Finite G] (g : G) (hg : zpowers g = ⊤)
    {d : ℕ} (hd : d ∣ orderOf g) :
    Nat.card {x : G // orderOf x = d} = d.totient := by
  let H := zpowers (g ^ (orderOf g / d))
  let identify : {x : G // orderOf x = d} ≃ {x : G // zpowers x = H} :=
    Equiv.subtypeEquivRight (elementsByUniqueSubgroup g hg hd)
  calc
    Nat.card {x : G // orderOf x = d} = Nat.card {x : G // zpowers x = H} := Nat.card_congr identify
    _ = (Nat.card H).totient := ambientGeneratorsCount H (isCyclic_zpowers _)
    _ = d.totient := by change (Nat.card (zpowers (g ^ (orderOf g / d)))).totient = d.totient
                        rw [Nat.card_zpowers, canonicalPowerOrder g hd]

theorem exponentsByUniqueSubgroup [Finite G] (g : G) (hg : zpowers g = ⊤)
    {d k : ℕ} (hd : d ∣ orderOf g) (hk : k < orderOf g) :
    orderOf (g ^ k) = d ↔ ∃ r < d, d.Coprime r ∧ k = r * (orderOf g / d) := by
  let a := g ^ (orderOf g / d)
  let H := zpowers a
  let aH : H := ⟨a, mem_zpowers a⟩
  have ha : zpowers aH = ⊤ := (zpowersAtTopIffAmbient H aH).mpr rfl
  have horder : orderOf aH = d := (Subgroup.orderOf_coe aH).symm.trans (canonicalPowerOrder g hd)
  have uniqueness := elementsByUniqueSubgroup g hg hd (g ^ k)
  have hn : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  have hm : 0 < orderOf g / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  constructor
  · intro h
    have hgen : zpowers (g ^ k) = H := uniqueness.mp h
    let x : H := ⟨g ^ k, hgen ▸ mem_zpowers (g ^ k)⟩
    obtain ⟨r, hr, hpow⟩ := listedPowers aH x ha (horder.symm ▸ Nat.pos_of_dvd_of_pos hd hn)
    have hgen' : zpowers (aH ^ r) = ⊤ :=
      hpow ▸ (zpowersAtTopIffAmbient H x).mpr hgen
    have hcop := (generatorByOrderOfPower aH ha r).mp hgen'
    rw [horder] at hr hcop
    refine ⟨r, hr, hcop, ?_⟩
    apply (pow_injOn_Iio_orderOf (x := g)) hk
    · change r * (orderOf g / d) < orderOf g
      calc
        r * (orderOf g / d) < d * (orderOf g / d) := Nat.mul_lt_mul_of_pos_right hr hm
        _ = orderOf g := Nat.mul_div_cancel' hd
    · have hcoe := congrArg Subtype.val hpow
      change (g ^ (orderOf g / d)) ^ r = g ^ k at hcoe
      rw [← pow_mul, Nat.mul_comm] at hcoe
      exact hcoe.symm
  · rintro ⟨r, _, hc, rfl⟩
    apply (elementsByUniqueSubgroup g hg hd _).mpr
    rw [Nat.mul_comm, pow_mul]
    change zpowers ((aH ^ r : H) : G) = H
    exact (zpowersAtTopIffAmbient H _).mp ((generatorByOrderOfPower aH ha r).mpr (horder.symm ▸ hc))

-- grp.foundations.totient-sum.proof-sort-elements-by-order
private theorem countByOrderPartition [Fintype G] (g : G) (hg : zpowers g = ⊤)
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card G = n) :
    (∑ d ∈ n.divisors, d.totient) = n := by
  classical
  have horder : orderOf g = n :=
    (orderOf_eq_card_of_zpowers_eq_top hg).trans (Nat.card_eq_fintype_card.trans hcard)
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := orderOf) (s := (univ : Finset G)) (t := n.divisors) (by
      intro x _
      exact Nat.mem_divisors.mpr ⟨horder ▸ cyclicOrdersDivideByPowers g hg x, hn.ne'⟩)
  rw [card_univ, hcard] at partition
  calc
    (∑ d ∈ n.divisors, d.totient) = ∑ d ∈ n.divisors, #{x : G | orderOf x = d} := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : d ∣ orderOf g := horder.symm ▸ (Nat.mem_divisors.mp hd).1
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, countElementsByUniqueSubgroup g hg hd']
    _ = n := partition.symm

theorem totientSumBySortingOrders (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d.totient) = n := by
  let : NeZero n := ⟨hn.ne'⟩
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  have hg : zpowers g = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hx : g ^ x.toAdd.val = x := by
      change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod n)) = x
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rfl
    exact hx ▸ (zpowers g).pow_mem (mem_zpowers g) x.toAdd.val
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n :=
    (Fintype.card_congr Multiplicative.ofAdd.symm).trans (ZMod.card n)
  exact countByOrderPartition g hg n hn hcard

-- grp.foundations.elements-of-order-d-multiple-of-phi.proof-partition-by-cyclic-subgroup
theorem elementsOfOrderByCyclicSubgroupFibres [Fintype G] (d : ℕ) :
    Nat.card {x : G // orderOf x = d} =
      d.totient * Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := by
  classical
  let E := {x : G // orderOf x = d}
  let C := {H : Subgroup G // IsCyclic H ∧ Nat.card H = d}
  let : Fintype E := Fintype.ofFinite E
  let : Fintype C := Fintype.ofFinite C
  let generated (x : E) : C := ⟨zpowers x.val, isCyclic_zpowers _, (Nat.card_zpowers _).trans x.property⟩
  let (H : C) : Fintype {x : E // generated x = H} := Fintype.ofFinite _
  have fibre (H : C) : Fintype.card {x : E // generated x = H} = d.totient := by
    let toAmbient (x : {x : E // generated x = H}) : {x : G // zpowers x = H.val} :=
      ⟨x.val.val, congrArg Subtype.val x.property⟩
    let fromAmbient (x : {x : G // zpowers x = H.val}) : {x : E // generated x = H} := by
      have ho : orderOf x.val = d := by
        rw [← Nat.card_zpowers, x.property, H.property.2]
      exact ⟨⟨x.val, ho⟩, Subtype.ext x.property⟩
    let identify : {x : E // generated x = H} ≃ {x : G // zpowers x = H.val} :=
      ⟨toAmbient, fromAmbient, fun _ => rfl, fun _ => rfl⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr identify,
      ambientGeneratorsCount H.val H.property.1, H.property.2]
  change Nat.card E = d.totient * Nat.card C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv generated).symm,
    Fintype.card_sigma]
  simp [fibre, Nat.mul_comm]

private theorem totientIntervalCount (n : ℕ) :
    #((Icc 1 n).filter (n.Coprime ·)) = n.totient := by
  have interval : Ico 1 (1 + n) = Icc 1 n := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  simpa [interval] using Nat.filter_coprime_Ico_eq_totient n 1

-- grp.foundations.totient-sum.proof-fractions-in-lowest-terms
theorem totientSumByLowestTerms (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, d.totient = n := by
  let numerators (d : ℕ) := (Icc 1 d).filter (d.Coprime ·)
  let pairs := n.divisors.sigma numerators
  have count d : #(numerators d) = d.totient := totientIntervalCount d
  let reduce (k : ℕ) : (_ : ℕ) × ℕ := ⟨n / n.gcd k, k / n.gcd k⟩
  have reconstruct (k : ℕ) : (reduce k).snd * (n / (reduce k).fst) = k := by
    change k / n.gcd k * (n / (n / n.gcd k)) = k
    rw [Nat.div_div_self (Nat.gcd_dvd_left n k) hn.ne',
      Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
  have bij : #(Icc 1 n) = #pairs := by
    apply Finset.card_bij (fun k _ => reduce k)
    · intro k hk
      obtain ⟨hk₁, hkn⟩ := Finset.mem_Icc.mp hk
      have hpos := Nat.gcd_pos_of_pos_left k hn
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k), hn.ne'⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hk₁ (Nat.gcd_dvd_right n k)) hpos,
           Nat.div_le_div_right hkn⟩
      · exact Nat.coprime_div_gcd_div_gcd hpos
    · intro k _ l _ h
      rw [← reconstruct k, ← reconstruct l, h]
    · rintro ⟨d, a⟩ hp
      obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hp
      obtain ⟨ha', hcop⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha₁, had⟩ := Finset.mem_Icc.mp ha'
      let c := n / d
      have hdn := Nat.dvd_of_mem_divisors hd
      have hc : 0 < c := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdn) hn
      have hn' : c * d = n := Nat.div_mul_cancel hdn
      have hgcd : n.gcd (c * a) = c := by
        conv_lhs => rw [← hn']
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      refine ⟨c * a, Finset.mem_Icc.mpr ⟨Nat.mul_pos hc ha₁, ?_⟩, ?_⟩
      · rw [← hn']
        exact Nat.mul_le_mul_left c had
      · change (⟨n / n.gcd (c * a), (c * a) / n.gcd (c * a)⟩ : (_ : ℕ) × ℕ) = ⟨d, a⟩
        rw [hgcd, Nat.div_div_self hdn hn.ne', Nat.mul_div_cancel_left a hc]
  calc
    ∑ d ∈ n.divisors, d.totient = #pairs := by simp [pairs, Finset.card_sigma, count]
    _ = #(Icc 1 n) := bij.symm
    _ = n := by simp [Nat.card_Icc]

-- grp.foundations.totient-sum.proof-multiplicative-functions
theorem totientSumByPrimePowers (n : ℕ) :
    ∑ d ∈ n.divisors, d.totient = n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow_succ hp, pow_succ]
      calc
        p ^ k + p ^ k * (p - 1) = p ^ k * ((p - 1) + 1) := by ring
        _ = p ^ k * p := by rw [Nat.sub_add_cancel hp.one_lt.le]
  | coprime a b _ _ hcop iha ihb =>
    calc
      ∑ d ∈ (a * b).divisors, d.totient =
          ∑ d ∈ a.divisors, ∑ e ∈ b.divisors, (d * e).totient := by
        rw [hcop.divisors_mul, Finset.sum_map]
        change (∑ de ∈ (a.divisors ×ˢ b.divisors).attach,
          (de.val.1 * de.val.2).totient) = _
        have attach := Finset.sum_attach (a.divisors ×ˢ b.divisors)
          (fun de : ℕ × ℕ => (de.1 * de.2).totient)
        exact attach.trans (Finset.sum_product ..)
      _ = ∑ d ∈ a.divisors, ∑ e ∈ b.divisors, d.totient * e.totient := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        exact Nat.totient_mul
          ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors he))
      _ = a * b := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, iha, ihb]

private def residuePair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin (m * n)) :
    Fin m × Fin n :=
  (⟨x.val % m, Nat.mod_lt _ hm⟩, ⟨x.val % n, Nat.mod_lt _ hn⟩)

private theorem residuePairBijective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) : Function.Bijective (residuePair hm hn) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y heq
  apply Fin.ext
  have remₘ : x.val ≡ y.val [MOD m] := congrArg (fun z : Fin m × Fin n => z.1.val) heq
  have remₙ : x.val ≡ y.val [MOD n] := congrArg (fun z : Fin m × Fin n => z.2.val) heq
  have eqOfLe (a b : Fin (m * n)) (hle : a.val ≤ b.val)
      (h₁ : a.val ≡ b.val [MOD m]) (h₂ : a.val ≡ b.val [MOD n]) : a.val = b.val := by
    have hdiff := hcop.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' hle).mp h₁) ((Nat.modEq_iff_dvd' hle).mp h₂)
    exact ((Nat.modEq_iff_dvd' hle).mpr hdiff).eq_of_lt_of_lt a.isLt b.isLt
  rcases le_total x.val y.val with h | h
  · exact eqOfLe x y h remₘ remₙ
  · exact (eqOfLe y x h remₘ.symm remₙ.symm).symm

private theorem residuePairCoprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin (m * n)) :
    (m * n).Coprime x.val ↔
      m.Coprime (residuePair hm hn x).1.val ∧ n.Coprime (residuePair hm hn x).2.val := by
  rw [Nat.coprime_mul_iff_left]
  change m.gcd x.val = 1 ∧ n.gcd x.val = 1 ↔
    m.gcd (x.val % m) = 1 ∧ n.gcd (x.val % n) = 1
  rw [Nat.gcd_rec m x.val, Nat.gcd_rec n x.val,
    Nat.gcd_comm (x.val % m) m, Nat.gcd_comm (x.val % n) n]

private def reducedResidues (n : ℕ) := {x : Fin n // n.Coprime x.val}

private theorem reducedResiduesCard (n : ℕ) : Nat.card (reducedResidues n) = n.totient := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.val.val, x.val.isLt, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

-- grp.foundations.totient-multiplicative.proof-residue-pairs, Part 1
theorem totientMulByResiduePairs {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    (m * n).totient = m.totient * n.totient := by
  let f (x : reducedResidues (m * n)) : reducedResidues m × reducedResidues n :=
    let h := (residuePairCoprime hm hn x.val).mp x.property
    (⟨(residuePair hm hn x.val).1, h.1⟩, ⟨(residuePair hm hn x.val).2, h.2⟩)
  have bij := residuePairBijective hm hn hcop
  have inj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply bij.1
    exact congrArg (fun z : reducedResidues m × reducedResidues n => (z.1.val, z.2.val)) heq
  have surj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := bij.2 (a.val, b.val)
    have h := (residuePairCoprime hm hn x).mpr (by rw [hx]; exact ⟨a.property, b.property⟩)
    exact ⟨⟨x, h⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hx)) (Subtype.ext (congrArg Prod.snd hx))⟩
  rw [← reducedResiduesCard (m * n), ← reducedResiduesCard m, ← reducedResiduesCard n, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)

private theorem multiplesCount (n e : ℕ) (he : 0 < e) :
    #((Icc 1 n).filter (e ∣ ·)) = n / e := by
  have count : #(Icc 1 (n / e)) = #((Icc 1 n).filter (e ∣ ·)) := by
    apply Finset.card_bij (fun k _ => k * e)
    · intro k hk
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hl he, (Nat.le_div_iff_mul_le he).mp hu⟩, dvd_mul_left e k⟩
    · intro a _ b _ hab
      exact (mul_left_injective₀ he.ne') hab
    · intro a ha
      obtain ⟨hab, k, hk⟩ := Finset.mem_filter.mp ha
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hab
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le he).mpr ?_⟩, ?_⟩
      · by_contra! h
        have : k = 0 := by omega
        simp [hk, this] at hl
      · rwa [mul_comm k, ← hk]
      · rw [mul_comm k, ← hk]
  simpa [Nat.card_Icc] using count.symm

-- grp.foundations.totient-multiplicative.proof-residue-pairs, Part 2
theorem totientPrimePowerByCountingMultiples {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).totient = p ^ (k + 1) - p ^ k := by
  rw [← totientIntervalCount]
  simp_rw [Nat.coprime_pow_left_iff (Nat.succ_pos k), hp.coprime_iff_not_dvd]
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Nat.card_Icc, Nat.add_sub_cancel, multiplesCount _ _ hp.pos,
    pow_succ, Nat.mul_div_cancel _ hp.pos]

private theorem castPrimePowerRemainder {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ (k + 1) - p ^ k : ℕ) : ℚ) = (p : ℚ) ^ (k + 1) * (1 - (p : ℚ)⁻¹) := by
  have pnonzero : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hle : p ^ k ≤ p ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hp.pos
  rw [Nat.cast_sub hle]
  push_cast
  rw [pow_succ, mul_sub, mul_one, mul_assoc ((p : ℚ) ^ k) (p : ℚ), mul_inv_cancel₀ pnonzero, mul_one]

-- grp.foundations.totient-multiplicative.proof-residue-pairs, Part 3
theorem totientProductByPrimePowerInduction (n : ℕ) :
    (n.totient : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [totientPrimePowerByCountingMultiples hp, castPrimePowerRemainder hp,
        Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, Finset.prod_singleton,
        Nat.cast_pow]
  | coprime a b ha hb hcop iha ihb =>
    rw [totientMulByResiduePairs (by omega) (by omega) hcop, Nat.cast_mul, iha, ihb,
      Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hcop.disjoint_primeFactors]
    push_cast
    ring

private theorem primeProductDvd {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ s, p) ∣ a ↔ ∀ p ∈ s, p ∣ a := by
  refine ⟨fun h p hps => (Finset.dvd_prod_of_mem id hps).trans h, ?_⟩
  exact Finset.prod_primes_dvd a (fun p hps => (hp p hps).prime)

-- grp.foundations.totient-multiplicative.proof-inclusion-exclusion, Part 3
theorem totientProductByInclusionExclusion (n : ℕ) (hn : 0 < n) :
    (n.totient : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  let primes := n.primeFactors
  let indicator (a p : ℕ) : ℚ := if p ∣ a then 1 else 0
  have coprimeIff (a : ℕ) : n.Coprime a ↔ ∀ p ∈ primes, ¬p ∣ a := by
    constructor
    · intro h p hp hpa
      obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      exact ((hpp.coprime_iff_not_dvd).mp (h.coprime_dvd_left hpn)) hpa
    · intro h
      by_contra hc
      obtain ⟨p, hp, hpn, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩) hpa
  have intersection (s : Finset ℕ) (hs : s ∈ primes.powerset) (a : ℕ) :
      (∏ p ∈ s, indicator a p) = (if (∏ p ∈ s, p) ∣ a then 1 else 0) := by
    have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs) hp)
    simp only [indicator, Finset.prod_boole, primeProductDvd hprime]
  have countTerm (s : Finset ℕ) (hs : s ∈ primes.powerset) :
      (∑ a ∈ Icc 1 n, ∏ p ∈ s, indicator a p) = (n : ℚ) * ∏ p ∈ s, (p : ℚ)⁻¹ := by
    let e := ∏ p ∈ s, p
    have hdvd : e ∣ n := (primeProductDvd
      (fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs) hp)) n).mpr
        (fun p hp => Nat.dvd_of_mem_primeFactors ((Finset.mem_powerset.mp hs) hp))
    have he := Nat.pos_of_dvd_of_pos hdvd hn
    simp_rw [intersection s hs]
    rw [Finset.sum_boole, multiplesCount _ _ he, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr he.ne'),
      Nat.cast_prod, Finset.prod_inv_distrib, div_eq_mul_inv]
  calc
    (n.totient : ℚ) = ∑ a ∈ Icc 1 n, if n.Coprime a then 1 else 0 := by
      rw [Finset.sum_boole, totientIntervalCount]
    _ = ∑ a ∈ Icc 1 n, ∏ p ∈ primes, (1 - indicator a p) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have term (p : ℕ) : 1 - indicator a p = if ¬p ∣ a then 1 else 0 := by
        by_cases h : p ∣ a <;> simp [indicator, h]
      simp_rw [term, Finset.prod_boole, coprimeIff]
    -- For each a, only subsets of the primes dividing a contribute. This is the
    -- binomial expansion of (1 - 1) to the number of such primes.
    _ = ∑ a ∈ Icc 1 n, ∑ s ∈ primes.powerset, (-1 : ℚ) ^ s.card * ∏ p ∈ s, indicator a p := by
      simp_rw [Finset.prod_sub (fun _ => (1 : ℚ)), Finset.prod_const_one, mul_one]
    _ = ∑ s ∈ primes.powerset, (-1 : ℚ) ^ s.card * ((n : ℚ) * ∏ p ∈ s, (p : ℚ)⁻¹) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum, countTerm s hs]
    _ = n * ∏ p ∈ primes, (1 - (p : ℚ)⁻¹) := by
      rw [Finset.prod_sub (fun _ => (1 : ℚ)), Finset.mul_sum]
      simp only [Finset.prod_const_one, mul_one]
      exact Finset.sum_congr rfl fun _ _ => by ring

-- grp.foundations.totient-multiplicative.proof-inclusion-exclusion, Part 2
theorem totientPrimePowerFromSieve {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).totient = p ^ (k + 1) - p ^ k := by
  apply Nat.cast_injective (R := ℚ)
  rw [totientProductByInclusionExclusion _ (pow_pos hp.pos _),
    Nat.primeFactors_pow _ (Nat.succ_ne_zero k), hp.primeFactors, Finset.prod_singleton,
    castPrimePowerRemainder hp, Nat.cast_pow]

-- grp.foundations.totient-multiplicative.proof-inclusion-exclusion, Part 1
theorem totientMulFromDisjointPrimeSets {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) : (m * n).totient = m.totient * n.totient := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, totientProductByInclusionExclusion _ (Nat.mul_pos hm hn),
    totientProductByInclusionExclusion _ hm, totientProductByInclusionExclusion _ hn,
    Nat.primeFactors_mul hm.ne' hn.ne', Finset.prod_union hcop.disjoint_primeFactors,
    Nat.cast_mul]
  ring

-- grp.foundations.eg-units-mod-19-by-order
theorem powersOfTwoModNineteen :
    (List.range 18).map (fun k => (2 : ZMod 19) ^ (k + 1)) =
      [2, 4, 8, 16, 13, 7, 14, 9, 18, 17, 15, 11, 3, 6, 12, 5, 10, 1] ∧
    ((List.range 18).filter (fun k => Nat.Coprime 18 k)) = [1, 5, 7, 11, 13, 17] := by
  decide

theorem ordersModNineteen :
    ([1, 2, 3, 6, 9, 18] : List ℕ).map (fun d =>
      ((List.range 18).filter (fun k => 18 / Nat.gcd 18 k = d)).map (fun k => (2 : ZMod 19) ^ k)) =
        [[1], [18], [7, 11], [8, 12], [4, 16, 9, 17, 6, 5], [2, 13, 14, 15, 3, 10]] := by
  decide

-- grp.foundations.eg-totient-values
theorem totientValues :
    (List.range 12).map (fun k => (13 + k).totient) =
      [12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8] ∧
    (24 : ℕ).divisors.sum Nat.totient = 24 ∧
    Nat.totient 2 * Nat.totient 9 * Nat.totient 125 = 600 := by decide

-- x.grp.foundations.generators-and-totient.01
set_option maxRecDepth 8192 in
theorem exerciseTotientValues :
    ([36, 97, 100, 210, 1001, 1024] : List ℕ).map Nat.totient = [12, 96, 40, 48, 720, 512] := by
  decide

-- grp.foundations.false-totient-multiplicative-always
-- grp.foundations.false-totient-injective
-- grp.foundations.false-prime-power-formula-for-any-base
theorem totientCounterexamples :
    Nat.totient 4 ≠ Nat.totient 2 * Nat.totient 2 ∧
    Nat.totient 36 ≠ Nat.totient 6 * Nat.totient 6 ∧
    Nat.totient 1 = Nat.totient 2 ∧
    Nat.totient 3 = Nat.totient 4 ∧ Nat.totient 4 = Nat.totient 6 ∧
    Nat.totient 1 ≠ 1 - 1 ∧ Nat.totient 4 ≠ 4 - 1 ∧ Nat.totient 36 ≠ 36 - 6 := by
  decide

-- grp.foundations.pair-residues-by-order-and-fractions-by-denominator
theorem residueAndFractionClassesTwelve :
    ([1, 2, 3, 4, 6, 12] : List ℕ).map (fun d =>
      (List.range 12).filter (fun k => 12 / Nat.gcd 12 k = d)) =
        [[0], [6], [4, 8], [3, 9], [2, 10], [1, 5, 7, 11]] ∧
    ([1, 2, 3, 4, 6, 12] : List ℕ).map (fun d =>
      ((List.range 12).map Nat.succ).filter (fun k => 12 / Nat.gcd k 12 = d)) =
        [[12], [6], [4, 8], [3, 9], [2, 10], [1, 5, 7, 11]] := by
  decide

-- x.grp.foundations.generators-and-totient.02
theorem exponentsInCyclicThirty :
    (List.range 30).filter (fun k => Nat.Coprime 30 k) = [1, 7, 11, 13, 17, 19, 23, 29] ∧
    ([1, 2, 3, 5, 6, 10, 15, 30] : List ℕ).map Nat.totient = [1, 1, 2, 4, 2, 4, 8, 8] ∧
    (List.range 30).filter (fun k => 30 / Nat.gcd 30 k = 5) = [6, 12, 18, 24] ∧
    (List.range 30).filter (fun k => 30 / Nat.gcd 30 k = 6) = [5, 25] ∧
    (30 : ℕ).divisors.sum Nat.totient = 30 := by decide

-- x.grp.foundations.generators-and-totient.06
theorem powersOfFiveModTwentyThree :
    (List.range 22).map (fun k => (5 : ZMod 23) ^ (k + 1)) =
      [5, 2, 10, 4, 20, 8, 17, 16, 11, 9, 22, 18, 21, 13, 19, 3, 15, 6, 7, 12, 14, 1] ∧
    (((Finset.range 22).filter (fun k => Nat.Coprime 22 k)).image
      (fun k => (5 : ZMod 23) ^ k)) = {5, 7, 10, 11, 14, 15, 17, 19, 20, 21} ∧
    (((Finset.range 22).filter (fun k => 22 / Nat.gcd 22 k = 11)).image
      (fun k => (5 : ZMod 23) ^ k)) = {2, 3, 4, 6, 8, 9, 12, 13, 16, 18} ∧
    ((List.range 22).filter (fun k => 22 / Nat.gcd 22 k = 2)).map (fun k => (5 : ZMod 23) ^ k) =
      [22] := by decide

-- x.grp.foundations.generators-and-totient.14, the calculation at n = 12.
theorem gcdSumTwelve :
    ((List.range 12).map (fun k => Nat.gcd (k + 1) 12)).sum = 40 ∧
    (12 : ℕ).divisors.sum (fun d => d * (12 / d).totient) = 40 := by decide

-- x.grp.foundations.generators-and-totient.08(b), reverse the summands by a ↦ n - a.
theorem sumCoprimesByInvolution (n : ℕ) (hn : 2 ≤ n) :
    2 * (∑ a ∈ (Icc 1 n).filter (n.Coprime ·), a) = n * n.totient := by
  let U := (Icc 1 n).filter (n.Coprime ·)
  have size : U.card = n.totient := totientIntervalCount n
  have inside {a : ℕ} (ha : a ∈ U) : 1 ≤ a ∧ a < n := by
    obtain ⟨range, coprime⟩ := Finset.mem_filter.mp ha
    obtain ⟨pos, le⟩ := Finset.mem_Icc.mp range
    refine ⟨pos, lt_of_le_of_ne le ?_⟩
    rintro rfl
    simp [Nat.Coprime] at coprime
    omega
  have back (a : ℕ) (ha : a ∈ U) : n - (n - a) = a := by
    have bounds := inside ha
    omega
  have mapsInto (a : ℕ) (ha : a ∈ U) : n - a ∈ U := by
    have bounds := inside ha
    have coprime : n.Coprime a := (Finset.mem_filter.mp ha).2
    have differ := (Nat.coprime_sub_self_left bounds.2.le).mpr coprime
    have addBack : (n - a).Coprime n := by
      apply (Nat.coprime_sub_self_right (Nat.sub_le n a)).mp
      rwa [back a ha]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, addBack.symm⟩
  have same : (∑ a ∈ U, a) = ∑ a ∈ U, (n - a) := by
    apply Finset.sum_nbij' (n - ·) (n - ·) mapsInto mapsInto back back
    intro a ha
    exact (back a ha).symm
  change 2 * (∑ a ∈ U, a) = n * n.totient
  calc
    2 * (∑ a ∈ U, a) = (∑ a ∈ U, a) + ∑ a ∈ U, (n - a) := by rw [two_mul, ← same]
    _ = ∑ a ∈ U, (a + (n - a)) := Finset.sum_add_distrib.symm
    _ = ∑ _a ∈ U, n := Finset.sum_congr rfl fun a ha => Nat.add_sub_of_le (inside ha).2.le
    _ = n * n.totient := by simp [size, Nat.mul_comm]

-- x.grp.foundations.generators-and-totient.04
theorem finiteOrderClassesPartition (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card G = ∑ d ∈ (Fintype.card G).divisors, #{x : G | orderOf x = d} := by
  classical
  have partition := Finset.card_eq_sum_card_fiberwise (f := orderOf)
    (s := (univ : Finset G)) (t := (Fintype.card G).divisors) (by
      intro x _
      exact Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩)
  simpa only [card_univ] using partition

private abbrev TotientKleinFour := Multiplicative (ZMod 2 × ZMod 2)

private theorem totientKleinFourSquares (x : TotientKleinFour) : x ^ 2 = 1 := by
  change Multiplicative.ofAdd (2 • x.toAdd) = Multiplicative.ofAdd 0
  congr 1
  apply Prod.ext <;> simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

-- x.grp.foundations.generators-and-totient.04
-- grp.foundations.false-phi-d-elements-in-any-group
theorem kleinFourOrderClasses :
    (#{x : TotientKleinFour | orderOf x = 1} = 1) ∧
    (#{x : TotientKleinFour | orderOf x = 2} = 3) ∧
    (#{x : TotientKleinFour | orderOf x = 4} = 0) := by
  classical
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have p1 (x : TotientKleinFour) : orderOf x = 1 ↔ x = 1 := orderOf_eq_one_iff
  have p2 (x : TotientKleinFour) : orderOf x = 2 ↔ x ≠ 1 := by
    refine ⟨?_, fun hx => orderOf_eq_prime (totientKleinFourSquares x) hx⟩
    rintro hx rfl
    simp at hx
  have p4 (x : TotientKleinFour) : orderOf x = 4 ↔ False := by
    simpa using fun hx : orderOf x = 4 => by
      have hd := orderOf_dvd_of_pow_eq_one (totientKleinFourSquares x)
      rw [hx] at hd
      exact (by decide : ¬ (4 : ℕ) ∣ 2) hd
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.filter_congr (fun x _ => p1 x), filter_eq']
    simp
  · rw [Finset.filter_congr (fun x _ => p2 x), filter_ne']
    rw [card_erase_of_mem (mem_univ _), card_univ]
    decide
  · rw [Finset.filter_congr (fun x _ => p4 x)]
    simp

private abbrev TotientQ8 := QuaternionGroup 2

private theorem quaternionExampleMinusOneSq : (QuaternionGroup.a 2 : TotientQ8) ^ 2 = 1 := by
  decide

private theorem quaternionOrderFourFromSquare {x : TotientQ8}
    (sq : x ^ 2 = QuaternionGroup.a 2) : orderOf x = 4 := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change orderOf x = 2 ^ (1 + 1)
  apply orderOf_eq_prime_pow
  · change x ^ 2 ≠ 1
    rw [sq]
    decide
  · change x ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq]
    exact quaternionExampleMinusOneSq

-- grp.foundations.eg-q8-and-a4-by-cyclic-subgroups
theorem quaternionEightOrderClasses :
    (#{x : TotientQ8 | orderOf x = 1} = 1) ∧
    (#{x : TotientQ8 | orderOf x = 2} = 1) ∧
    (#{x : TotientQ8 | orderOf x = 4} = 6) := by
  classical
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have alt (x : TotientQ8) : x = 1 ∨ x = QuaternionGroup.a 2 ∨ x ^ 2 = QuaternionGroup.a 2 := by
    revert x
    decide
  have p1 (x : TotientQ8) : orderOf x = 1 ↔ x = 1 := orderOf_eq_one_iff
  have p2 (x : TotientQ8) : orderOf x = 2 ↔ x = QuaternionGroup.a 2 := by
    rcases alt x with rfl | rfl | h
    · rw [orderOf_one]
      exact iff_of_false (by decide) (by decide)
    · exact iff_of_true (orderOf_eq_prime quaternionExampleMinusOneSq (by decide)) rfl
    · have h4 := quaternionOrderFourFromSquare h
      rw [h4]
      refine iff_of_false (by decide) ?_
      rintro rfl
      have h2 := orderOf_eq_prime quaternionExampleMinusOneSq (by decide)
      rw [h2] at h4
      contradiction
  have p4 (x : TotientQ8) : orderOf x = 4 ↔ x ≠ 1 ∧ x ≠ QuaternionGroup.a 2 := by
    constructor
    · intro h
      exact ⟨fun h1 => by simp [h1] at h, fun h2 => by rw [(p2 x).mpr h2] at h; contradiction⟩
    · rintro ⟨h1, h2⟩
      rcases alt x with hx | hx | hx
      · exact (h1 hx).elim
      · exact (h2 hx).elim
      · exact quaternionOrderFourFromSquare hx
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.filter_congr (fun x _ => p1 x), filter_eq']
    simp
  · rw [Finset.filter_congr (fun x _ => p2 x), filter_eq']
    simp
  · rw [Finset.filter_congr (fun x _ => p4 x)]
    have filtered : ({x : TotientQ8 | x ≠ 1 ∧ x ≠ QuaternionGroup.a 2} : Finset _) =
        (univ.erase 1).erase (QuaternionGroup.a 2) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, and_true, mem_erase]
      exact and_comm
    rw [filtered]
    have hne : (QuaternionGroup.a 2 : TotientQ8) ≠ 1 := by decide
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
    rw [card_univ, QuaternionGroup.card]

section AlternatingFour

open Finset Subgroup Equiv Equiv.Perm

private abbrev TotientA4 := alternatingGroup (Fin 4)

-- grp.foundations.eg-q8-and-a4-by-cyclic-subgroups
theorem alternatingFourCycleTypes (x : TotientA4) :
    (x.val.cycleType = 0 ∨ x.val.cycleType = ({2, 2} : Multiset ℕ) ∨
      x.val.cycleType = ({3} : Multiset ℕ)) := by
  revert x
  decide

theorem alternatingFourOrderClasses :
    (#{x : TotientA4 | orderOf x = 1} = 1) ∧
    (#{x : TotientA4 | orderOf x = 2} = 3) ∧
    (#{x : TotientA4 | orderOf x = 3} = 8) := by
  have p1 (x : TotientA4) : orderOf x = 1 ↔ x.val.cycleType = 0 := by
    rw [cycleType_eq_zero, orderOf_eq_one_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have p2 (x : TotientA4) : orderOf x = 2 ↔ x.val.cycleType = ({2, 2} : Multiset ℕ) := by
    rw [← Subgroup.orderOf_coe x, ← lcm_cycleType]
    rcases alternatingFourCycleTypes x with h | h | h <;> rw [h] <;> decide
  have p3 (x : TotientA4) : orderOf x = 3 ↔ x.val.cycleType = ({3} : Multiset ℕ) := by
    rw [← Subgroup.orderOf_coe x, ← lcm_cycleType]
    rcases alternatingFourCycleTypes x with h | h | h <;> rw [h] <;> decide
  rw [Finset.filter_congr (fun x _ => p1 x), Finset.filter_congr (fun x _ => p2 x),
    Finset.filter_congr (fun x _ => p3 x)]
  decide

theorem alternatingFourFixedPointFibres (j : Fin 4) :
    (#{x : TotientA4 | x.val.cycleType = ({3} : Multiset ℕ) ∧ x.val j = j}) = 2 := by
  revert j
  decide

theorem alternatingFourThreeCycleUniqueFixedPoint (x : TotientA4)
    (hx : x.val.cycleType = ({3} : Multiset ℕ)) :
    ∃! j : Fin 4, x.val j = j := by
  simp only [ExistsUnique]
  revert x
  decide

theorem alternatingFourThreeCycleSquareInverse (x : TotientA4)
    (h : x.val.cycleType = ({3} : Multiset ℕ)) : x ^ 2 = x⁻¹ := by
  have ho : orderOf x = 3 := by rw [← Subgroup.orderOf_coe, ← lcm_cycleType, h]; decide
  have period : x ^ 3 = 1 := ho ▸ pow_orderOf_eq_one x
  apply mul_right_cancel (b := x)
  rw [← pow_succ, period, inv_mul_cancel]

end AlternatingFour

end Arche.Lessons.Foundations.GeneratorsAndTotient
