import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.OrderOfPower

open Subgroup

variable {G : Type*} [Group G]

private theorem powersOfMember (x y : G) (h : x ∈ zpowers y) : zpowers x ≤ zpowers y := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
  intro z hz
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hz
  exact mem_zpowers_iff.mpr ⟨k * j, zpow_mul y k j⟩

private theorem powersOfDivisor (g : G) (d k : ℤ) (hd : d ∣ k) : zpowers (g ^ k) ≤ zpowers (g ^ d) := by
  obtain ⟨q, rfl⟩ := hd
  exact powersOfMember _ _ (mem_zpowers_iff.mpr ⟨q, (zpow_mul g d q).symm⟩)

private theorem orderFormula (g : G) (finite : IsOfFinOrder g) (k : ℤ) :
    orderOf (g ^ k) = orderOf g / Int.gcd (orderOf g : ℤ) k := by
  rw [← orderOf_pow_natAbs, finite.orderOf_pow]
  rfl

-- grp.foundations.powers-of-a-power.proof-bezout
theorem powersByBezout (g : G) (n k : ℤ) (h : g ^ n = 1) :
    zpowers (g ^ k) = zpowers (g ^ (Int.gcd n k : ℤ)) := by
  refine le_antisymm (powersOfDivisor g _ _ (Int.gcd_dvd_right n k)) ?_
  apply powersOfMember
  apply mem_zpowers_iff.mpr
  refine ⟨Int.gcdB n k, ?_⟩
  calc
    (g ^ k) ^ Int.gcdB n k = (g ^ n) ^ Int.gcdA n k * (g ^ k) ^ Int.gcdB n k := by
      rw [h, one_zpow, one_mul]
    _ = g ^ (Int.gcd n k : ℤ) := by
      rw [Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]

private theorem gcdDvdOrder (n : ℕ) (k : ℤ) : Int.gcd (n : ℤ) k ∣ n := by
  exact_mod_cast Int.gcd_dvd_left (n : ℤ) k

private theorem divisorPowerCard (g : G) (finite : IsOfFinOrder g) (d : ℕ) (hd : d ∣ orderOf g) :
    Nat.card (zpowers (g ^ (d : ℤ))) = orderOf g / d := by
  rw [Nat.card_zpowers, zpow_natCast, finite.orderOf_pow, Nat.gcd_eq_right hd]

theorem powersByBezoutWithCard (g : G) (finite : IsOfFinOrder g) (k : ℤ) :
    let d := Int.gcd (orderOf g : ℤ) k
    zpowers (g ^ k) = zpowers (g ^ (d : ℤ)) ∧ Nat.card (zpowers (g ^ k)) = orderOf g / d := by
  have he := powersByBezout g (orderOf g : ℤ) k (by rw [zpow_natCast, pow_orderOf_eq_one])
  exact ⟨he, he ▸ divisorPowerCard g finite _ (gcdDvdOrder _ _)⟩

-- grp.foundations.powers-of-a-power.proof-count-the-powers
theorem powersByCounting (g : G) (finite : IsOfFinOrder g) (k : ℤ) :
    zpowers (g ^ k) = zpowers (g ^ (Int.gcd (orderOf g : ℤ) k : ℤ)) := by
  let d := Int.gcd (orderOf g : ℤ) k
  let S := zpowers (g ^ k)
  let T := zpowers (g ^ (d : ℤ))
  have sub : S ≤ T := powersOfDivisor g _ _ (Int.gcd_dvd_right _ _)
  have f : Finite T := finite_zpowers.mpr finite.zpow
  have hs : Nat.card S = orderOf g / d := by rw [Nat.card_zpowers, orderFormula g finite]
  have ht : Nat.card T = orderOf g / d := divisorPowerCard g finite _ (gcdDvdOrder _ _)
  have eq : (S : Set G) = T := by
    refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.finite_coe_iff.mp f)
    change Nat.card T ≤ Nat.card S
    rw [ht, hs]
  exact SetLike.coe_injective eq

theorem samePowersIffSameGcd (g : G) (finite : IsOfFinOrder g) (j k : ℤ) :
    zpowers (g ^ j) = zpowers (g ^ k) ↔ Int.gcd (orderOf g : ℤ) j = Int.gcd (orderOf g : ℤ) k := by
  constructor
  · intro h
    have counts := congrArg (fun S : Subgroup G => Nat.card S) h
    rw [(powersByBezoutWithCard g finite j).2, (powersByBezoutWithCard g finite k).2] at counts
    have nonzero := (ne_of_gt (orderOf_pos_iff.mpr finite))
    have hj := Nat.div_div_self (gcdDvdOrder (orderOf g) j) nonzero
    have hk := Nat.div_div_self (gcdDvdOrder (orderOf g) k) nonzero
    rw [counts, hk] at hj
    exact hj.symm
  · intro h
    rw [powersByBezout g (orderOf g : ℤ) j (by rw [zpow_natCast, pow_orderOf_eq_one]),
      powersByBezout g (orderOf g : ℤ) k (by rw [zpow_natCast, pow_orderOf_eq_one]), h]

theorem generatorIffCoprime (g : G) (finite : IsOfFinOrder g) (k : ℤ) :
    g ∈ zpowers (g ^ k) ↔ Int.gcd (orderOf g : ℤ) k = 1 := by
  have always : zpowers (g ^ k) ≤ zpowers g := powersOfMember _ _ (zpow_mem_zpowers _ _)
  have eqIff : g ∈ zpowers (g ^ k) ↔ zpowers (g ^ k) = zpowers g :=
    ⟨fun h => le_antisymm always (powersOfMember _ _ h),
      fun h => h.symm ▸ mem_zpowers g⟩
  rw [eqIff]
  conv_lhs => rhs; rw [← zpow_one g]
  rw [samePowersIffSameGcd g finite, Int.gcd_one_right]

theorem inversePowers (g : G) : zpowers g⁻¹ = zpowers g := by
  ext x
  rw [mem_zpowers_iff, mem_zpowers_iff]
  constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨-k, by simp only [inv_zpow, zpow_neg, inv_inv]⟩

-- grp.foundations.roots-of-identity-among-powers.proof-count-multiples
theorem rootsByDivisibility (g : G) (d n' m' : ℤ) (hd : 0 < d)
    (period : (orderOf g : ℤ) = d * n') (coprime : Int.gcd n' m' = 1) (j : ℤ) :
    (g ^ j) ^ (d * m') = 1 ↔ n' ∣ j := by
  rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, period]
  constructor
  · rintro ⟨q, hq⟩
    have he : d * (j * m') = d * (n' * q) := by
      calc
        d * (j * m') = j * (d * m') := by ring
        _ = d * (n' * q) := by rw [hq, mul_assoc]
    have div : n' ∣ j * m' := ⟨q, mul_left_cancel₀ (ne_of_gt hd) he⟩
    exact Int.dvd_of_dvd_mul_left_of_gcd_one div coprime
  · rintro ⟨q, rfl⟩
    exact ⟨q * m', by ring⟩

theorem rootIndicesByCounting (d n' j : ℤ) (hn' : 0 < n') :
    (0 ≤ j ∧ j < d * n' ∧ n' ∣ j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i < d ∧ j = i * n' := by
  constructor
  · rintro ⟨j0, jn, i, rfl⟩
    refine ⟨i, ?_, ?_, mul_comm ..⟩
    · exact nonneg_of_mul_nonneg_right j0 hn'
    · apply lt_of_mul_lt_mul_left _ (le_of_lt hn')
      simpa only [mul_comm n' d] using jn
  · rintro ⟨i, hi, hid, rfl⟩
    exact ⟨mul_nonneg hi hn'.le, mul_lt_mul_of_pos_right hid hn', ⟨i, mul_comm ..⟩⟩

-- grp.foundations.roots-of-identity-among-powers.proof-reduce-to-a-divisor
theorem rootsByReducingExponent (g : G) (m : ℤ) (x : G) (hx : x ∈ zpowers g) :
    x ^ m = 1 ↔ x ^ (Int.gcd m (orderOf g : ℤ) : ℤ) = 1 := by
  have hperiod : x ^ (orderOf g : ℤ) = 1 := by
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
    rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  constructor
  · intro h
    rw [Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, h, hperiod, one_zpow, one_zpow, mul_one]
  · intro h
    obtain ⟨q, hq⟩ := Int.gcd_dvd_left m (orderOf g : ℤ)
    rw [hq, zpow_mul, h, one_zpow]

theorem rootsOfDivisor (g : G) (d n' : ℤ) (hd : 0 < d)
    (period : (orderOf g : ℤ) = d * n') (x : G) (hx : x ∈ zpowers g) :
    x ^ d = 1 ↔ x ∈ zpowers (g ^ n') := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
    rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, period] at h
    obtain ⟨q, hq⟩ := h
    have hmul : d * j = d * (n' * q) := by rw [mul_comm d j, hq, mul_assoc]
    have hj := mul_left_cancel₀ (ne_of_gt hd) hmul
    exact mem_zpowers_iff.mpr ⟨q, by rw [← zpow_mul, ← hj]⟩
  · intro h
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp h
    have power : (g ^ n') ^ d = 1 := by
      rw [← zpow_mul, mul_comm n' d, ← period, zpow_natCast, pow_orderOf_eq_one]
    rw [← zpow_mul, mul_comm i d, zpow_mul, power, one_zpow]

private theorem gcdPositive (g : G) (finite : IsOfFinOrder g) (m : ℤ) :
    0 < Int.gcd (orderOf g : ℤ) m := by
  rw [Int.gcd_def, Int.natAbs_natCast]
  exact Nat.gcd_pos_of_pos_left _ (orderOf_pos_iff.mpr finite)

private theorem splitOrderByGcd (g : G) (m : ℤ) :
    (orderOf g : ℤ) =
      (Int.gcd (orderOf g : ℤ) m : ℤ) * ((orderOf g / Int.gcd (orderOf g : ℤ) m : ℕ) : ℤ) := by
  exact_mod_cast (Nat.mul_div_cancel' (gcdDvdOrder (orderOf g) m)).symm

theorem rootsAmongPowersByReduction (g : G) (finite : IsOfFinOrder g) (m : ℤ) :
    let d := Int.gcd (orderOf g : ℤ) m
    let h := g ^ (orderOf g / d)
    {x : G | x ∈ zpowers g ∧ x ^ m = 1} = (zpowers h : Set G) ∧ orderOf h = d := by
  dsimp only
  let d := Int.gcd (orderOf g : ℤ) m
  let e := orderOf g / d
  change {x : G | x ∈ zpowers g ∧ x ^ m = 1} = (zpowers (g ^ e) : Set G) ∧ orderOf (g ^ e) = d
  have hd : 0 < (d : ℤ) := by exact_mod_cast gcdPositive g finite m
  have hsub : zpowers (g ^ e) ≤ zpowers g :=
    powersOfMember _ _ (by rw [← zpow_natCast]; exact zpow_mem_zpowers _ _)
  have reduce (x : G) (hx : x ∈ zpowers g) :
      x ^ m = 1 ↔ x ∈ zpowers (g ^ e) := by
    rw [← zpow_natCast]
    have h := rootsByReducingExponent g m x hx
    rw [Int.gcd_comm m (orderOf g : ℤ)] at h
    exact h.trans (rootsOfDivisor g d e hd (splitOrderByGcd g m) x hx)
  constructor
  · ext x
    exact ⟨fun hx => (reduce x hx.1).mp hx.2, fun hx => ⟨hsub hx, (reduce x (hsub hx)).mpr hx⟩⟩
  · rw [finite.orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (gcdDvdOrder (orderOf g) m))]
    exact Nat.div_div_self (gcdDvdOrder (orderOf g) m) (ne_of_gt (orderOf_pos_iff.mpr finite))

theorem rootIndicesOfFiniteOrder (g : G) (finite : IsOfFinOrder g) (m j : ℤ)
    (hj : 0 ≤ j) (hjn : j < (orderOf g : ℤ)) :
    let d := Int.gcd (orderOf g : ℤ) m
    let e := orderOf g / d
    (g ^ j) ^ m = 1 ↔ ∃ i : ℤ, 0 ≤ i ∧ i < (d : ℤ) ∧ j = i * (e : ℤ) := by
  dsimp only
  let n := orderOf g
  let d := Int.gcd (n : ℤ) m
  let e := n / d
  have hd : 0 < (d : ℤ) := by exact_mod_cast gcdPositive g finite m
  have split : (n : ℤ) = (d : ℤ) * (e : ℤ) := splitOrderByGcd g m
  have he : 0 < (e : ℤ) := by
    apply pos_of_mul_pos_right _ hd.le
    rw [← split]
    exact_mod_cast orderOf_pos_iff.mpr finite
  have hm : m = (d : ℤ) * (m / d) := by
    rw [mul_comm, Int.ediv_mul_cancel (Int.gcd_dvd_right (n : ℤ) m)]
  have he' : (e : ℤ) = (n : ℤ) / (d : ℤ) := by
    calc
      (e : ℤ) = ((d : ℤ) * (e : ℤ)) / (d : ℤ) := (Int.mul_ediv_cancel_left _ (ne_of_gt hd)).symm
      _ = (n : ℤ) / (d : ℤ) := by rw [← split]
  have hc : Int.gcd (e : ℤ) (m / d) = 1 := by
    rw [he']
    exact Int.gcd_ediv_gcd_ediv_gcd (by exact_mod_cast hd)
  have iffDvd : (g ^ j) ^ m = 1 ↔ (e : ℤ) ∣ j := by
    have H := rootsByDivisibility g d e (m / d) hd split hc j
    rw [← hm] at H
    exact H
  have bound : j < (d : ℤ) * (e : ℤ) := by rw [← split]; exact hjn
  exact iffDvd.trans ⟨fun h => (rootIndicesByCounting _ _ _ he).mp ⟨hj, bound, h⟩,
    fun h => ((rootIndicesByCounting _ _ _ he).mpr h).2.2⟩

-- grp.foundations.order-of-power-infinite.proof-distinct-powers
theorem infinitePowerOrder (g : G) (hg : orderOf g = 0) (k : ℤ) (hk : k ≠ 0) :
    orderOf (g ^ k) = 0 := by
  by_contra h
  have he : (g ^ k) ^ (orderOf (g ^ k) : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
  rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hg, Nat.cast_zero, zero_dvd_iff] at he
  exact h (Int.natCast_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk))

theorem sameInfinitePowers (g : G) (hg : orderOf g = 0) (j k : ℤ) :
    zpowers (g ^ j) = zpowers (g ^ k) ↔ j = k ∨ j = -k := by
  constructor
  · intro he
    have hj : g ^ j ∈ zpowers (g ^ k) := he ▸ mem_zpowers _
    have hk : g ^ k ∈ zpowers (g ^ j) := he.symm ▸ mem_zpowers _
    obtain ⟨a, ha⟩ := mem_zpowers_iff.mp hj
    obtain ⟨b, hb⟩ := mem_zpowers_iff.mp hk
    have injective : Function.Injective (fun n : ℤ => g ^ n) := by
      intro i l eq
      change g ^ i = g ^ l at eq
      have zero : g ^ (i - l) = 1 := by rw [zpow_sub, eq, mul_inv_cancel]
      rw [← orderOf_dvd_iff_zpow_eq_one, hg, Nat.cast_zero, zero_dvd_iff] at zero
      omega
    rw [← zpow_mul] at ha hb
    have hja : k * a = j := injective ha
    have hkb : j * b = k := injective hb
    by_cases zero : j = 0
    · left
      rw [zero, zero_mul] at hkb
      omega
    · have hprod : (1 : ℤ) = b * a := by
        apply mul_left_cancel₀ zero
        rw [← mul_assoc, hkb, hja, mul_one]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm a b, ← hprod] : a * b = 1) with rfl | rfl
      · left; simpa only [mul_one] using hja.symm
      · right; simpa only [mul_neg, mul_one] using hja.symm
  · rintro (rfl | rfl)
    · rfl
    · rw [zpow_neg, inversePowers]

theorem infiniteGenerator (g : G) (hg : orderOf g = 0) (k : ℤ) :
    g ∈ zpowers (g ^ k) ↔ k = 1 ∨ k = -1 := by
  have always : zpowers (g ^ k) ≤ zpowers g := powersOfMember _ _ (zpow_mem_zpowers _ _)
  have eqIff : g ∈ zpowers (g ^ k) ↔ zpowers (g ^ k) = zpowers g :=
    ⟨fun h => le_antisymm always (powersOfMember _ _ h),
      fun h => h.symm ▸ mem_zpowers g⟩
  rw [eqIff]
  conv_lhs => rhs; rw [← zpow_one g]
  exact sameInfinitePowers g hg k 1

-- grp.foundations.order-divides-group-order.proof-cycles-of-translation
open Finset in
theorem orderDvdCardByCycles [Fintype G] (g : G) : orderOf g ∣ Fintype.card G := by
  classical
  let rightMultiply (x : G) : G ↪ G :=
    ⟨fun y => y * x, fun a b => mul_right_cancel⟩
  let orbit (x : G) := (zpowers g : Set G).toFinset.map (rightMultiply x)
  let orbits := (univ : Finset G).image orbit
  have memOrbit (y x : G) : y ∈ orbit x ↔ ∃ i : ℤ, g ^ i * x = y := by
    change y ∈ (zpowers g : Set G).toFinset.map (rightMultiply x) ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (Set.mem_toFinset.mp hz)
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨g ^ i, Set.mem_toFinset.mpr (zpow_mem_zpowers _ _), rfl⟩
  have shift (x y : G) (i j : ℤ) (meet : g ^ i * x = g ^ j * y) : y = g ^ (i - j) * x := by
    have pulled := congrArg (fun z => g ^ (-j) * z) meet
    rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
      neg_add_eq_sub] at pulled
    exact pulled.symm
  have includeOrbit (x y : G) (i j : ℤ) (meet : g ^ i * x = g ^ j * y) : orbit y ⊆ orbit x := by
    intro w hw
    obtain ⟨l, rfl⟩ := (memOrbit w y).mp hw
    apply (memOrbit _ _).mpr
    exact ⟨l + (i - j), by rw [shift x y i j meet, zpow_add, mul_assoc]⟩
  have separated : (orbits : Set (Finset G)).PairwiseDisjoint id := by
    intro A hA B hB different
    change A ∈ orbits at hA
    change B ∈ orbits at hB
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    obtain ⟨y, _, rfl⟩ := mem_image.mp hB
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i, hi⟩ := (memOrbit w x).mp hw
    obtain ⟨j, hj⟩ := (memOrbit w y).mp hw'
    have meet := hi.trans hj.symm
    exact different (Subset.antisymm (includeOrbit y x j i meet.symm) (includeOrbit x y i j meet))
  have covers : orbits.biUnion id = (univ : Finset G) := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨orbit x, mem_image.mpr ⟨x, mem_univ _, rfl⟩,
      (memOrbit x x).mpr ⟨0, by rw [zpow_zero, one_mul]⟩⟩
  have size (s : Finset G) (hs : s ∈ orbits) : s.card = orderOf g := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    change ((zpowers g : Set G).toFinset.map (rightMultiply x)).card = orderOf g
    rw [card_map, ← Set.ncard_eq_toFinset_card']
    exact Nat.card_zpowers g
  refine ⟨orbits.card, ?_⟩
  rw [← card_univ, ← covers, card_biUnion separated]
  change (∑ s ∈ orbits, s.card) = _
  rw [sum_congr rfl fun s hs => size s hs, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

-- grp.foundations.order-divides-group-order.proof-product-of-all-elements
open Finset in
theorem orderDvdCardByProduct {A : Type*} [CommGroup A] [Fintype A] (g : A) :
    orderOf g ∣ Fintype.card A := by
  classical
  let l (x : A) := g * x
  have bij : Function.Bijective l := by
    refine ⟨fun x y h => mul_left_cancel h, fun y => ⟨g⁻¹ * y, ?_⟩⟩
    change g * (g⁻¹ * y) = y
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  let P := ∏ x : A, x
  have reorder : (∏ x : A, g * x) = P :=
    Fintype.prod_bijective l bij (fun x => g * x) (fun x => x) (fun _ => rfl)
  have gather : (∏ x : A, g * x) = g ^ (Fintype.card A) * P := by
    rw [prod_mul_distrib, prod_const, card_univ]
  have h : g ^ (Fintype.card A) * P = 1 * P := by rw [one_mul, ← gather, reorder]
  exact orderOf_dvd_of_pow_eq_one (mul_right_cancel h)

-- grp.foundations.unique-involution-central.proof-conjugate-has-the-same-order
theorem uniqueInvolutionCentral (t x : G) (ht : orderOf t = 2)
    (unique : ∀ y : G, orderOf y = 2 → y = t) : x * t = t * x := by
  have hc : orderOf (x * t * x⁻¹) = 2 := by
    change orderOf ((MulAut.conj x) t) = 2
    exact (orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective t).trans ht
  have he := congrArg (fun y => y * x) (unique _ hc)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he

section Examples

-- grp.foundations.pair-orders-of-powers-mod-12-and-mod-13
example : (List.range 12).map (fun n => (2 : ZMod 13) ^ n) =
      [1,2,4,8,3,6,12,11,9,5,10,7] ∧ (2 : ZMod 13) ^ (12 : ℕ) = 1 ∧
    (List.range 3).map (fun n => (9 : ZMod 13) ^ (n + 1)) = [9,3,1] ∧
    (List.range 4).map (fun n => (5 : ZMod 13) ^ (n + 1)) = [5,12,8,1] ∧
    (List.range 4).map (fun n => (8 : ZMod 13) ^ (n + 1)) = [8,12,5,1] := by decide

example : (8 : ZMod 12) + 8 = 4 ∧ (8 : ZMod 12) + 8 + 8 = 0 ∧
    (4 : ZMod 12) + 4 = 8 ∧ (4 : ZMod 12) + 4 + 4 = 0 := by decide

-- grp.foundations.eg-powers-of-an-element-of-order-100
theorem recoverFifthPower (g : G) (hg : g ^ (100 : ℤ) = 1) : g ^ (5 : ℤ) = (g ^ (35 : ℤ)) ^ (3 : ℤ) := by
  calc
    g ^ (5 : ℤ) = g ^ ((35 : ℤ) * 3 + 100 * -1) := by rfl
    _ = (g ^ (35 : ℤ)) ^ (3 : ℤ) * (g ^ (100 : ℤ)) ^ (-1 : ℤ) := by
      rw [zpow_add, zpow_mul, zpow_mul]
    _ = (g ^ (35 : ℤ)) ^ (3 : ℤ) := by rw [hg, one_zpow, mul_one]

example : (List.range 100).filter (fun k => Nat.gcd 100 k = 10) = [10,30,70,90] ∧
    (List.range 100).filter (fun k => 100 ∣ 15 * k) = [0,20,40,60,80] ∧
    ((List.range 100).filter (fun k => Nat.gcd 100 k = 1)).length = 40 := by decide

-- grp.foundations.eg-translation-by-8-modulo-12
example : (List.range 4).map (fun i => (List.range 3).map (fun k => (i : ZMod 12) + k • (8 : ZMod 12))) =
    [[0,8,4],[1,9,5],[2,10,6],[3,11,7]] := by decide

open Equiv in
private def c : Perm (Fin 3) := swap 0 1 * swap 1 2
open Equiv in
private def a : Perm (Fin 3) := swap 0 1

-- grp.foundations.eg-cycles-of-left-multiplication-in-s3
example : (∀ x, (c * a) x = (![2, 1, 0] x : Fin 3)) ∧
    (∀ x, (c ^ (2 : ℕ) * a) x = (![0, 2, 1] x : Fin 3)) ∧
    (∀ x, (a * c) x = (![0, 2, 1] x : Fin 3)) ∧
    (∀ x, (a * c ^ (2 : ℕ)) x = (![2, 1, 0] x : Fin 3)) ∧
    (∀ x, (c ^ (3 : ℕ)) x = x ∧ (a ^ (2 : ℕ)) x = x) := by decide

-- grp.foundations.eg-powers-of-two-in-the-rationals
example (k : ℕ) (hk : k ≠ 0) : (1 : ℚ) < 2 ^ k := by
  have step (i : ℕ) : (1 : ℚ) < 2 ^ (i + 1) := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ]
      linarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact step i

-- grp.foundations.false-order-of-power-is-quotient
-- grp.foundations.false-order-of-root
-- grp.foundations.false-same-order-same-power
example : (List.range 4).map (fun k => k • (1 : ZMod 4)) = [0,1,2,3] ∧
    (2 : ℕ) • (2 : ZMod 4) = 0 ∧ (2 : ZMod 4) ≠ 0 ∧
    (List.range 3).map (fun k => k • (2 : ZMod 3)) = [0,2,1] ∧
    (3 : ℕ) • (2 : ZMod 3) = 0 ∧ (5 : ℕ) • (2 : ZMod 5) = 0 ∧
    (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 := by decide

-- grp.foundations.false-product-of-finite-orders-finite
open Matrix in
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,-1]
    A ^ (4 : ℕ) = 1 ∧ C ^ (2 : ℕ) = !![-1,-1;1,0] ∧ C ^ (3 : ℕ) = 1 ∧
      A * C = !![1,1;0,1] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example (x : ℝ) : -(-x) = x ∧ 1 - (1 - x) = x ∧ -(1 - x) = x - 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

-- grp.foundations.false-power-of-size-is-neutral-in-a-monoid
example (m : ℕ) : (0 : ZMod 2) ^ (m + 1) ≠ 1 := by rw [zero_pow (by omega)]; decide

-- grp.foundations.false-solutions-of-x-to-the-m-count-gcd
example :
    ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter (fun x => x + x = 0)).card = 4 ∧
    Nat.gcd 2 4 = 2 := by decide

-- x.grp.foundations.order-of-power.01 and .03
example : ([14, -25, 45, 59, 0] : List ℤ).map (fun k => 60 / Int.gcd 60 k) = [30,12,4,60,1] ∧
    (List.range 60).filter (fun k => k.gcd 60 = 5) = [5,25,35,55] ∧
    (List.range 24).filter (fun k => (24 : ℤ) ∣ (k : ℤ) * 9) = [0,8,16] ∧
    (List.range 24).filter (fun k => (24 : ℤ) ∣ (k : ℤ) * 16) = [0,3,6,9,12,15,18,21] ∧
    (List.range 24).filter (fun k => (24 : ℤ) ∣ (k : ℤ) * -10) = [0,12] := by decide

-- x.grp.foundations.order-of-power.07(a,c,d)
example : (3 : ZMod 17) ^ (2 : ℕ) = 9 ∧ (3 : ZMod 17) ^ (4 : ℕ) = 13 ∧
    (3 : ZMod 17) ^ (8 : ℕ) = 16 ∧ (3 : ZMod 17) ^ (16 : ℕ) = 1 ∧
    (List.range 4).map (fun k => (13 : ZMod 17) ^ k) = [1,13,16,4] ∧
    ((List.range 16).filter (fun k => Nat.gcd 16 k = 2)).map (fun k => (3 : ZMod 17) ^ k)
      = [9,15,8,2] := by decide

-- x.grp.foundations.order-of-power.11(c,d)
example : (3 : ZMod 7) ^ (100 : ℕ) = 4 ∧ (7 : ZMod 100) ^ (2026 : ℕ) = 49 := by
  have h3 : (3 : ZMod 7) ^ (6 : ℕ) = 1 := by decide
  have h7 : (7 : ZMod 100) ^ (4 : ℕ) = 1 := by decide
  constructor
  · calc
      (3 : ZMod 7) ^ (100 : ℕ) = (3 : ZMod 7) ^ (6 * 16 + 4 : ℕ) := by rfl
      _ = 4 := by rw [pow_add, pow_mul, h3, one_pow, one_mul]; decide
  · calc
      (7 : ZMod 100) ^ (2026 : ℕ) = (7 : ZMod 100) ^ (4 * 506 + 2 : ℕ) := by rfl
      _ = 49 := by rw [pow_add, pow_mul, h7, one_pow, one_mul]; decide

-- x.grp.foundations.order-of-power.20, sample fibres
example :
    (List.range 12).filter (fun k => 8 * k % 12 = 0) = [0,3,6,9] ∧
    (List.range 12).filter (fun k => 8 * k % 12 = 8) = [1,4,7,10] ∧
    (List.range 12).filter (fun k => 8 * k % 12 = 4) = [2,5,8,11] := by decide

end Examples

section Exercises

-- x.grp.foundations.order-of-power.10(b)
theorem commuteIfCoprimePowerCommutes (a b : G) (finite : IsOfFinOrder a) (k : ℤ)
    (coprime : Int.gcd (orderOf a : ℤ) k = 1) (h : a ^ k * b = b * a ^ k) : a * b = b * a := by
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp ((generatorIffCoprime a finite k).mpr coprime)
  have hc : Commute (a ^ k) b := h
  have hp := (hc.zpow_left j).eq
  rwa [hj] at hp

-- x.grp.foundations.order-of-power.16(a)
theorem commutingProductBound (a b : G) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (commute : Commute a b) : orderOf (a * b) ≤ orderOf a * orderOf b := by
  have e : (a * b) ^ (orderOf a * orderOf b) = 1 := by
    rw [commute.mul_pow]
    have left : a ^ (orderOf a * orderOf b) = 1 := by rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have right : b ^ (orderOf a * orderOf b) = 1 := by
      rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    rw [left, right, one_mul]
  exact Nat.le_of_dvd (mul_pos (orderOf_pos_iff.mpr ha) (orderOf_pos_iff.mpr hb))
    (orderOf_dvd_of_pow_eq_one e)

-- x.grp.foundations.order-of-power.19(d)
theorem reverseProductOfInvolutions (a b : G) (ha : a * a = 1) (hb : b * b = 1) :
    b * a = (a * b)⁻¹ ∧ a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  have ha' := inv_eq_of_mul_eq_one_right ha
  have hb' := inv_eq_of_mul_eq_one_right hb
  have reverse : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, ha', hb']
  refine ⟨reverse.symm, ?_⟩
  rw [← mul_assoc, ha, one_mul, ha', reverse]

-- x.grp.foundations.order-of-power.20, possible values
theorem powerRangeWithinPowers (g : G) (finite : IsOfFinOrder g) (k : ℤ) :
    {x : G | ∃ y ∈ zpowers g, y ^ k = x} =
      (zpowers (g ^ (Int.gcd (orderOf g : ℤ) k : ℤ)) : Set G) := by
  rw [← powersByCounting g finite k]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
    exact mem_zpowers_iff.mpr ⟨j, by rw [← zpow_mul, ← zpow_mul, mul_comm]⟩
  · intro hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
    exact ⟨g ^ j, zpow_mem_zpowers _ _, by rw [← zpow_mul, ← zpow_mul, mul_comm]⟩

private theorem powersCommute (g x y : G) (hx : x ∈ zpowers g) (hy : y ∈ zpowers g) :
    Commute x y := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
  exact (Commute.refl g).zpow_zpow i j

-- x.grp.foundations.order-of-power.20, the bijection z ↦ z y₀ on a fibre
def powerFibreEquivalence (g y₀ : G) (hy : y₀ ∈ zpowers g) (k : ℤ) :
    {z : G // z ∈ zpowers g ∧ z ^ k = 1} ≃
      {y : G // y ∈ zpowers g ∧ y ^ k = y₀ ^ k} where
  toFun z := ⟨z.val * y₀, mul_mem z.property.1 hy, by
    rw [(powersCommute g z.val y₀ z.property.1 hy).mul_zpow, z.property.2, one_mul]⟩
  invFun y := ⟨y.val * y₀⁻¹, mul_mem y.property.1 (inv_mem hy), by
    rw [(powersCommute g y.val y₀⁻¹ y.property.1 (inv_mem hy)).mul_zpow, y.property.2, inv_zpow,
      mul_inv_cancel]⟩
  left_inv z := Subtype.ext (by
    change (z.val * y₀) * y₀⁻¹ = z.val
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv y := Subtype.ext (by
    change (y.val * y₀⁻¹) * y₀ = y.val
    rw [mul_assoc, inv_mul_cancel, mul_one])

theorem powerFibreCount (g y₀ : G) (hy : y₀ ∈ zpowers g) (finite : IsOfFinOrder g) (k : ℤ) :
    Nat.card {y : G // y ∈ zpowers g ∧ y ^ k = y₀ ^ k} = Int.gcd (orderOf g : ℤ) k := by
  rw [← Nat.card_congr (powerFibreEquivalence g y₀ hy k)]
  let d := Int.gcd (orderOf g : ℤ) k
  let h := g ^ (orderOf g / d)
  have eq := (rootsAmongPowersByReduction g finite k).1
  change Nat.card {z : G // z ∈ {x : G | x ∈ zpowers g ∧ x ^ k = 1}} = d
  rw [eq]
  exact (Nat.card_zpowers h).trans (rootsAmongPowersByReduction g finite k).2

end Exercises

end Arche.Lessons.Foundations.OrderOfPower
