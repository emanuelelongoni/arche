import Mathlib

namespace Arche.Lessons.Cosets.Lagrange

open Subgroup MulOpposite
open scoped Pointwise BigOperators

variable {G : Type*} [Group G]

private theorem partitionCount {X I : Type*} [Finite X] [Finite I]
    (label : X → I) (s : ℕ) (sizes : ∀ i, Nat.card {x : X // label x = i} = s) :
    Nat.card X = Nat.card I * s := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Fintype {x : X // label x = i} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card X = Fintype.card (Σ i : I, {x : X // label x = i}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv label).symm
    _ = ∑ i : I, Fintype.card {x : X // label x = i} := Fintype.card_sigma
    _ = ∑ _ : I, s := by simp only [← Nat.card_eq_fintype_card, sizes]
    _ = _ := by simp

def LeftClasses (H : Subgroup G) := Set.range (fun a : G => a • (H : Set G))
def RightClasses (H : Subgroup G) := Set.range (fun a : G => op a • (H : Set G))

private def leftLabel (H : Subgroup G) (a : G) : LeftClasses H :=
    ⟨a • (H : Set G), ⟨a, rfl⟩⟩

private def rightLabel (H : Subgroup G) (a : G) : RightClasses H :=
    ⟨op a • (H : Set G), ⟨a, rfl⟩⟩

private theorem leftFibreIsCoset (H : Subgroup G) (S : LeftClasses H) (a : G) :
    leftLabel H a = S ↔ a ∈ S.val := by
  obtain ⟨b, hb⟩ := S.property
  change b • (H : Set G) = S.val at hb
  constructor
  · intro h
    exact (congrArg Subtype.val h) ▸ mem_own_leftCoset H.toSubmonoid a
  · intro h
    have mem : a ∈ b • (H : Set G) := hb.symm ▸ h
    apply Subtype.ext
    change a • (H : Set G) = S.val
    exact ((leftCoset_eq_iff H).mpr ((mem_leftCoset_iff b).mp mem)).symm.trans hb

private theorem rightFibreIsCoset (H : Subgroup G) (S : RightClasses H) (a : G) :
    rightLabel H a = S ↔ a ∈ S.val := by
  obtain ⟨b, hb⟩ := S.property
  change op b • (H : Set G) = S.val at hb
  constructor
  · intro h
    exact (congrArg Subtype.val h) ▸ mem_own_rightCoset H.toSubmonoid a
  · intro h
    have mem : a ∈ op b • (H : Set G) := hb.symm ▸ h
    apply Subtype.ext
    change op a • (H : Set G) = S.val
    exact ((rightCoset_eq_iff H).mpr ((mem_rightCoset_iff b).mp mem)).symm.trans hb

private theorem classCountsFromProducts [Finite G] (H : Subgroup G)
    (left : Nat.card G = Nat.card (LeftClasses H) * Nat.card H)
    (right : Nat.card G = Nat.card (RightClasses H) * Nat.card H) :
    Nat.card G = Nat.card (LeftClasses H) * Nat.card H ∧ Nat.card H ∣ Nat.card G ∧
      Nat.card (LeftClasses H) = Nat.card G / Nat.card H ∧
      Nat.card (RightClasses H) = Nat.card G / Nat.card H := by
  have pos : 0 < Nat.card H := Nat.card_pos
  refine ⟨left, ⟨Nat.card (LeftClasses H), left.trans (mul_comm _ _)⟩, ?_, ?_⟩
  · rw [left, Nat.mul_div_cancel _ pos]
  · rw [right, Nat.mul_div_cancel _ pos]

-- grp.cosets.lagrange.proof-cosets-equal-size
theorem lagrangeByEqualBlocks [Finite G] (H : Subgroup G) :
    Nat.card G = Nat.card (LeftClasses H) * Nat.card H ∧ Nat.card H ∣ Nat.card G ∧
      Nat.card (LeftClasses H) = Nat.card G / Nat.card H ∧
      Nat.card (RightClasses H) = Nat.card G / Nat.card H := by
  apply classCountsFromProducts H
  · apply partitionCount (leftLabel H)
    intro S
    obtain ⟨a, ha⟩ := S.property
    change a • (H : Set G) = S.val at ha
    calc Nat.card {x : G // leftLabel H x = S} = Nat.card S.val :=
          Nat.card_congr (Equiv.subtypeEquivRight (leftFibreIsCoset H S))
      _ = Nat.card ↥(a • (H : Set G)) := by rw [ha]
      _ = Nat.card H := Nat.card_congr (H.leftCosetEquivSubgroup a)
  · apply partitionCount (rightLabel H)
    intro S
    obtain ⟨a, ha⟩ := S.property
    change op a • (H : Set G) = S.val at ha
    calc Nat.card {x : G // rightLabel H x = S} = Nat.card S.val :=
          Nat.card_congr (Equiv.subtypeEquivRight (rightFibreIsCoset H S))
      _ = Nat.card ↥(op a • (H : Set G)) := by rw [ha]
      _ = Nat.card H := Nat.card_congr (H.rightCosetEquivSubgroup a)

private theorem orbitStabiliserCountByFibres {M X : Type*} [Group M] [Finite M] [MulAction M X] (a : X) :
    Nat.card M = Nat.card (MulAction.orbit M a) * Nat.card (MulAction.stabilizer M a) := by
  classical
  let f (m : M) : MulAction.orbit M a := ⟨m • a, MulAction.mem_orbit _ m⟩
  have : Finite (MulAction.orbit M a) := Finite.finite_mulAction_orbit a
  apply partitionCount f
  intro x
  obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp x.property
  let identify : {u : M // f u = x} ≃ MulAction.stabilizer M a :=
    { toFun := fun u => ⟨m⁻¹ * u.val, by
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        have e : u.val • a = x.val := congrArg Subtype.val u.property
        rw [e, ← hm, inv_smul_smul]⟩
      invFun := fun u => ⟨m * u.val, Subtype.ext (by
        change (m * u.val) • a = x.val
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp u.property, hm])⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  exact Nat.card_congr identify

private theorem inverseLeftClass (H : Subgroup G) (a : G) :
    (a • (H : Set G))⁻¹ = op a⁻¹ • (H : Set G) := by
  ext x
  rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv]
  constructor
  · intro h
    simpa using H.inv_mem h
  · intro h
    simpa using H.inv_mem h

private theorem inverseRightClass (H : Subgroup G) (a : G) :
    (op a • (H : Set G))⁻¹ = a⁻¹ • (H : Set G) := by
  ext x
  rw [Set.mem_inv, mem_rightCoset_iff, mem_leftCoset_iff, inv_inv]
  constructor
  · intro h
    simpa using H.inv_mem h
  · intro h
    simpa using H.inv_mem h

private def invertClasses (H : Subgroup G) : LeftClasses H ≃ RightClasses H where
  toFun S := ⟨S.val⁻¹, by
    obtain ⟨a, ha⟩ := S.property
    exact ⟨a⁻¹, (inverseLeftClass H a).symm.trans (congrArg Inv.inv ha)⟩⟩
  invFun S := ⟨S.val⁻¹, by
    obtain ⟨a, ha⟩ := S.property
    exact ⟨a⁻¹, (inverseRightClass H a).symm.trans (congrArg Inv.inv ha)⟩⟩
  left_inv S := Subtype.ext (inv_inv S.val)
  right_inv S := Subtype.ext (inv_inv S.val)

-- grp.cosets.lagrange.proof-action-on-the-coset-space
theorem byCosetAction [Finite G] (H : Subgroup G) :
    Equivalence (fun a b : G => a⁻¹ * b ∈ H) ∧
    (∀ a b : G, a⁻¹ * b ∈ H ↔ a • (H : Set G) = b • (H : Set G)) ∧
    (∀ a : G, {b : G | a⁻¹ * b ∈ H} = a • (H : Set G)) ∧
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H ∧ Nat.card H ∣ Nat.card G ∧
    Nat.card (G ⧸ H) = Nat.card G / Nat.card H ∧
    Nat.card (RightClasses H) = Nat.card G / Nat.card H := by
  have criterion (a b : G) : a⁻¹ * b ∈ H ↔ a • (H : Set G) = b • (H : Set G) :=
    (leftCoset_eq_iff H).symm
  have eqv : Equivalence (fun a b : G => a⁻¹ * b ∈ H) := by
    simp_rw [criterion]
    exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  refine ⟨eqv, criterion, fun a => Set.ext fun b => (mem_leftCoset_iff _).symm, ?_⟩
  let c : G ⧸ H := QuotientGroup.mk (1 : G)
  have full : MulAction.orbit G c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g, ?_⟩
    change ((g*1 : G) : G ⧸ H) = QuotientGroup.mk g
    rw [mul_one]
  have fixed : MulAction.stabilizer G c = H := by
    ext g
    change ((g*1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ _
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]
  have total := orbitStabiliserCountByFibres (M := G) c
  rw [fixed, full, Nat.card_congr (Equiv.Set.univ _)] at total
  have quotient : Nat.card (G ⧸ H) = Nat.card G / Nat.card H := by
    rw [total, Nat.mul_div_cancel _ Nat.card_pos]
  refine ⟨total, ⟨_,total.trans (mul_comm _ _)⟩, quotient, ?_⟩
  let f : G ⧸ H → LeftClasses H := Quotient.lift (leftLabel H) (fun _ _ he =>
    Subtype.ext ((criterion _ _).mp (QuotientGroup.leftRel_apply.mp he)))
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂' a b ?_
      intro u v he
      exact QuotientGroup.eq.mpr ((criterion u v).mpr (congrArg Subtype.val he))
    · rintro ⟨_,a,rfl⟩
      exact ⟨QuotientGroup.mk a,rfl⟩
  exact (Nat.card_congr ((Equiv.ofBijective f bij).trans (invertClasses H))).symm.trans quotient

-- grp.cosets.lagrange.proof-free-action
theorem lagrangeByFreeLeftAction [Finite G] (H : Subgroup G) :
    Nat.card G = Nat.card (LeftClasses H) * Nat.card H ∧ Nat.card H ∣ Nat.card G ∧
      Nat.card (LeftClasses H) = Nat.card G / Nat.card H ∧
      Nat.card (RightClasses H) = Nat.card G / Nat.card H := by
  have trivial (a : G) : MulAction.stabilizer H a = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro h hh
    have eq := MulAction.mem_stabilizer_iff.mp hh
    change h.val * a = a at eq
    exact Subgroup.mem_bot.mpr (Subtype.ext (mul_right_cancel (eq.trans (one_mul a).symm)))
  have right : Nat.card G = Nat.card (RightClasses H) * Nat.card H := by
    apply partitionCount (rightLabel H)
    intro S
    obtain ⟨a, ha⟩ := S.property
    change op a • (H : Set G) = S.val at ha
    have count := orbitStabiliserCountByFibres (M := H) a
    rw [trivial a, Subgroup.card_bot, mul_one, orbit_subgroup_eq_rightCoset H a, ha] at count
    exact (Nat.card_congr (Equiv.subtypeEquivRight (rightFibreIsCoset H S))).trans count.symm
  have left := right
  rw [← Nat.card_congr (invertClasses H)] at left
  exact classCountsFromProducts H left right

-- grp.cosets.order-of-element-divides.proof-lagrange-for-the-cyclic-subgroup
theorem orderDividesByCyclicSubgroup [Finite G] (g : G) :
    orderOf g ∣ Nat.card G ∧ g ^ Nat.card G = 1 := by
  have d := (lagrangeByEqualBlocks (zpowers g)).2.1
  rw [Nat.card_zpowers] at d
  refine ⟨d, ?_⟩
  obtain ⟨k, hk⟩ := d
  rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]

-- grp.cosets.prime-order-cyclic.proof-subgroup-order-divides-p
theorem primeOrderBySubgroupDivisors [Finite G] (p : ℕ) (prime : p.Prime) (cardG : Nat.card G = p) :
    (∀ K : Subgroup G, K = ⊥ ∨ K = ⊤) ∧ (∀ g : G, g ≠ 1 → zpowers g = ⊤) ∧ IsCyclic G := by
  have groups (K : Subgroup G) : K = ⊥ ∨ K = ⊤ := by
    have d := (lagrangeByEqualBlocks K).2.1
    rw [cardG] at d
    rcases (Nat.dvd_prime prime).mp d with h | h
    · exact Or.inl (K.eq_bot_of_card_eq h)
    · exact Or.inr ((Subgroup.card_eq_iff_eq_top (H := K)).mp (h.trans cardG.symm))
  have generates (g : G) (ng : g ≠ 1) : zpowers g = ⊤ := by
    rcases groups (zpowers g) with h | h
    · exact (ng (Subgroup.mem_bot.mp (h ▸ mem_zpowers g))).elim
    · exact h
  have : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).mp (cardG.symm ▸ prime.one_lt)
  obtain ⟨g, ng⟩ := exists_ne (1 : G)
  exact ⟨groups, generates, isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates g ng⟩⟩

private theorem residueIsUnitByBezout (n : ℕ) (a : ℤ) (hc : a.gcd (n : ℤ) = 1) :
    IsUnit (a : ZMod n) := by
  let u := a.gcdA (n : ℤ)
  let v := a.gcdB (n : ℤ)
  have he : (1 : ℤ) = a * u + (n : ℤ) * v := by
    simpa only [hc, Nat.cast_one] using Int.gcd_eq_gcd_ab a (n : ℤ)
  have inverse : (a : ZMod n) * (u : ZMod n) = 1 := by
    have e := congrArg (fun x : ℤ => (x : ZMod n)) he
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] using e.symm
  exact ⟨⟨a, u, inverse, by rw [mul_comm]; exact inverse⟩, rfl⟩

private theorem residueCongruenceFromPower {n k : ℕ} {a : ℤ} (h : (a : ZMod n) ^ k = 1) :
    a ^ k ≡ 1 [ZMOD (n : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simpa only [Int.cast_pow, Int.cast_one] using h

-- grp.cosets.fermat-euler.proof-order-in-the-unit-group
theorem eulerByUnitGroupOrder (n : ℕ) [NeZero n] (a : ℤ) (hc : a.gcd (n : ℤ) = 1) :
    a ^ n.totient ≡ 1 [ZMOD (n : ℤ)] := by
  classical
  obtain ⟨u, hu⟩ := residueIsUnitByBezout n a hc
  have pow := (orderDividesByCyclicSubgroup u).2
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient n] at pow
  apply residueCongruenceFromPower
  have cast := congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) pow
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using cast

-- grp.cosets.fermat-euler.proof-multiply-all-units
theorem eulerByPermutingUnitProduct (n : ℕ) [NeZero n] (a : ℤ) (hc : a.gcd (n : ℤ) = 1) :
    a ^ n.totient ≡ 1 [ZMOD (n : ℤ)] := by
  classical
  obtain ⟨u, hu⟩ := residueIsUnitByBezout n a hc
  let U := (ZMod n)ˣ
  let P : U := ∏ x : U, x
  let shift : Equiv.Perm U :=
    ⟨fun x => u * x, fun x => u⁻¹ * x, fun x => inv_mul_cancel_left u x, fun x => mul_inv_cancel_left u x⟩
  have same : (∏ x : U, u * x) = P := Equiv.prod_comp shift id
  have rearrange : (∏ x : U, u * x) = u ^ n.totient * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card_units_eq_totient n]
  have equal : u ^ n.totient * P = (1 : U) * P := by
    rw [← rearrange, same, one_mul]
  have power := mul_right_cancel equal
  apply residueCongruenceFromPower
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using
    congrArg (fun x : U => (x : ZMod n)) power

private theorem coprimeToPrimeByDivisibility {p : ℕ} (hp : p.Prime) {a : ℤ} (hd : ¬ (p : ℤ) ∣ a) :
    a.gcd (p : ℤ) = 1 := by
  have d : a.gcd (p : ℤ) ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  rcases (Nat.dvd_prime hp).mp d with h | h
  · exact h
  · exact (hd (h ▸ Int.gcd_dvd_left a (p : ℤ))).elim

private theorem fermatFromEuler {p : ℕ} (hp : p.Prime) (a : ℤ)
    (euler : a.gcd (p : ℤ) = 1 → a ^ p.totient ≡ 1 [ZMOD (p : ℤ)]) :
    (¬ (p : ℤ) ∣ a → a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) ∧ a ^ p ≡ a [ZMOD (p : ℤ)] := by
  have restricted (ha : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
    simpa only [Nat.totient_prime hp] using euler (coprimeToPrimeByDivisibility hp ha)
  refine ⟨restricted, ?_⟩
  by_cases ha : (p : ℤ) ∣ a
  · have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_pow, zero, zero_pow hp.ne_zero]
  · have multiply := (restricted ha).mul (Int.ModEq.refl a)
    simpa only [← pow_succ, Nat.sub_one_add_one_eq_of_pos hp.pos, one_mul] using multiply

theorem fermatByUnitGroupOrder {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (¬ (p : ℤ) ∣ a → a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) ∧ a ^ p ≡ a [ZMOD (p : ℤ)] := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact fermatFromEuler hp a (eulerByUnitGroupOrder p a)

theorem fermatByPermutingUnitProduct {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (¬ (p : ℤ) ∣ a → a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) ∧ a ^ p ≡ a [ZMOD (p : ℤ)] := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact fermatFromEuler hp a (eulerByPermutingUnitProduct p a)

-- grp.cosets.coprime-orders-meet-trivially.proof-intersection-is-a-subgroup-of-both
theorem intersectionOrderByTwoSubgroups (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card (H ⊓ K : Subgroup G) ∣ (Nat.card H).gcd (Nat.card K) ∧
      ((Nat.card H).Coprime (Nat.card K) → H ⊓ K = ⊥) := by
  have dH := (lagrangeByEqualBlocks ((H ⊓ K).subgroupOf H)).2.1
  have dK := (lagrangeByEqualBlocks ((H ⊓ K).subgroupOf K)).2.1
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv] at dH
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)).toEquiv] at dK
  have d := Nat.dvd_gcd dH dK
  refine ⟨d, fun cop => ?_⟩
  rw [cop.gcd_eq_one, Nat.dvd_one] at d
  exact (H ⊓ K).eq_bot_of_card_eq d

-- grp.cosets.coprime-orders-meet-trivially.proof-element-orders
theorem coprimeIntersectionByElementOrders (H K : Subgroup G) [Finite H] [Finite K]
    (cop : (Nat.card H).Coprime (Nat.card K)) : H ⊓ K = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  let xH : H := ⟨x, hx.1⟩
  let xK : K := ⟨x, hx.2⟩
  have dH : orderOf x ∣ Nat.card H := (Subgroup.orderOf_coe xH).symm ▸ (orderDividesByCyclicSubgroup xH).1
  have dK : orderOf x ∣ Nat.card K := (Subgroup.orderOf_coe xK).symm ▸ (orderDividesByCyclicSubgroup xK).1
  have d := Nat.dvd_gcd dH dK
  rw [cop.gcd_eq_one, Nat.dvd_one] at d
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp d)

-- grp.cosets.eg-order-fifteen
theorem ordersAllowedInGroupOfOrderFifteen [Finite G] (hG : Nat.card G = 15) :
    (∀ x : G, orderOf x ∈ ({1, 3, 5, 15} : Finset ℕ)) ∧
      (∀ H : Subgroup G, Nat.card H ∈ ({1, 3, 5, 15} : Finset ℕ)) := by
  have list : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  constructor
  · intro x
    rw [← list, Nat.mem_divisors, ← hG]
    exact ⟨(orderDividesByCyclicSubgroup x).1, Nat.card_pos.ne'⟩
  · intro H
    rw [← list, Nat.mem_divisors, ← hG]
    exact ⟨(lagrangeByEqualBlocks H).2.1, Nat.card_pos.ne'⟩

-- grp.cosets.eg-powers-mod-n
theorem largePowersByReducingExponent :
    (3 : ZMod 7) ^ 100 = 4 ∧ (7 : ZMod 10) ^ 222 = 9 := by
  constructor
  · have period : (3 : ZMod 7) ^ 6 = 1 := by
      have h := (fermatByUnitGroupOrder (p := 7) (by decide) 3).1 (by decide)
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
    rw [show (100 : ℕ) = 6 * 16 + 4 by decide, pow_add, pow_mul, period, one_pow, one_mul]
    decide
  · have e := eulerByUnitGroupOrder 10 7 (by decide)
    have period : (7 : ZMod 10) ^ 4 = 1 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr e
    rw [show (222 : ℕ) = 4 * 55 + 2 by decide, pow_add, pow_mul, period, one_pow, one_mul]
    decide

-- grp.cosets.eg-units-mod-15
theorem cosetsOfOneAndFourModFifteen :
    let U : Finset (ZMod 15) := Finset.univ.filter (fun a => a.val.Coprime 15)
    let H : Finset (ZMod 15) := {1, 4}
    U = {1, 2, 4, 7, 8, 11, 13, 14} ∧ (4 : ZMod 15) ^ 2 = 1 ∧
      U.image (fun a => H.image (fun h => a * h)) = {{1, 4}, {2, 8}, {7, 13}, {11, 14}} := by
  decide

-- grp.cosets.false-converse-of-fermat
theorem baseTwoPseudoprimeThreeHundredFortyOne :
    ¬ Nat.Prime 341 ∧ (2 : ZMod 341) ^ 340 = 1 := by
  constructor
  · exact Nat.not_prime_mul (a := 11) (b := 31) (by decide) (by decide)
  · have pow : (2 : ZMod 341) ^ 10 = 1 := by decide
    rw [show (340 : ℕ) = 10 * 34 by decide, pow_mul, pow, one_pow]

theorem coprimeBasesPassFiveHundredSixtyOne (a : ℤ) (hc : a.gcd 561 = 1) :
    ¬ Nat.Prime 561 ∧ a ^ (80 : ℕ) ≡ 1 [ZMOD 561] ∧ a ^ (560 : ℕ) ≡ 1 [ZMOD 561] := by
  have noPrime' (p : ℕ) (prime : p.Prime) (pd : (p : ℤ) ∣ 561) : ¬ (p : ℤ) ∣ a := by
    intro da
    have d := Int.dvd_gcd da pd
    rw [hc] at d
    exact prime.ne_one (Nat.dvd_one.mp (by simpa only [Int.natAbs_natCast] using d))
  have period (p : ℕ) (prime : p.Prime) (pd : (p : ℤ) ∣ 561) (q : ℕ) (hq : 80 = (p - 1) * q) :
      p ∣ (a ^ (80 : ℕ) - 1).natAbs := by
    have h := ((fermatByUnitGroupOrder prime a).1 (noPrime' p prime pd)).pow q
    rw [← pow_mul, ← hq, one_pow] at h
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp h.symm)
  have p3 := period 3 (by decide) (by decide) 40 (by decide)
  have p11 := period 11 (by decide) (by decide) 8 (by decide)
  have p17 := period 17 (by decide) (by decide) 5 (by decide)
  have p561 : 561 ∣ (a ^ (80 : ℕ) - 1).natAbs :=
    (by decide : (3 * 11 : ℕ).Coprime 17).mul_dvd_of_dvd_of_dvd
      ((by decide : (3 : ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd p3 p11) p17
  have eq : a ^ (80 : ℕ) ≡ 1 [ZMOD 561] :=
    (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr p561) : 1 ≡ a ^ (80 : ℕ) [ZMOD 561]).symm
  refine ⟨Nat.not_prime_mul (a := 33) (b := 17) (by decide) (by decide), eq, ?_⟩
  have multiplied := eq.pow 7
  rw [← pow_mul, one_pow] at multiplied
  exact multiplied

-- grp.cosets.false-euler-without-coprime
theorem twoFailsEulerModFourAndSix :
    (4 : ℕ).totient = 2 ∧ (6 : ℕ).totient = 2 ∧
      (2 : ZMod 4) ^ (4 : ℕ).totient = 0 ∧ (2 : ZMod 6) ^ (6 : ℕ).totient ≠ 1 ∧
      (2 : ZMod 4) * 1 = (2 : ZMod 4) * 3 := by decide

-- grp.cosets.false-proper-subgroup-is-smaller
noncomputable def integersEquivEvenIntegers : ℤ ≃ {x : ℤ // (2 : ℤ) ∣ x} := by
  let f (z : ℤ) : {x : ℤ // (2 : ℤ) ∣ x} := ⟨2 * z, ⟨z, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    have h : 2 * a = 2 * b := congrArg Subtype.val he
    linarith
  · rintro ⟨x, ⟨y, rfl⟩⟩
    exact ⟨y, rfl⟩

theorem evenIntegersProper : ({x : ℤ | (2 : ℤ) ∣ x} : Set ℤ) ≠ Set.univ := by
  intro eq
  have h : (1 : ℤ) ∈ ({x : ℤ | (2 : ℤ) ∣ x} : Set ℤ) := eq.symm ▸ Set.mem_univ _
  exact (by decide : ¬ (2 : ℤ) ∣ 1) h

private abbrev KleinFour := Multiplicative (ZMod 2 × ZMod 2)

-- grp.cosets.false-element-of-each-divisor-order
theorem kleinFourOrderFourNotRealised :
    Nat.card KleinFour = 4 ∧ (∀ x : KleinFour, x ≠ 1 → orderOf x = 2) ∧
      ¬ ∃ x : KleinFour, orderOf x = 4 := by
  have square : ∀ x : KleinFour, x ^ 2 = 1 := by decide
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, ?_, ?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact fun x hx => orderOf_eq_prime (square x) hx
  · rintro ⟨x, h⟩
    have d := orderOf_dvd_of_pow_eq_one (square x)
    rw [h] at d
    exact (by decide : ¬ (4 : ℕ) ∣ 2) d

private theorem eqLeftRepresentativesIff (H : Subgroup G) (a b : G) :
    leftLabel H a = leftLabel H b ↔ a⁻¹ * b ∈ H := by
  constructor
  · intro h
    exact (leftCoset_eq_iff H).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((leftCoset_eq_iff H).mpr h)

-- grp.cosets.false-converse-of-lagrange
theorem indexTwoContainsCubesOfOrderThree [Finite G] (H : Subgroup G)
    (index : Nat.card (LeftClasses H) = 2) (c : G) (hc : c ^ 3 = 1) : c ∈ H := by
  classical
  by_contra hn
  let label := leftLabel H
  have notSq : c ^ 2 ∉ H := by
    intro hs
    have h := H.pow_mem hs 2
    rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, hc, one_mul, pow_one] at h
    exact hn h
  have ne01 : label 1 ≠ label c := by
    intro h
    exact hn (by simpa using (eqLeftRepresentativesIff H 1 c).mp h)
  have ne02 : label 1 ≠ label (c ^ 2) := by
    intro h
    exact notSq (by simpa using (eqLeftRepresentativesIff H 1 (c ^ 2)).mp h)
  have ne12 : label c ≠ label (c ^ 2) := by
    intro h
    exact hn (by simpa [pow_two, ← mul_assoc] using (eqLeftRepresentativesIff H c (c ^ 2)).mp h)
  let : Fintype (LeftClasses H) := Fintype.ofFinite _
  let S : Finset (LeftClasses H) := {label 1, label c, label (c ^ 2)}
  have size : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem, ne01, ne02, ne12]
  have bound := Finset.card_le_univ S
  rw [← Nat.card_eq_fintype_card, index, size] at bound
  omega

private abbrev LagrangeA4 := alternatingGroup (Fin 4)

private theorem aFourThreeCyclesCount :
    Nat.card {c : LagrangeA4 // (c.val).cycleType = ({3} : Multiset ℕ)} = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

theorem alternatingFourNoSubgroupOfOrderSix : ¬ ∃ H : Subgroup LagrangeA4, Nat.card H = 6 := by
  rintro ⟨H, size⟩
  have ambient : Nat.card LagrangeA4 = 12 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  have index := (lagrangeByEqualBlocks H).2.2.1
  rw [ambient, size] at index
  let E := {c : LagrangeA4 // (c.val).cycleType = ({3} : Multiset ℕ)}
  let f (c : E) : H := ⟨c.val, by
    apply indexTwoContainsCubesOfOrderThree H index c.val
    apply Subtype.ext
    have h : Equiv.Perm.IsThreeCycle c.val.val := c.property
    have he := pow_orderOf_eq_one c.val.val
    rw [h.orderOf] at he
    exact he⟩
  have bound := Nat.card_le_card_of_injective f (fun x y eq => Subtype.ext (congrArg (fun z : H => z.val) eq))
  rw [size] at bound
  exact (by decide : ¬ (8 : ℕ) ≤ 6) (aFourThreeCyclesCount ▸ bound)

private def lagrangeSubgroupCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d : ℕ) :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S =>
    S.card = d ∧ 1 ∈ S ∧ ∀ x y : G, x ∈ S → y ∈ S → x * y⁻¹ ∈ S

private theorem lagrangeCountSubgroupsOfSize (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d : ℕ) :
    Nat.card {H : Subgroup G // Nat.card H = d} = (lagrangeSubgroupCarriers G d).card := by
  classical
  let carrierOf (H : {H : Subgroup G // Nat.card H = d}) :
      {S // S ∈ lagrangeSubgroupCarriers G d} :=
    ⟨Finset.univ.filter (fun x => x ∈ H.val), by
      rw [lagrangeSubgroupCarriers, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_⟩
      · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact H.property
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.val.one_mem⟩
      · intro x y hx hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H.val.mul_mem (Finset.mem_filter.mp hx).2 (H.val.inv_mem (Finset.mem_filter.mp hy).2)⟩⟩
  let groupOf (S : {S // S ∈ lagrangeSubgroupCarriers G d}) : {H : Subgroup G // Nat.card H = d} := by
    have facts := (Finset.mem_filter.mp S.property).2
    let H := Subgroup.ofDiv (S.val : Set G) ⟨1, facts.2.1⟩ (fun x hx y hy => facts.2.2 x y hx hy)
    refine ⟨H, ?_⟩
    change Nat.card S.val = d
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact facts.1
  let e : {H : Subgroup G // Nat.card H = d} ≃ {S // S ∈ lagrangeSubgroupCarriers G d} :=
    ⟨carrierOf, groupOf, fun H => by
      apply Subtype.ext
      ext x
      change x ∈ Finset.univ.filter (fun x => x ∈ H.val) ↔ x ∈ H.val
      simp, fun S => by
      apply Subtype.ext
      apply Finset.ext
      intro x
      change x ∈ Finset.univ.filter (fun z => z ∈ (groupOf S).val) ↔ x ∈ S.val
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

-- grp.cosets.eg-subgroup-orders-small-groups
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem smallSubgroupOrderCounts :
    (Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // Nat.card H = 2} = 3) ∧
    (Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // Nat.card H = 3} = 1) ∧
    (Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5) ∧
    (Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 4} = 3) ∧
    (Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2} = 1) ∧
    (Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 4} = 3) := by
  simp only [lagrangeCountSubgroupsOfSize]
  decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem alternatingFourProperNontrivialSubgroupCounts :
    (Nat.card {H : Subgroup LagrangeA4 // Nat.card H = 2} = 3) ∧
    (Nat.card {H : Subgroup LagrangeA4 // Nat.card H = 3} = 4) ∧
    (Nat.card {H : Subgroup LagrangeA4 // Nat.card H = 4} = 1) := by
  simp only [lagrangeCountSubgroupsOfSize]
  decide

theorem orderFifteenHasFullOrderIffCyclic [Finite G] (hG : Nat.card G = 15) :
    (∃ x : G, orderOf x = 15) ↔ IsCyclic G := by
  constructor
  · rintro ⟨x, h⟩
    exact isCyclic_of_orderOf_eq_card x (h.trans hG.symm)
  · intro cyclic
    let : IsCyclic G := cyclic
    obtain ⟨x, h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    exact ⟨x, h.trans hG⟩

theorem positivePowersOfTwoNotOneModFour (k : ℕ) (hk : k ≠ 0) : (2 : ZMod 4) ^ k ≠ 1 := by
  cases k with
  | zero => contradiction
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have zero : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [show (k + 1 + 1 : ℕ) = 2 + k by omega, pow_add, zero, zero_mul]
      decide

section Exercises

section

open Finset Subgroup

-- x.grp.cosets.lagrange.01
theorem exerciseDivisorsThirty : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide

theorem exerciseNoElementOfOrderFour {G : Type*} [Group G] [Finite G]
    (card : Nat.card G = 30) (x : G) : orderOf x ≠ 4 := by
  intro order
  have div := orderOf_dvd_natCard x
  rw [card, order] at div
  exact (by decide : ¬ (4 : ℕ) ∣ 30) div

theorem exerciseResidueTwoHasOrderFifteen : addOrderOf (2 : ZMod 30) = 15 := by
  change addOrderOf ((2 : ℕ) : ZMod 30) = 15
  rw [ZMod.addOrderOf_coe _ (by decide)]
  decide

private theorem exerciseReduceExponent {M : Type*} [Monoid M] (a : M) {n : ℕ}
    (period : a ^ n = 1) (q r : ℕ) : a ^ (n * q + r) = a ^ r := by
  rw [pow_add, pow_mul, period, one_pow, one_mul]

-- x.grp.cosets.lagrange.02(a,b), reduce using the periods supplied by Fermat and Euler.
theorem exerciseLargePowers :
    (5 : ZMod 13) ^ 2026 = 12 ∧ (3 : ZMod 10) ^ 2026 = 9 := by
  constructor
  · have period : (5 : ZMod 13) ^ 12 = 1 := by decide
    rw [show (2026 : ℕ) = 12 * 168 + 10 by decide, exerciseReduceExponent 5 period]
    calc
      (5 : ZMod 13) ^ 10 = ((5 : ZMod 13) ^ 2) ^ 5 := pow_mul (5 : ZMod 13) 2 5
      _ = (-1 : ZMod 13) ^ 5 := by rw [show (5 : ZMod 13) ^ 2 = -1 by decide]
      _ = 12 := by decide
  · have period : (3 : ZMod 10) ^ 4 = 1 := by decide
    rw [show (2026 : ℕ) = 4 * 506 + 2 by decide, exerciseReduceExponent 3 period]
    decide

theorem exerciseEulerInverseModuloForty :
    Nat.totient 40 = 16 ∧ Nat.Coprime 7 40 ∧
    (7 : ZMod 40) * 7 ^ 15 = 1 ∧ (7 : ZMod 40) ^ 15 = 23 ∧
    (∀ i : Fin 3, (7 : ZMod 40) ^ (i : ℕ) ≠ 23) := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · rw [← pow_succ']
    decide
  · have period : (7 : ZMod 40) ^ 4 = 1 := by decide
    rw [show (15 : ℕ) = 4 * 3 + 3 by decide, exerciseReduceExponent 7 period]
    decide

-- x.grp.cosets.lagrange.03, both reasons given for the missing step.
theorem exercisePrimeSquarePowerFormula {G : Type*} [Group G] {g : G} {p : ℕ}
    (hp : p.Prime) (hg : orderOf g = p ^ 2) : orderOf (g ^ p) = p := by
  have finite : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg]; exact Nat.pow_pos hp.pos)
  have dvd : p ∣ p ^ 2 := ⟨p, pow_two _⟩
  rw [IsOfFinOrder.orderOf_pow _ _ finite, hg, Nat.gcd_eq_right dvd, pow_two,
    Nat.mul_div_cancel_left _ hp.pos]

theorem exercisePrimeSquarePowerDirect {G : Type*} [Group G] {g : G} {p : ℕ}
    (hp : p.Prime) (hg : orderOf g = p ^ 2) : orderOf (g ^ p) = p := by
  let : Fact p.Prime := ⟨hp⟩
  have period : (g ^ p) ^ p = 1 := by rw [← pow_mul, ← pow_two, ← hg, pow_orderOf_eq_one]
  have notOne : g ^ p ≠ 1 := by
    intro eq
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [hg] at d
    have le := Nat.le_of_dvd hp.pos d
    have less : p < p ^ 2 := by
      rw [pow_two]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
    exact less.not_ge le
  exact orderOf_eq_prime period notOne

theorem exercisePrimeSquareSubgroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (card : Nat.card G = p ^ 2) :
    ∃ H : Subgroup G, Nat.card H = p := by
  have more : 1 < Nat.card G := by rw [card]; exact one_lt_pow₀ hp.one_lt (by decide)
  let : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).mp more
  obtain ⟨g, ng⟩ := exists_ne (1 : G)
  have divides := orderOf_dvd_natCard g
  rw [card] at divides
  obtain ⟨i, bound, order⟩ := (Nat.dvd_prime_pow hp).mp divides
  interval_cases i
  · exact (ng (orderOf_eq_one_iff.mp (by simpa using order))).elim
  · exact ⟨zpowers g, (Nat.card_zpowers g).trans (by simpa using order)⟩
  · exact ⟨zpowers (g ^ p), (Nat.card_zpowers _).trans (exercisePrimeSquarePowerFormula hp order)⟩

-- x.grp.cosets.lagrange.04(a,b), check the orders and multiplication assertions of the witnesses.
theorem exerciseNoOrderSixInS3 :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 ∨ x ^ 3 = 1) ∧
    (∀ x : Equiv.Perm (Fin 3), orderOf x ≠ 6) := by
  have possibilities : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
  refine ⟨by decide, possibilities, ?_⟩
  intro x h
  rcases possibilities x with h2 | h3
  · have d := orderOf_dvd_of_pow_eq_one h2
    rw [h] at d
    exact (by decide : ¬ (6 : ℕ) ∣ 2) d
  · have d := orderOf_dvd_of_pow_eq_one h3
    rw [h] at d
    exact (by decide : ¬ (6 : ℕ) ∣ 3) d

theorem exerciseDifferentOrderFourSubgroupsD4 :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    let R : Finset (DihedralGroup 4) := {1, r, r ^ 2, r ^ 3}
    let W : Finset (DihedralGroup 4) := {1, r ^ 2, s, r ^ 2 * s}
    R.card = 4 ∧ W.card = 4 ∧ r ^ 4 = 1 ∧ r ^ 2 ≠ 1 ∧
    s * r ^ 2 = r ^ 2 * s ∧
    (∀ x ∈ W, x ^ 2 = 1) ∧ (∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) := by decide

-- x.grp.cosets.lagrange.05, two displayed cosets of a non-normal subgroup differ,
-- and the one with representative (1 3) misses the identity.
theorem exerciseMisleadingLinesInCosetCount :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let H : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}
    H.image (a * ·) ≠ H.image (· * a) ∧ 1 ∉ H.image (a * ·) := by decide

-- x.grp.cosets.lagrange.06(a)
theorem exerciseKleinFourHasNoElementOfOrderFour :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    Nat.card G = 4 ∧ ∀ x : G, orderOf x ≠ 4 := by
  dsimp only
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, ?_⟩
  have square : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  intro x h
  have d := orderOf_dvd_of_pow_eq_one (square x)
  rw [h] at d
  exact (by decide : ¬ (4 : ℕ) ∣ 2) d

-- x.grp.cosets.lagrange.06(b), the top order already forces a generator.
theorem exerciseAllDivisorOrdersImpliesCyclic {G : Type*} [Group G] [Finite G]
    (orders : ∀ d : ℕ, d ∣ Nat.card G → ∃ x : G, orderOf x = d) : IsCyclic G := by
  obtain ⟨x, order⟩ := orders _ dvd_rfl
  have top : zpowers x = ⊤ := Subgroup.eq_top_of_card_eq (zpowers x) ((Nat.card_zpowers _).trans order)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, top⟩

end

section

open Finset Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

-- x.grp.cosets.lagrange.09, parts (a) and (c)
theorem intersectionCardDividesGcd (H K : Subgroup G) :
    Nat.card (H ⊓ K : Subgroup G) ∣ (Nat.card H).gcd (Nat.card K) :=
  Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)

theorem intersectionSixAndTen (H K : Subgroup G) (hH : Nat.card H = 6) (hK : Nat.card K = 10) :
    Nat.card (H ⊓ K : Subgroup G) = 1 ∨ Nat.card (H ⊓ K : Subgroup G) = 2 := by
  have div := intersectionCardDividesGcd H K
  rw [hH, hK] at div
  exact (Nat.dvd_prime Nat.prime_two).mp div

theorem intersectionFourAndThree (H K : Subgroup G) (hH : Nat.card H = 4) (hK : Nat.card K = 3) :
    H ⊓ K = ⊥ := by
  have div := intersectionCardDividesGcd H K
  rw [hH, hK] at div
  exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp div)

-- x.grp.cosets.lagrange.10
theorem groupsUpToFiveCommute [Finite G] (bound : Nat.card G ≤ 5) (x y : G) : x * y = y * x := by
  let n := Nat.card G
  have pos : 0 < n := Nat.card_pos
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have primeCyclic (p : ℕ) (hp : p.Prime) (card : Nat.card G = p) : x * y = y * x := by
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic G := isCyclic_of_prime_card card
    exact (IsCyclic.commGroup (α := G)).mul_comm x y
  rcases cases with one | two | three | four | five
  · have subsingle : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    exact subsingle.allEq _ _
  · exact primeCyclic 2 Nat.prime_two two
  · exact primeCyclic 3 Nat.prime_three three
  · by_cases orderFour : ∃ a : G, orderOf a = 4
    · obtain ⟨a, ha⟩ := orderFour
      let : IsCyclic G := isCyclic_of_orderOf_eq_card a (ha.trans four.symm)
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    · have squares (a : G) : a ^ 2 = 1 := by
        have d : orderOf a ∣ 4 := four ▸ orderOf_dvd_natCard a
        have k_le := Nat.le_of_dvd (by decide : 0 < 4) d
        have table : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
        exact orderOf_dvd_iff_pow_eq_one.mp
          (table ⟨orderOf a, Nat.lt_succ_of_le k_le⟩ d (fun h => orderFour ⟨a, h⟩))
      have selfInverse (a : G) : a⁻¹ = a :=
        mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using squares a)
      calc
        x * y = (x * y)⁻¹ := (selfInverse _).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
        _ = y * x := by rw [selfInverse x, selfInverse y]
  · exact primeCyclic 5 Nat.prime_five five

-- x.grp.cosets.lagrange.11, Part (a)
theorem primeSubgroupsMeetAtOne (p : ℕ) (hp : p.Prime)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = p) (ne : P ≠ Q) :
    P ⊓ Q = ⊥ := by
  have div := intersectionCardDividesGcd P Q
  rw [hP, hQ, Nat.gcd_self] at div
  rcases (Nat.dvd_prime hp).mp div with h1 | hfull
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · have fp : Finite P := Nat.finite_of_card_ne_zero (hP ▸ hp.ne_zero)
    have fq : Finite Q := Nat.finite_of_card_ne_zero (hQ ▸ hp.ne_zero)
    have first : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (hP.trans hfull.symm).le
    have second : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (hQ.trans hfull.symm).le
    exact (ne (first.symm.trans second)).elim

private theorem subgroupOfPrimeOrderElement {p : ℕ} (hp : p.Prime) {P : Subgroup G}
    (hP : Nat.card P = p) {x : G} (hx : x ∈ P) (nonOne : x ≠ 1) :
    orderOf x = p := by
  have d : orderOf x ∣ p := hP ▸ P.orderOf_dvd_natCard hx
  exact ((Nat.dvd_prime hp).mp d).resolve_left (fun h => nonOne (orderOf_eq_one_iff.mp h))

private noncomputable def orderCountForExercise11 [Fintype G] (p : ℕ) : ℕ :=
  (univ.filter (fun x : G => orderOf x = p)).card

private noncomputable def primeSubgroupsForExercise11 [Finite G] (p : ℕ) : Finset (Subgroup G) := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  exact univ.filter (fun P => Nat.card P = p)

private theorem generatorsOfPrimeSubgroupAreNonidentity {p : ℕ}
    (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p) (x : G) :
    (orderOf x = p ∧ zpowers x = P) ↔ x ∈ P ∧ x ≠ 1 := by
  constructor
  · rintro ⟨ord, gen⟩
    exact ⟨gen ▸ mem_zpowers x, fun eq => hp.ne_one (ord.symm.trans (eq ▸ orderOf_one))⟩
  · rintro ⟨hx, nonOne⟩
    have ord := subgroupOfPrimeOrderElement hp hP hx nonOne
    have finiteP : Finite P := Nat.finite_of_card_ne_zero (hP ▸ hp.ne_zero)
    exact ⟨ord, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [Nat.card_zpowers, ord, hP])⟩

private theorem primeSubgroupFibreSize [Fintype G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} (hP : Nat.card P = p) :
    (by classical exact #{x : G | orderOf x = p ∧ zpowers x = P}) = p - 1 := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have mapCount : (univ.erase (1 : P)).card = #{x : G | orderOf x = p ∧ zpowers x = P} := by
    refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (generatorsOfPrimeSubgroupAreNonidentity hp hP a.val).mpr
          ⟨a.property, fun h => (Finset.ne_of_mem_erase ha) (Subtype.ext h)⟩⟩
    · intro a _ b _ he
      exact Subtype.ext he
    · intro b hb
      obtain ⟨h, nonOne⟩ := (generatorsOfPrimeSubgroupAreNonidentity hp hP b).mp (Finset.mem_filter.mp hb).2
      exact ⟨⟨b, h⟩, Finset.mem_erase.mpr ⟨fun h => nonOne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  rw [← mapCount, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, hP]

-- x.grp.cosets.lagrange.11, Parts (b,c), partition by the generated subgroup
theorem elementsOfPrimeOrderCount [Fintype G] (p : ℕ) (hp : p.Prime) :
    orderCountForExercise11 (G := G) p =
      (p - 1) * (primeSubgroupsForExercise11 (G := G) p).card := by
  classical
  let E := (univ : Finset G).filter (fun x => orderOf x = p)
  let H := primeSubgroupsForExercise11 (G := G) p
  have maps : Set.MapsTo zpowers (E : Set G) (H : Set (Subgroup G)) := by
    intro x hx
    have ord := (Finset.mem_filter.mp hx).2
    change zpowers x ∈ H
    simpa only [H, primeSubgroupsForExercise11, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.card_zpowers] using ord
  show E.card = (p - 1) * H.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  simp only [E, Finset.filter_filter]
  calc
    _ = ∑ _P ∈ H, (p - 1) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have count : Nat.card P = p := by
        simpa only [H, primeSubgroupsForExercise11, Finset.mem_filter, Finset.mem_univ, true_and] using hP
      exact primeSubgroupFibreSize hp count
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      simp

theorem elementsOfOrderThreeCountEven [Fintype G] :
    Even (orderCountForExercise11 (G := G) 3) := by
  rw [elementsOfPrimeOrderCount 3 Nat.prime_three]
  exact ⟨(primeSubgroupsForExercise11 (G := G) 3).card, by omega⟩

-- x.grp.cosets.lagrange.12, injectivity by recovering the original element using Bézout
theorem zpowBijectionByBezout [Finite G] (k : ℤ)
    (coprime : Int.gcd k (Nat.card G : ℤ) = 1) :
    Function.Bijective (fun x : G => x ^ k) := by
  let n : ℤ := Nat.card G
  let u := Int.gcdA k n
  let v := Int.gcdB k n
  have bezout : 1 = k * u + n * v := by
    have eq := Int.gcd_eq_gcd_ab k n
    change Int.gcd k n = 1 at coprime
    rw [coprime, Int.natCast_one] at eq
    exact eq
  have recover (x : G) : x = (x ^ k) ^ u := by
    calc
      x = x ^ (1 : ℤ) := (zpow_one _).symm
      _ = x ^ (k * u + n * v) := by rw [bezout]
      _ = (x ^ k) ^ u * (x ^ n) ^ v := by rw [zpow_add, zpow_mul, zpow_mul]
      _ = (x ^ k) ^ u := by
        change (x ^ k) ^ u * (x ^ (Nat.card G : ℤ)) ^ v = _
        rw [zpow_natCast, pow_card_eq_one', one_zpow, mul_one]
  have injective : Function.Injective (fun x : G => x ^ k) := by
    intro a b eq
    change a ^ k = b ^ k at eq
    rw [recover a, recover b, eq]
  exact ⟨injective, Finite.surjective_of_injective injective⟩

private def exercise12S3Cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem fifthPowersInS3AreInversion (x : Equiv.Perm (Fin 3)) : x ^ (5 : ℤ) = x⁻¹ := by
  rw [← zpow_neg_one]
  have hp : x ^ (6 : ℤ) = 1 := by
    have count : Nat.card (Equiv.Perm (Fin 3)) = 6 := by norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
    rw [show (6 : ℤ) = (Nat.card (Equiv.Perm (Fin 3)) : ℤ) from by rw [count]; rfl]
    rw [zpow_natCast, pow_card_eq_one']
  calc
    x ^ (5 : ℤ) = x ^ ((6 : ℤ) + (-1)) := rfl
    _ = x ^ (6 : ℤ) * x ^ (-1 : ℤ) := zpow_add _ _ _
    _ = x ^ (-1 : ℤ) := by rw [hp, one_mul]

theorem squaresInS3 :
    ((univ : Finset (Equiv.Perm (Fin 3))).filter (fun x => x ^ 2 = 1)).card = 4 ∧
    ((univ : Finset (Equiv.Perm (Fin 3))).image (fun x => x ^ 2)) =
      {1, exercise12S3Cycle, exercise12S3Cycle ^ 2} := by decide

private def exercise07Rotation : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

private def exercise07Reflection : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 4 * Equiv.swap 2 3

-- x.grp.cosets.lagrange.07, pointwise conjugation in the written corner numbering
theorem pentagonConjugationAtCorners :
    exercise07Reflection * exercise07Rotation * exercise07Reflection = exercise07Rotation⁻¹ := by
  ext i
  fin_cases i <;> decide

private def exercise07Rotations : Subgroup (DihedralGroup 5) := zpowers (DihedralGroup.r 1)
private def exercise07ReflectionSubgroup (i : ZMod 5) : Subgroup (DihedralGroup 5) :=
  zpowers (DihedralGroup.sr i)

private theorem exercise07RotationOrder (i : ZMod 5) (nonzero : i ≠ 0) :
    orderOf (DihedralGroup.r i : DihedralGroup 5) = 5 := by
  have pow : (DihedralGroup.r i : DihedralGroup 5) ^ 5 = 1 := by
    rw [DihedralGroup.r_pow]
    have five : (5 : ZMod 5) = 0 := by decide
    simp [five]
  have div := orderOf_dvd_of_pow_eq_one pow
  apply ((Nat.dvd_prime Nat.prime_five).mp div).resolve_left
  intro h
  have identity := orderOf_eq_one_iff.mp h
  exact nonzero (DihedralGroup.r.inj (identity.trans DihedralGroup.r_zero.symm))

private theorem exercise07EveryRotationInRotationSubgroup (i : ZMod 5) :
    (DihedralGroup.r i : DihedralGroup 5) ∈ exercise07Rotations := by
  refine mem_zpowers_iff.mpr ⟨i.val, ?_⟩
  rw [DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem pentagonReflectionsInvolutions (k : ℕ) :
    let r : DihedralGroup 5 := DihedralGroup.r 1
    let s : DihedralGroup 5 := DihedralGroup.sr 0
    orderOf (r ^ k * s) = 2 := by
  change orderOf (((DihedralGroup.r 1 : DihedralGroup 5) ^ k) * DihedralGroup.sr 0) = 2
  rw [DihedralGroup.r_one_pow, DihedralGroup.r_mul_sr]
  apply orderOf_eq_prime
  · rw [pow_two, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
  · intro equality
    rw [← DihedralGroup.r_zero] at equality
    cases equality

-- x.grp.cosets.lagrange.07, the possible sizes from Lagrange and their generators
theorem pentagonSubgroupClassification (H : Subgroup (DihedralGroup 5)) :
    H = ⊥ ∨ H = ⊤ ∨ H = exercise07Rotations ∨
      ∃ i : ZMod 5, H = exercise07ReflectionSubgroup i := by
  have groupCard : Nat.card (DihedralGroup 5) = 10 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have d : Nat.card H ∣ 10 := groupCard ▸ H.card_subgroup_dvd_card
  have le := Nat.le_of_dvd (by decide : 0 < 10) d
  have divisorTable : ∀ i : Fin 11, i.val ∣ 10 →
      i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 10 := by decide
  have generators (p : ℕ) (hp : p.Prime) (card : Nat.card H = p) :
      ∃ x : DihedralGroup 5, orderOf x = p ∧ zpowers x = H := by
    have nontriv : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (card ▸ hp.one_lt)
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hxNon : (x : DihedralGroup 5) ≠ 1 := fun e => hx (Subtype.ext e)
    have ord := subgroupOfPrimeOrderElement hp card x.property hxNon
    exact ⟨x, ord, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, ord, card])⟩
  rcases divisorTable ⟨Nat.card H, Nat.lt_succ_of_le le⟩ d with one | two | five | ten
  · exact Or.inl (Subgroup.eq_bot_of_card_eq _ one)
  · obtain ⟨x, ord, hx⟩ := generators 2 Nat.prime_two two
    right; right; right
    cases x with
    | r i =>
      by_cases zero : i = 0
      · simp [zero] at ord
      · have bad := exercise07RotationOrder i zero
        rw [bad] at ord
        omega
    | sr i => exact ⟨i, hx.symm⟩
  · obtain ⟨x, ord, hx⟩ := generators 5 Nat.prime_five five
    right; right; left
    cases x with
    | r i =>
      rw [← hx]
      apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (exercise07EveryRotationInRotationSubgroup i))
      rw [Nat.card_zpowers, ord]
      change Nat.card (zpowers (DihedralGroup.r 1 : DihedralGroup 5)) ≤ 5
      rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    | sr i => simp at ord
  · exact Or.inr (Or.inl (Subgroup.eq_top_of_card_eq H (ten.trans groupCard.symm)))

private theorem exercise07ReflectionSubgroupsDistinct :
    Function.Injective exercise07ReflectionSubgroup := by
  intro i j e
  have mem : (DihedralGroup.sr i : DihedralGroup 5) ∈ exercise07ReflectionSubgroup j :=
    e ▸ mem_zpowers (DihedralGroup.sr i)
  change DihedralGroup.sr i ∈ zpowers (DihedralGroup.sr j : DihedralGroup 5) at mem
  rw [mem_zpowers_iff_mem_range_orderOf, DihedralGroup.orderOf_sr] at mem
  obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp mem
  have h2 := Finset.mem_range.mp hk
  interval_cases k
  · simp [← DihedralGroup.r_zero] at eq
  · exact DihedralGroup.sr.inj (by simpa using eq.symm)

theorem pentagonHasEightSubgroups : Nat.card (Subgroup (DihedralGroup 5)) = 8 := by
  classical
  let symbols := Option (Option (Option (ZMod 5)))
  let decode : symbols → Subgroup (DihedralGroup 5) :=
    fun s => match s with
    | none => ⊥
    | some none => ⊤
    | some (some none) => exercise07Rotations
    | some (some (some i)) => exercise07ReflectionSubgroup i
  have cBot : Nat.card (⊥ : Subgroup (DihedralGroup 5)) = 1 := Subgroup.card_bot
  have cTop : Nat.card (⊤ : Subgroup (DihedralGroup 5)) = 10 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, DihedralGroup.card]
  have cRot : Nat.card exercise07Rotations = 5 := by
    change Nat.card (zpowers (DihedralGroup.r 1 : DihedralGroup 5)) = 5
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have cRef (i : ZMod 5) : Nat.card (exercise07ReflectionSubgroup i) = 2 := by
    change Nat.card (zpowers (DihedralGroup.sr i : DihedralGroup 5)) = 2
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have inj : Function.Injective decode := by
    rintro (_ | (_ | (_ | i))) (_ | (_ | (_ | j))) heq <;> try rfl
    all_goals
      have counts := congrArg (fun H : Subgroup (DihedralGroup 5) => Nat.card H) heq
      simp only [decode, cBot, cTop, cRot, cRef] at counts
      try omega
    exact congrArg (fun k : ZMod 5 => some (some (some k))) (exercise07ReflectionSubgroupsDistinct heq)
  have surj : Function.Surjective decode := by
    intro H
    rcases pentagonSubgroupClassification H with h | h | h | ⟨i, h⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some none, h.symm⟩
    · exact ⟨some (some none), h.symm⟩
    · exact ⟨some (some (some i)), h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective decode ⟨inj, surj⟩)]
  simp [symbols, Nat.card_eq_fintype_card]

-- x.grp.cosets.lagrange.08, the valid conditional calculation and the missing hypothesis
theorem subgroupOfDivisorFromFullOrder [Finite G] {n d : ℕ} (a : G) (ha : orderOf a = n)
    (npos : 0 < n) (dd : d ∣ n) :
    Nat.card (zpowers (a ^ (n / d))) = d := by
  rw [Nat.card_zpowers, orderOf_pow, ha,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd dd), Nat.div_div_self dd npos.ne']

private abbrev exercise08A4 := alternatingGroup (Fin 4)

private theorem exercise08A4Card : Nat.card exercise08A4 = 12 := by
  change Nat.card (alternatingGroup (Fin 4)) = 12
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

set_option maxRecDepth 4000 in
theorem a4HasNoElementOfOrderTwelve : ∀ x : exercise08A4, orderOf x ≠ 12 := by
  have sixth : ∀ x : alternatingGroup (Fin 4), x ^ 6 = 1 := by decide
  intro x eq
  have d := orderOf_dvd_of_pow_eq_one (sixth x)
  rw [eq] at d
  exact (by decide : ¬ (12 : ℕ) ∣ 6) d

theorem kleinFourHasNoElementOfOrderFour :
    ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x ≠ 4 := by
  have squares : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  intro x eq
  have d := orderOf_dvd_of_pow_eq_one (squares x)
  rw [eq] at d
  exact (by decide : ¬ (4 : ℕ) ∣ 2) d

private theorem exercise11A4NonidentityCubes :
    ((univ : Finset (alternatingGroup (Fin 4))).filter (fun x => x ^ 3 = 1 ∧ x ≠ 1)).card = 8 := by
  decide

theorem eightElementsOfOrderThreeInA4 :
    orderCountForExercise11 (G := alternatingGroup (Fin 4)) 3 = 8 := by
  classical
  have eq : ((univ : Finset (alternatingGroup (Fin 4))).filter (fun x => orderOf x = 3)) =
      univ.filter (fun x => x ^ 3 = 1 ∧ x ≠ 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro order
      exact ⟨order ▸ pow_orderOf_eq_one x, fun e => by simp [e] at order⟩
    · rintro ⟨pow, ne⟩
      exact orderOf_eq_prime (p := 3) pow ne
  rw [orderCountForExercise11, eq, exercise11A4NonidentityCubes]

theorem a4HasNoSubgroupOfOrderSix (H : Subgroup (alternatingGroup (Fin 4))) :
    Nat.card H ≠ 6 := by
  classical
  intro h
  have index : H.index = 2 := by
    rw [H.index_eq_card_div, h, exercise08A4Card]
  let : H.Normal := H.normal_of_index_eq_two index
  let f := QuotientGroup.mk' H
  have quo : Nat.card ((alternatingGroup (Fin 4)) ⧸ H) = 2 := H.index_eq_card.symm.trans index
  have factor : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ∈ H := by
    intro x h3
    have f3 : f x ^ 3 = 1 := by rw [← map_pow, h3, map_one]
    have f2 : f x ^ 2 = 1 := quo ▸ pow_card_eq_one'
    have one : orderOf (f x) = 1 := Nat.dvd_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one f3) (orderOf_dvd_of_pow_eq_one f2))
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp one)
  let E := (univ : Finset (alternatingGroup (Fin 4))).filter (fun x => x ^ 3 = 1 ∧ x ≠ 1)
  have count : E.card ≤ Nat.card H := by
    let into (x : E) : H := ⟨x.val, factor x.val (Finset.mem_filter.mp x.property).2.1⟩
    have inj : Function.Injective into := fun x y he => Subtype.ext (congrArg (fun z : H => z.val) he)
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective into inj
  rw [show E.card = 8 from exercise11A4NonidentityCubes, h] at count
  omega

private def exercise09S4HMembers : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}

private def exercise09S4H : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := exercise09S4HMembers
  one_mem' := by decide
  mul_mem' {p q} hp hq :=
    (show ∀ x y : Equiv.Perm (Fin 4),
      x ∈ exercise09S4HMembers → y ∈ exercise09S4HMembers →
       x * y ∈ exercise09S4HMembers from by decide) p q hp hq
  inv_mem' {p} hp :=
    (show ∀ p : Equiv.Perm (Fin 4), p ∈ exercise09S4HMembers →
      p⁻¹ ∈ exercise09S4HMembers from by decide) p hp

private def exercise09FixFour : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x 3 = 3}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x (y 3) = 3
    change y 3 = 3 at hy
    rwa [hy]
  inv_mem' {x} hx := by
    change x.symm 3 = 3
    apply x.injective
    simp [show x 3 = 3 from hx]

private def exercise09FixFourMembers : Finset (Equiv.Perm (Fin 4)) :=
  univ.filter (fun x => x 3 = 3)

private theorem exercise09FixFourMembersCard : exercise09FixFourMembers.card = 6 := by decide

-- x.grp.cosets.lagrange.09, Part (b)
theorem intersectingSubgroupsOfOrdersFourAndSixInS4 :
    let H := exercise09S4H
    let K := exercise09FixFour
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ Nat.card H = 4 ∧ Nat.card K = 6 ∧
      (H ⊓ K : Subgroup (Equiv.Perm (Fin 4))).carrier = {1, Equiv.swap 0 1} := by
  have g : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have h : Nat.card exercise09S4H = 4 := by
    change (exercise09S4HMembers : Set (Equiv.Perm (Fin 4))).ncard = 4
    rw [Set.ncard_coe_finset]
    decide
  have k : Nat.card exercise09FixFour = 6 := by
    have equality : (exercise09FixFourMembers : Set (Equiv.Perm (Fin 4))) = exercise09FixFour.carrier := by
      ext x
      simp [exercise09FixFourMembers, exercise09FixFour]
    change exercise09FixFour.carrier.ncard = 6
    rw [← equality, Set.ncard_coe_finset, exercise09FixFourMembersCard]
  refine ⟨g, h, k, ?_⟩
  ext x
  change x ∈ exercise09S4HMembers ∧ x 3 = 3 ↔ x = 1 ∨ x = Equiv.swap 0 1
  exact (show ∀ x : Equiv.Perm (Fin 4), x ∈ exercise09S4HMembers ∧ x 3 = 3 ↔
    x = 1 ∨ x = Equiv.swap 0 1 from by decide) x

theorem fourSubgroupsOfOrderThreeInA4 :
    (primeSubgroupsForExercise11 (G := alternatingGroup (Fin 4)) 3).card = 4 := by
  have count := elementsOfPrimeOrderCount (G := alternatingGroup (Fin 4)) 3 Nat.prime_three
  rw [eightElementsOfOrderThreeInA4] at count
  omega

theorem fifthPowerMapBijectiveInS3 :
    Function.Bijective (fun x : Equiv.Perm (Fin 3) => x ^ (5 : ℤ)) := by
  simp_rw [fifthPowersInS3AreInversion]
  exact Function.Involutive.bijective inv_inv

theorem squareMapNotInjectiveInS3 :
    ¬ Function.Injective (fun x : Equiv.Perm (Fin 3) => x ^ 2) := by
  intro injective
  have eq : (1 : Equiv.Perm (Fin 3)) ^ 2 = (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ 2 := by
    ext x
    fin_cases x <;> decide
  have fixed := congrArg (fun x : Equiv.Perm (Fin 3) => x 0) (injective eq)
  exact (by decide : (0 : Fin 3) ≠ 1) fixed

end

section

open Finset Subgroup

-- x.grp.cosets.lagrange.13, the prime divides p!, and neither of the smaller factorials.
theorem lagrangeBinomialPrimeDvd {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hjp : j < p) :
    p ∣ p.choose j := by
  have large : p ∣ p.factorial := hp.dvd_factorial.mpr le_rfl
  rw [← Nat.choose_mul_factorial_mul_factorial hjp.le, Nat.mul_assoc] at large
  refine (hp.dvd_mul.mp large).resolve_right ?_
  intro small
  rcases hp.dvd_mul.mp small with left | right
  · exact (not_le_of_gt hjp) (hp.dvd_factorial.mp left)
  · exact (by omega : ¬ p ≤ p - j) (hp.dvd_factorial.mp right)

private theorem lagrangeBinomialSucc {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    (a + 1) ^ p = a ^ p + 1 := by
  let term (j : ℕ) := a ^ j * (1 : ZMod p) ^ (p - j) * (p.choose j : ZMod p)
  have incl : ({0, p} : Finset ℕ) ⊆ range (p + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
  rw [add_pow]
  change ∑ j ∈ range (p + 1), term j = _
  rw [← Finset.sum_subset incl (fun j hj hnot => ?_), sum_insert (by simpa using hp.ne_zero.symm),
    sum_singleton]
  · simp [term, add_comm]
  · have hj' := mem_range.mp hj
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have div := lagrangeBinomialPrimeDvd (j := j) hp (by omega) (by omega)
    have zero := (ZMod.natCast_eq_zero_iff (p.choose j) p).mpr div
    simp [term, zero]

private theorem lagrangeFermatByNatInduction {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ZMod p) ^ p = a := by
  induction a with
  | zero => simp [zero_pow hp.ne_zero]
  | succ a ih =>
    rw [Nat.cast_succ, lagrangeBinomialSucc hp, ih]

-- The remainder is a nonnegative representative, hence a shift by a multiple of p.
theorem lagrangeFermatByBinomialInduction {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ^ p ≡ a [ZMOD (p : ℤ)] := by
  let b := a % (p : ℤ)
  have bNonneg : 0 ≤ b := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
  have bCast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg bNonneg
  have shifted : a ≡ b [ZMOD (p : ℤ)] := (Int.mod_modEq a p).symm
  have bPow : b ^ p ≡ b [ZMOD (p : ℤ)] := by
    have aux := lagrangeFermatByNatInduction hp b.toNat
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [Int.cast_pow, ← bCast, Int.cast_natCast]
    exact aux
  exact (shifted.pow p).trans (bPow.trans shifted.symm)

theorem lagrangeFermatNondivisorByCancellation {p : ℕ} (hp : p.Prime) (a : ℤ)
    (notDvd : ¬ (p : ℤ) ∣ a) : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  have div := Int.modEq_iff_dvd.mp (lagrangeFermatByBinomialInduction hp a).symm
  have factored : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.one_lt.le, pow_succ']
    ring
  rw [factored] at div
  have primeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have d := (primeZ.dvd_or_dvd div).resolve_left notDvd
  apply Int.modEq_iff_dvd.mpr
  rw [show 1 - a ^ (p - 1) = -(a ^ (p - 1) - 1) by ring, dvd_neg]
  exact d

-- x.grp.cosets.lagrange.14(a)
theorem twoPassesFermatAtComposite341 :
    ¬ Nat.Prime 341 ∧ (2 : ZMod 341) ^ 340 = 1 := by
  refine ⟨?_, ?_⟩
  · intro p
    have divides : 11 ∣ (341 : ℕ) := ⟨31, by decide⟩
    exact (by decide : (11 : ℕ) ≠ 1 ∧ 11 ≠ 341).elim
      (fun h₁ h₂ => ((Nat.dvd_prime p).mp divides).elim h₁ h₂)
  · rw [show (340 : ℕ) = 10 * 34 by decide, pow_mul,
      show (2 : ZMod 341) ^ 10 = 1 by decide, one_pow]

-- x.grp.cosets.lagrange.14(b), compute the two factors, then use CRT.
theorem threeFermatPowerHasRemainderFiftySix :
    (3 : ℕ) ^ 340 ≡ 56 [MOD 341] := by
  have mod11 : (3 : ZMod 11) ^ 340 = 56 := by
    rw [show (340 : ℕ) = 10 * 34 by decide, pow_mul, show (3 : ZMod 11) ^ 10 = 1 by decide, one_pow]
    decide
  have mod31 : (3 : ZMod 31) ^ 340 = 56 := by
    rw [show (340 : ℕ) = 30 * 11 + 10 by decide, pow_add, pow_mul,
      show (3 : ZMod 31) ^ 30 = 1 by decide, one_pow, one_mul,
      show (10 : ℕ) = 5 * 2 by decide, pow_mul, show (3 : ZMod 31) ^ 5 = -5 by decide]
    decide
  exact (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 11 31 by decide)).mp
    ⟨(ZMod.natCast_eq_natCast_iff _ _ 11).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using mod11),
      (ZMod.natCast_eq_natCast_iff _ _ 31).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using mod31)⟩

-- x.grp.cosets.lagrange.16(a)
theorem smallestPrimeDividingOrderBoundsProperSubgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (proper : H ≠ ⊤) {p : ℕ} (hp : p.Prime)
    (least : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    Nat.card H ≤ Nat.card G / p := by
  have positive : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have indexNotOne : H.index ≠ 1 := fun h => proper (Subgroup.index_eq_one.mp h)
  obtain ⟨q, hq, qdvd⟩ := Nat.exists_prime_and_dvd indexNotOne
  have pLower : p ≤ H.index :=
    (least q hq (qdvd.trans H.index_dvd_card)).trans (Nat.le_of_dvd positive qdvd)
  have exactSize : Nat.card H = Nat.card G / H.index := by
    rw [← H.index_mul_card, Nat.mul_div_cancel_left _ positive]
  rw [exactSize]
  exact Nat.div_le_div_left pLower hp.pos

-- x.grp.cosets.lagrange.16(b), add the subgroup sizes and count the common identity once.
theorem twoProperSubgroupsDoNotCoverOddOrderBySizes {G : Type*} [Group G] [Finite G]
    (odd : Odd (Nat.card G)) (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤) :
    (H : Set G) ∪ (K : Set G) ≠ Set.univ := by
  have nonOne : Nat.card G ≠ 1 := by
    intro eq
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp eq).1
    exact hH (Subsingleton.elim _ _)
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime nonOne
  have pDiv : p ∣ Nat.card G := Nat.minFac_dvd _
  have ge : 3 ≤ p := by
    have p2 := hp.two_le
    by_contra! h
    have eq : p = 2 := by omega
    rw [eq] at pDiv
    exact odd.not_two_dvd_nat pDiv
  have least (q : ℕ) (hq : q.Prime) (hqD : q ∣ Nat.card G) : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le hqD
  have boundH := (smallestPrimeDividingOrderBoundsProperSubgroup H hH hp least).trans
    (Nat.div_le_div_left ge (by decide))
  have boundK := (smallestPrimeDividingOrderBoundsProperSubgroup K hK hp least).trans
    (Nat.div_le_div_left ge (by decide))
  have together := Set.ncard_union_add_ncard_inter (H : Set G) (K : Set G)
  have positiveInter : 0 < ((H : Set G) ∩ (K : Set G)).ncard :=
    (Set.ncard_pos (s := (H : Set G) ∩ (K : Set G))).mpr ⟨1, H.one_mem, K.one_mem⟩
  intro union
  rw [union, Set.ncard_univ] at together
  change Nat.card G + ((H : Set G) ∩ (K : Set G)).ncard = Nat.card H + Nat.card K at together
  omega

-- x.grp.cosets.lagrange.17(a), the coset decomposition would give a finite group.
theorem finiteCosetSpaceForcesInfiniteSubgroup {G : Type*} [Group G] [Infinite G]
    (H : Subgroup G) [Finite (G ⧸ H)] : Infinite H := by
  by_contra! notInfinite
  let : Finite H := notInfinite
  have finiteG := Finite.of_equiv ((G ⧸ H) × H) (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm
  let : Finite G := finiteG
  exact not_finite G

-- x.grp.cosets.lagrange.17(c), the order-two subgroup of the nonzero reals.
theorem realUnitGroupHasTwoElementSubgroup : Infinite ℝˣ ∧ ∃ H : Subgroup ℝˣ, Nat.card H = 2 := by
  let into (n : ℕ) : ℝˣ := Units.mk0 ((n + 1 : ℕ) : ℝ) (by positivity)
  have inj : Function.Injective into := by
    intro n m h
    have he : (((n + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := congrArg Units.val h
    exact Nat.succ.inj (Nat.cast_injective he)
  refine ⟨Infinite.of_injective into inj, ⟨zpowers (-1 : ℝˣ), ?_⟩⟩
  rw [Nat.card_zpowers]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by simp) (fun h => by have he := congrArg Units.val h; norm_num at he)

end

section

open Finset Subgroup

private theorem lagrangeSquareIdentityCommutes {G : Type*} [Group G]
    (square : ∀ x : G, x ^ 2 = 1) (a b : G) : Commute a b := by
  have inv (x : G) : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by simpa only [pow_two] using square x)
  change a * b = b * a
  calc a * b = (a * b)⁻¹ := (inv (a * b)).symm
       _ = b * a := by rw [mul_inv_rev, inv a, inv b]

private def lagrangeKleinFourSubgroup {G : Type*} [Group G] (square : ∀ x : G, x ^ 2 = 1)
    (a b : G) : Subgroup G where
  carrier := {1, a, b, a * b}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    have aa : a * a = 1 := by simpa only [pow_two] using square a
    have bb : b * b = 1 := by simpa only [pow_two] using square b
    have cc : (a * b) * (a * b) = 1 := by simpa only [pow_two] using square (a * b)
    have ba : b * a = a * b := (lagrangeSquareIdentityCommutes square a b).eq.symm
    have ac : a * (a * b) = b := by rw [← mul_assoc, aa, one_mul]
    have cb : (a * b) * b = a := by rw [mul_assoc, bb, mul_one]
    have bc : b * (a * b) = a := ((lagrangeSquareIdentityCommutes square b (a * b)).eq).trans cb
    have ca : (a * b) * a = b := ((lagrangeSquareIdentityCommutes square (a * b) a).eq).trans ac
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [aa, bb, cc, ba, ac, cb, bc, ca]
  inv_mem' := by
    intro x hx
    have eq : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by simpa only [pow_two] using square x)
    exact eq.symm ▸ hx

private theorem lagrangeDistinctPair {G : Type*} [Group G] [Finite G] (bound : 3 ≤ Nat.card G) :
    ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ b ≠ a := by
  let : Fintype G := Fintype.ofFinite G
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  refine ⟨a, ?_⟩
  by_contra! no
  have sub : (Set.univ : Set G) ⊆ {1, a} := by
    intro x _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : x = 1
    · exact Or.inl h
    · exact Or.inr (no x ha h)
  have size := Set.ncard_le_ncard sub
  rw [Set.ncard_univ, Set.ncard_pair ha.symm] at size
  omega

-- x.grp.cosets.lagrange.15 and 18(a), the explicit four-element subgroup.
theorem lagrangeFindKleinFourWhenAllSquaresTrivial {G : Type*} [Group G] [Finite G]
    (bound : 3 ≤ Nat.card G) (square : ∀ x : G, x ^ 2 = 1) :
    ∃ H : Subgroup G, Nat.card H = 4 := by
  classical
  obtain ⟨a, b, ha, hb, hba⟩ := lagrangeDistinctPair bound
  let H := lagrangeKleinFourSubgroup square a b
  let s : Finset G := {1, a, b, a * b}
  have eq : (s : Set G) = H := by simp [s, H, lagrangeKleinFourSubgroup]
  have cOne : a * b ≠ 1 := by
    intro he
    have aa : a⁻¹ = a := inv_eq_iff_mul_eq_one.mpr (by simpa only [pow_two] using square a)
    exact hba ((inv_eq_of_mul_eq_one_right he).symm.trans aa)
  have ca : a * b ≠ a := fun e => hb (mul_left_cancel (e.trans (mul_one a).symm))
  have cb : a * b ≠ b := fun e => ha (mul_right_cancel (e.trans (one_mul b).symm))
  refine ⟨H, ?_⟩
  change (H : Set G).ncard = 4
  rw [← eq, Set.ncard_coe_finset]
  simp [s, ha.symm, hb.symm, hba.symm, cOne.symm, ca.symm, cb.symm]

private theorem lagrangeDivisorsOfTwicePrime {p d : ℕ} (hp : p.Prime) (hd : d ∣ 2 * p) :
    d = 1 ∨ d = 2 ∨ d = p ∨ d = 2 * p := by
  by_cases even : 2 ∣ d
  · obtain ⟨r, hr⟩ := even
    rw [hr] at hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd) with one | p'
    · exact Or.inr (Or.inl (by simp [hr, one]))
    · exact Or.inr (Or.inr (Or.inr (by rw [hr, p'])))
  · have co : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm
    rcases (Nat.dvd_prime hp).mp (co.dvd_of_dvd_mul_left hd) with one | p'
    · exact Or.inl one
    · exact Or.inr (Or.inr (Or.inl p'))

-- x.grp.cosets.lagrange.15, rule out the all-squares case by Lagrange applied to W.
theorem groupOfTwiceOddPrimeHasPrimeOrderElement {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (odd : Odd p) (hG : Nat.card G = 2 * p) :
    ∃ x : G, orderOf x = p := by
  have p3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k, hk⟩ := odd; omega
  by_contra absent
  have square (x : G) : x ^ 2 = 1 := by
    have d := orderOf_dvd_natCard x
    rw [hG] at d
    rcases lagrangeDivisorsOfTwicePrime hp d with one | two | prime | full
    · simp [orderOf_eq_one_iff.mp one]
    · exact orderOf_dvd_iff_pow_eq_one.mp (two ▸ dvd_rfl)
    · exact (absent ⟨x, prime⟩).elim
    · have ha : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
      have found : orderOf (x ^ 2) = p := by
        rw [IsOfFinOrder.orderOf_pow _ _ ha, full, Nat.gcd_eq_right (dvd_mul_right 2 p),
          Nat.mul_div_cancel_left _ (by decide)]
      exact (absent ⟨x ^ 2, found⟩).elim
  obtain ⟨W, hW⟩ := lagrangeFindKleinFourWhenAllSquaresTrivial (by omega) square
  have d := Subgroup.card_dvd_of_le (show W ≤ ⊤ from le_top)
  rw [hW, Subgroup.card_top, hG] at d
  have even := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (show 2 * 2 ∣ 2 * p from d)
  exact odd.not_two_dvd_nat even

-- x.grp.cosets.lagrange.18(a), for a prime-power order a nonidentity element yields an order-p power.
theorem lagrangePrimePowerGroupHasPrimeOrderElement {G : Type*} [Group G] [Finite G] {p k : ℕ}
    (hp : p.Prime) (positive : 0 < k) (hG : Nat.card G = p ^ k) : ∃ x : G, orderOf x = p := by
  let : Fintype G := Fintype.ofFinite G
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hG]
    exact one_lt_pow₀ hp.one_lt positive.ne')
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have div := orderOf_dvd_natCard a
  rw [hG] at div
  obtain ⟨j, _, order⟩ := (Nat.dvd_prime_pow hp).mp div
  have jPositive : 0 < j := by
    by_contra! z
    have j0 : j = 0 := by omega
    rw [j0, pow_zero] at order
    exact ha (orderOf_eq_one_iff.mp order)
  have pDvd : p ∣ orderOf a := order ▸ dvd_pow_self p jPositive.ne'
  exact ⟨a ^ (orderOf a / p),
    orderOf_pow_orderOf_div (orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)).ne' pDvd⟩

private theorem lagrangeEightOrderCases {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 8)
    (x : G) : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 ∨ orderOf x = 8 := by
  have div := orderOf_dvd_natCard x
  rw [hG] at div
  have bound := Nat.le_of_dvd (by decide : 0 < 8) div
  have pos := Nat.pos_of_dvd_of_pos div (by decide : 0 < 8)
  interval_cases orderOf x <;> first | decide | norm_num at div

-- x.grp.cosets.lagrange.18(a), either a power fills order 4, or use the subgroup W.
theorem lagrangeGroupOfOrderEightHasOrderFourSubgroup {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 8) : ∃ H : Subgroup G, Nat.card H = 4 := by
  by_cases existsOrderFour : ∃ a : G, orderOf a = 4
  · obtain ⟨a, ha⟩ := existsOrderFour
    exact ⟨zpowers a, (Nat.card_zpowers a).trans ha⟩
  · have square (x : G) : x ^ 2 = 1 := by
      rcases lagrangeEightOrderCases hG x with one | two | four | eight
      · simp [orderOf_eq_one_iff.mp one]
      · exact orderOf_dvd_iff_pow_eq_one.mp (two ▸ dvd_rfl)
      · exact (existsOrderFour ⟨x, four⟩).elim
      · have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
        have order : orderOf (x ^ 2) = 4 := by
          rw [IsOfFinOrder.orderOf_pow _ _ finite, eight]
          decide
        exact (existsOrderFour ⟨x ^ 2, order⟩).elim
    exact lagrangeFindKleinFourWhenAllSquaresTrivial (by omega) square

-- x.grp.cosets.lagrange.18(a), trivial and prime orders have no intermediate divisors.
theorem lagrangeOneOrPrimeConverseOrder {G : Type*} [Group G] [Finite G]
    (size : Nat.card G = 1 ∨ (Nat.card G).Prime) (d : ℕ) (dvd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  rcases size with one | prime
  · rw [one] at dvd
    exact ⟨⊥, Subgroup.card_bot.trans (Nat.dvd_one.mp dvd).symm⟩
  · rcases (Nat.dvd_prime prime).mp dvd with one | full
    · exact ⟨⊥, Subgroup.card_bot.trans one.symm⟩
    · exact ⟨⊤, Subgroup.card_top.trans full.symm⟩

theorem lagrangePrimeSquareConverseOrder {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (card : Nat.card G = p ^ 2) (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  rw [card] at hd
  obtain ⟨j, jle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases j
  · exact ⟨⊥, by simp⟩
  · obtain ⟨a, ha⟩ := lagrangePrimePowerGroupHasPrimeOrderElement hp (by decide : 0 < 2) card
    exact ⟨zpowers a, by simpa only [Nat.card_zpowers, pow_one] using ha⟩
  · exact ⟨⊤, Subgroup.card_top.trans card⟩

theorem lagrangeEightConverseOrder {G : Type*} [Group G] [Finite G]
    (card : Nat.card G = 8) (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  rw [card] at hd
  obtain ⟨j, jle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
  interval_cases j
  · exact ⟨⊥, by simp⟩
  · obtain ⟨a, ha⟩ := lagrangePrimePowerGroupHasPrimeOrderElement Nat.prime_two (by decide : 0 < 3) card
    exact ⟨zpowers a, by simpa only [Nat.card_zpowers, pow_one] using ha⟩
  · exact lagrangeGroupOfOrderEightHasOrderFourSubgroup card
  · exact ⟨⊤, Subgroup.card_top.trans card⟩

theorem lagrangeTwiceOddPrimeConverseOrder {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (odd : Odd p) (card : Nat.card G = 2 * p)
    (evenOrderInvolution : ∃ t : G, orderOf t = 2)
    (d : ℕ) (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  rw [card] at hd
  rcases lagrangeDivisorsOfTwicePrime hp hd with one | two | prime | full
  · exact ⟨⊥, Subgroup.card_bot.trans one.symm⟩
  · obtain ⟨a, ha⟩ := evenOrderInvolution
    exact ⟨zpowers a, (Nat.card_zpowers a).trans (ha.trans two.symm)⟩
  · obtain ⟨a, ha⟩ := groupOfTwiceOddPrimeHasPrimeOrderElement hp odd card
    exact ⟨zpowers a, (Nat.card_zpowers a).trans (ha.trans prime.symm)⟩
  · exact ⟨⊤, Subgroup.card_top.trans (card.trans full.symm)⟩

-- The two intermediate subgroup orders at size 15 follow from the quoted Cauchy result.
theorem lagrangeFifteenConverseOrder {G : Type*} [Group G] [Finite G] (card : Nat.card G = 15)
    (d : ℕ) (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  have classify : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by
    rw [card] at hd
    have dPos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 15)
    have dBnd := Nat.le_of_dvd (by decide : 0 < 15) hd
    interval_cases d <;> first | decide | norm_num at hd
  rcases classify with one | three | five | full
  · exact ⟨⊥, Subgroup.card_bot.trans one.symm⟩
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [card]; decide)
    exact ⟨zpowers a, (Nat.card_zpowers a).trans (ha.trans three.symm)⟩
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 5 (by rw [card]; decide)
    exact ⟨zpowers a, (Nat.card_zpowers a).trans (ha.trans five.symm)⟩
  · exact ⟨⊤, Subgroup.card_top.trans (card.trans full.symm)⟩

end

section

open Subgroup

private theorem lagrangeAdvancedOrderFromProperDivisors {G : Type*} [Monoid G] (x : G) (n : ℕ)
    (period : x ^ n = 1) (positive : 0 < n)
    (reject : ∀ i : Fin n, 0 < i.val → i.val ∣ n → x ^ i.val ≠ 1) : orderOf x = n := by
  have divides := orderOf_dvd_of_pow_eq_one period
  have pos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, period⟩)
  have bound := Nat.le_of_dvd positive divides
  by_contra neq
  exact reject ⟨orderOf x, lt_of_le_of_ne bound neq⟩ pos divides (pow_orderOf_eq_one x)

private theorem lagrangeCardElevenUnits : Nat.card (ZMod 11)ˣ = 10 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem lagrangeCardThirtyOneUnits : Nat.card (ZMod 31)ˣ = 30 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem lagrangeOrderDvdTenRootTest (x : (ZMod 31)ˣ) : x ^ 340 = 1 ↔ x ^ 10 = 1 := by
  have d : orderOf x ∣ 30 := lagrangeCardThirtyOneUnits ▸ orderOf_dvd_natCard x
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro test
    exact (by decide : Nat.gcd 30 340 = 10) ▸ Nat.dvd_gcd d test
  · exact fun test => test.trans (by decide)

-- x.grp.cosets.lagrange.14(c), the ten good powers of a generator modulo 31.
theorem lagrangeTenSuccessfulBasesModuloThirtyOne :
    Nat.card {x : (ZMod 31)ˣ // x ^ 340 = 1} = 10 := by
  let g : (ZMod 31)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have go : orderOf g = 30 := by
    rw [← orderOf_units]
    exact lagrangeAdvancedOrderFromProperDivisors _ _ (by decide) (by decide) (by decide)
  let name (j : Fin 30) := g ^ j.val
  have nameInjective : Function.Injective name := by
    intro i j h
    change g ^ i.val = g ^ j.val at h
    have mod := (IsOfFinOrder.pow_eq_pow_iff_modEq (orderOf_pos_iff.mp
      (show 0 < orderOf g by rw [go]; decide))).mp h
    rw [go] at mod
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using mod)
  let ref : Fin 30 ≃ (ZMod 31)ˣ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, lagrangeCardThirtyOneUnits])
  let equiv : Fin 30 ≃ (ZMod 31)ˣ := Equiv.ofBijective name
    ⟨nameInjective, nameInjective.surjective_of_finite ref⟩
  have identifies : ∀ j : Fin 30, (3 ∣ j.val) ↔ (equiv j) ^ 340 = 1 := by
    intro j
    rw [lagrangeOrderDvdTenRootTest]
    change 3 ∣ j.val ↔ (g ^ j.val) ^ 10 = 1
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, go]
    omega
  calc
    Nat.card {x : (ZMod 31)ˣ // x ^ 340 = 1} =
        Nat.card {j : Fin 30 // 3 ∣ j.val} :=
      (Nat.card_congr (equiv.subtypeEquiv identifies)).symm
    _ = 10 := by rw [Nat.card_eq_fintype_card]; decide

-- x.grp.cosets.lagrange.14(c), CRT pairs every good residue with an arbitrary unit modulo 11.
theorem lagrangeComposite341HasOneHundredOfThreeHundredBases :
    Nat.card {a : (ZMod 341)ˣ // a ^ 340 = 1} = 100 ∧ Nat.card (ZMod 341)ˣ = 300 := by
  let e : (ZMod 341)ˣ ≃* (ZMod 11)ˣ × (ZMod 31)ˣ := (Units.mapEquiv
    (ZMod.chineseRemainder (show Nat.Coprime 11 31 by decide)).toMulEquiv).trans MulEquiv.prodUnits
  have always (x : (ZMod 11)ˣ) : x ^ 340 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((lagrangeCardElevenUnits ▸ orderOf_dvd_natCard x).trans
      (by decide : (10 : ℕ) ∣ 340))
  have identify (x : (ZMod 341)ˣ) : x ^ 340 = 1 ↔ (e x).2 ^ 340 = 1 := by
    constructor
    · intro h
      have hh : (e x) ^ 340 = 1 := by rw [← map_pow, h, map_one]
      exact congrArg Prod.snd hh
    · intro h
      apply e.injective
      rw [map_pow, map_one]
      exact Prod.ext (always (e x).1) h
  let splitPairs : {x : (ZMod 11)ˣ × (ZMod 31)ˣ // x.2 ^ 340 = 1} ≃
      (ZMod 11)ˣ × {u : (ZMod 31)ˣ // u ^ 340 = 1} :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let split := (e.toEquiv.subtypeEquiv identify).trans splitPairs
  constructor
  · rw [Nat.card_congr split, Nat.card_prod, lagrangeCardElevenUnits, lagrangeTenSuccessfulBasesModuloThirtyOne]
  · rw [Nat.card_congr e.toEquiv, Nat.card_prod, lagrangeCardElevenUnits, lagrangeCardThirtyOneUnits]

end

section

private abbrev lagrangeIntegerRationals : AddSubgroup ℚ := AddSubgroup.zmultiples (1 : ℚ)

-- x.grp.cosets.lagrange.17(b), dyadic fractions in (0,1) give distinct cosets of the integers.
theorem lagrangeIntegersInsideRationalsHaveInfiniteCosetSpace :
    Infinite lagrangeIntegerRationals ∧ Infinite (ℚ ⧸ lagrangeIntegerRationals) := by
  let f (z : ℤ) : lagrangeIntegerRationals := ⟨(z : ℚ), ⟨z, by simp [zsmul_eq_mul]⟩⟩
  have fInj : Function.Injective f := by
    intro x y he
    have eq : (x : ℚ) = (y : ℚ) := congrArg Subtype.val he
    exact_mod_cast eq
  refine ⟨Infinite.of_injective f fInj, ?_⟩
  let r (i : ℕ) : ℚ := (1 / 2 : ℚ) ^ (i + 1)
  let e (i : ℕ) : ℚ ⧸ lagrangeIntegerRationals := QuotientAddGroup.mk (r i)
  have different {i j : ℕ} (h : i < j) : e i ≠ e j := by
    intro eq
    change (↑(r i) : ℚ ⧸ lagrangeIntegerRationals) = ↑(r j) at eq
    have mem : r i - r j ∈ lagrangeIntegerRationals := QuotientAddGroup.eq_iff_sub_mem.mp eq
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    have displayed : (z : ℚ) = r i - r j := by simpa [zsmul_eq_mul] using hz
    have rPos : 0 < r j := by dsimp [r]; positivity
    have rSmall : r i < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have descending : r j < r i :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ h)
    have lo : (0 : ℚ) < z := by rw [displayed]; linarith
    have hi : (z : ℚ) < 1 := by rw [displayed]; linarith
    have zlo : (0 : ℤ) < z := by exact_mod_cast lo
    have zhi : z < (1 : ℤ) := by exact_mod_cast hi
    omega
  apply Infinite.of_injective e
  intro i j eq
  rcases lt_trichotomy i j with hi | same | hj
  · exact (different hi eq).elim
  · exact same
  · exact (different hj eq.symm).elim

end

section

open Finset Subgroup

-- x.grp.cosets.lagrange.18(b), equal nonidentity left cosets force x∈H.
theorem lagrangeIndexTwoSubgroupContainsAllSquares {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (index : H.index = 2) (x : G) : x ^ 2 ∈ H := by
  by_cases inside : x ∈ H
  · exact H.pow_mem inside 2
  by_contra outside
  let a : G ⧸ H := QuotientGroup.mk (1 : G)
  let b : G ⧸ H := QuotientGroup.mk x
  let c : G ⧸ H := QuotientGroup.mk (x ^ 2)
  have ab : a ≠ b := fun eq => inside (by simpa using QuotientGroup.eq.mp eq)
  have ac : a ≠ c := fun eq => outside (by simpa using QuotientGroup.eq.mp eq)
  have bc : b ≠ c := by
    intro he
    have mem := QuotientGroup.eq.mp he
    rw [pow_two, ← mul_assoc, inv_mul_cancel, one_mul] at mem
    exact inside mem
  have count : ({a, b, c} : Set (G ⧸ H)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simpa using And.intro ab ac), Set.ncard_pair bc]
  have upper := Set.ncard_le_card ({a, b, c} : Set (G ⧸ H))
  rw [count] at upper
  change 3 ≤ H.index at upper
  omega

private abbrev AdvancedSL2Three := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
private def advancedSLNegIdentity : AdvancedSL2Three := ⟨(-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)), by decide⟩
private def advancedSLQuarterTurn : AdvancedSL2Three :=
  ⟨![![0, -1], ![1, 0]], by decide⟩
private def advancedSLRootsOfThree : Finset AdvancedSL2Three :=
  univ.filter (fun x => x ^ 3 = 1)
private def advancedSLForced : Finset AdvancedSL2Three :=
  advancedSLRootsOfThree ∪ advancedSLRootsOfThree.image (advancedSLNegIdentity * ·)

set_option maxRecDepth 8192 in
theorem lagrangeSL2ThreeOrderCounts :
    Fintype.card AdvancedSL2Three = 24 ∧
    #{x : AdvancedSL2Three | x ^ 2 = 1 ∧ x ≠ 1} = 1 ∧
    #{x : AdvancedSL2Three | x ^ 3 = 1 ∧ x ≠ 1} = 8 ∧
    #{x : AdvancedSL2Three | x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 6 ∧
    #{x : AdvancedSL2Three | x ^ 6 = 1 ∧ x ^ 3 ≠ 1 ∧ x ^ 2 ≠ 1} = 8 ∧
    (∀ x : AdvancedSL2Three, x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 = advancedSLNegIdentity) := by
  decide

-- x.grp.cosets.lagrange.18(b), the eighteen forced elements of an alleged order-twelve subgroup.
set_option maxRecDepth 8192 in
theorem lagrangeSL2ThreeHasNoOrderTwelveSubgroup (H : Subgroup AdvancedSL2Three) :
    Nat.card H ≠ 12 := by
  intro card
  have cat := lagrangeSL2ThreeOrderCounts.1
  have full : Nat.card AdvancedSL2Three = 24 := by simpa only [Nat.card_eq_fintype_card] using cat
  have hi := H.index_mul_card
  rw [card, full] at hi
  have idx : H.index = 2 := by omega
  have sq := lagrangeIndexTwoSubgroupContainsAllSquares H idx
  have turn : advancedSLQuarterTurn ^ 2 = advancedSLNegIdentity := by decide
  have negIn : advancedSLNegIdentity ∈ H := turn ▸ sq advancedSLQuarterTurn
  have allRoots (x : AdvancedSL2Three) (hx : x ∈ advancedSLRootsOfThree) : x ∈ H := by
    have cube := (Finset.mem_filter.mp hx).2
    have eq : (x ^ 2) ^ 2 = x := by
      rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_succ, cube, one_mul]
    exact eq ▸ H.pow_mem (sq x) 2
  have allForced : (advancedSLForced : Set AdvancedSL2Three) ⊆ H := by
    intro x hx
    rcases Finset.mem_union.mp hx with first | second
    · exact allRoots x first
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp second
      exact H.mul_mem negIn (allRoots y hy)
  have lower := Set.ncard_le_ncard allForced
  rw [Set.ncard_coe_finset] at lower
  have forced : advancedSLForced.card = 18 := by decide
  change advancedSLForced.card ≤ Nat.card H at lower
  omega

end

section

open Finset Subgroup

-- x.grp.cosets.lagrange.04(c), disjoint two-element sets fit among the eight nonidentity elements.
theorem exerciseAtMostFourOrderThreeSubgroups {G : Type*} [Group G] [Fintype G]
    (size : Fintype.card G = 9) :
    (primeSubgroupsForExercise11 (G := G) 3).card ≤ 4 := by
  classical
  have inside : (univ.filter (fun x : G => orderOf x = 3)) ⊆ (univ : Finset G).erase 1 := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    have order := (Finset.mem_filter.mp hx).2
    rintro rfl
    simp at order
  have bound := Finset.card_le_card inside
  change orderCountForExercise11 (G := G) 3 ≤ ((univ : Finset G).erase 1).card at bound
  rw [elementsOfPrimeOrderCount 3 Nat.prime_three, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, size] at bound
  omega

-- x.grp.cosets.lagrange.05, use the same verified order of the four counting steps as in Proof A.
theorem exerciseOrderByLeftClassCount {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card G = Nat.card (LeftClasses H) * Nat.card H :=
  (lagrangeByEqualBlocks H).1

-- x.grp.cosets.lagrange.06(a), rule out subgroup orders 1 and prime.
theorem exerciseMinimumOrderForSubgroupWithoutGenerator {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (absent : ∀ x : G, orderOf x ≠ Nat.card H) : 4 ≤ Nat.card G := by
  have hp : ¬ (Nat.card H).Prime := by
    intro prime
    have cyclic := (primeOrderBySubgroupDivisors (G := H) _ prime rfl).2.2
    obtain ⟨g, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    exact absent g.val ((Subgroup.orderOf_coe g).trans (orderOf_eq_card_of_zpowers_eq_top gen))
  have h1 : Nat.card H ≠ 1 := fun eq => absent 1 (orderOf_one.trans eq.symm)
  have size : 4 ≤ Nat.card H := by
    have pos : 0 < Nat.card H := Nat.card_pos
    by_contra! h
    interval_cases Nat.card H
    · exact h1 rfl
    · exact hp Nat.prime_two
    · exact hp Nat.prime_three
  exact size.trans (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H))

end

end Exercises

end Arche.Lessons.Cosets.Lagrange
