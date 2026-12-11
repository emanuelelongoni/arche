import Mathlib

namespace Arche.Lessons.Foundations.CoprimeOrders

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private theorem commonDivisorForcesIdentity {z : G} {m n : ℕ} (coprime : m.Coprime n)
    (hm : orderOf z ∣ m) (hn : orderOf z ∣ n) : z = 1 := by
  have hd := Nat.dvd_gcd hm hn
  rw [coprime.gcd_eq_one, Nat.dvd_one] at hd
  exact orderOf_eq_one_iff.mp hd

private theorem productOrderDvdLcm {a b : G} (h : Commute a b) :
    orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b) := by
  apply orderOf_dvd_of_pow_eq_one
  rw [h.mul_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
    orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), mul_one]

private theorem productOrderDvdProduct {a b : G} (h : Commute a b) :
    orderOf (a * b) ∣ orderOf a * orderOf b :=
  (productOrderDvdLcm h).trans (Nat.lcm_dvd_mul _ _)

private theorem powerInBoth {a b : G} (h : Commute a b) {k : ℕ}
    (hk : (a * b) ^ k = 1) : a ^ k = (b ^ k)⁻¹ := by
  rw [h.mul_pow] at hk
  exact eq_inv_of_mul_eq_one_left hk

-- grp.foundations.commuting-coprime-orders.proof-powers-meet-trivially
theorem coprimeIntersection {a b : G} (hc : (orderOf a).Coprime (orderOf b)) :
    zpowers a ⊓ zpowers b = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  exact mem_bot.mpr (commonDivisorForcesIdentity hc
    (orderOf_dvd_of_mem_zpowers hz.1) (orderOf_dvd_of_mem_zpowers hz.2))

theorem coprimeOrderByIntersection {a b : G} (h : Commute a b)
    (hc : (orderOf a).Coprime (orderOf b)) : orderOf (a * b) = orderOf a * orderOf b := by
  let k := orderOf (a * b)
  have he := powerInBoth h (pow_orderOf_eq_one (a * b))
  have az : a ^ k ∈ zpowers a ⊓ zpowers b :=
    ⟨(zpowers a).pow_mem (mem_zpowers a) k, he ▸ (zpowers b).inv_mem
      ((zpowers b).pow_mem (mem_zpowers b) k)⟩
  have ha : a ^ k = 1 := mem_bot.mp (coprimeIntersection hc ▸ az)
  have hb : b ^ k = 1 := by rw [ha, eq_comm, inv_eq_one] at he; exact he
  exact Nat.dvd_antisymm (productOrderDvdProduct h)
    (hc.mul_dvd_of_dvd_of_dvd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb))

private theorem killRightFactor {a b : G} (h : Commute a b) {k : ℕ} (hk : (a * b) ^ k = 1) :
    orderOf a ∣ k * orderOf b := by
  apply orderOf_dvd_of_pow_eq_one
  calc a ^ (k * orderOf b) = (a * b) ^ (k * orderOf b) := by
        rw [h.mul_pow, Nat.mul_comm k, pow_mul b, pow_orderOf_eq_one, one_pow, mul_one]
    _ = 1 := by rw [pow_mul, hk, one_pow]

-- grp.foundations.commuting-coprime-orders.proof-raise-to-kill-one-factor
theorem coprimeOrderByKillingFactors {a b : G} (h : Commute a b)
    (hc : (orderOf a).Coprime (orderOf b)) : orderOf (a * b) = orderOf a * orderOf b := by
  have hk := pow_orderOf_eq_one (a * b)
  have hs : (b * a) ^ orderOf (a * b) = 1 := by rw [h.symm.eq, hk]
  exact Nat.dvd_antisymm (productOrderDvdProduct h) (hc.mul_dvd_of_dvd_of_dvd
    (hc.dvd_of_dvd_mul_right (killRightFactor h hk))
    (hc.symm.dvd_of_dvd_mul_right (killRightFactor h.symm hs)))

private theorem natBezout {m n : ℕ} (hc : m.Coprime n) :
    ∃ u v : ℤ, u * (m : ℤ) + v * (n : ℤ) = 1 := by
  refine ⟨Int.gcdA (m : ℤ) (n : ℤ), Int.gcdB (m : ℤ) (n : ℤ), ?_⟩
  have bezout := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  rw [Int.gcd_natCast_natCast, hc.gcd_eq_one] at bezout
  simpa only [Nat.cast_one, mul_comm] using bezout.symm

private theorem recoveryLeft {a b : G} (h : Commute a b) {u v : ℤ}
    (hbez : u * (orderOf a : ℤ) + v * (orderOf b : ℤ) = 1) :
    (a * b) ^ (v * (orderOf b : ℤ)) = a := by
  have kill (x : G) (t : ℤ) : x ^ (t * (orderOf x : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have complement : v * (orderOf b : ℤ) = 1 - u * (orderOf a : ℤ) := by linarith
  rw [h.mul_zpow, kill b v, mul_one, complement, zpow_sub, kill a u, inv_one, mul_one, zpow_one]

-- grp.foundations.commuting-coprime-orders.proof-bezout-recovers-the-factors
theorem recoverFactorsWithBezout {a b : G} (h : Commute a b) {u v : ℤ}
    (hbez : u * (orderOf a : ℤ) + v * (orderOf b : ℤ) = 1) :
    (a * b) ^ (v * (orderOf b : ℤ)) = a ∧ (a * b) ^ (u * (orderOf a : ℤ)) = b := by
  refine ⟨recoveryLeft h hbez, ?_⟩
  rw [h.eq]
  exact recoveryLeft h.symm (by linarith)

theorem coprimeOrderByRecovery {a b : G} (h : Commute a b)
    (hc : (orderOf a).Coprime (orderOf b)) :
    orderOf (a * b) = orderOf a * orderOf b ∧ zpowers a ⊔ zpowers b = zpowers (a * b) := by
  obtain ⟨u, v, hbez⟩ := natBezout hc
  obtain ⟨ha, hb⟩ := recoverFactorsWithBezout h hbez
  have amem := mem_zpowers_iff.mpr ⟨_, ha⟩
  have bmem := mem_zpowers_iff.mpr ⟨_, hb⟩
  refine ⟨Nat.dvd_antisymm (productOrderDvdProduct h) ?_, le_antisymm ?_ ?_⟩
  · exact hc.mul_dvd_of_dvd_of_dvd (orderOf_dvd_of_mem_zpowers amem) (orderOf_dvd_of_mem_zpowers bmem)
  · exact sup_le (zpowers_le.mpr amem) (zpowers_le.mpr bmem)
  · apply zpowers_le.mpr
    exact (zpowers a ⊔ zpowers b).mul_mem
      (show a ∈ zpowers a ⊔ zpowers b from (le_sup_left : zpowers a ≤ zpowers a ⊔ zpowers b) (mem_zpowers a))
      (show b ∈ zpowers a ⊔ zpowers b from (le_sup_right : zpowers b ≤ zpowers a ⊔ zpowers b) (mem_zpowers b))

private theorem orderCoprimeToTail {a : G} {l : List G}
    (h : ∀ b ∈ l, (orderOf a).Coprime (orderOf b)) :
    (orderOf a).Coprime (l.map orderOf).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Nat.coprime_mul_iff_right]
    exact ⟨h b (by simp), ih (fun c hc => h c (by simp [hc]))⟩

-- grp.foundations.pairwise-coprime-orders-product.proof-induct-on-the-number-of-factors
theorem pairwiseCoprimeOrderByInduction (l : List G) (commuting : l.Pairwise Commute)
    (coprime : l.Pairwise (fun a b => (orderOf a).Coprime (orderOf b))) :
    orderOf l.prod = (l.map orderOf).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ac, cs⟩ := List.pairwise_cons.mp commuting
    obtain ⟨ah, hs⟩ := List.pairwise_cons.mp coprime
    have commute := Commute.list_prod_right l a ac
    have cop : (orderOf a).Coprime (orderOf l.prod) := ih cs hs ▸ orderCoprimeToTail ah
    rw [List.prod_cons, List.map_cons, List.prod_cons, coprimeOrderByIntersection commute cop, ih cs hs]

-- grp.foundations.order-of-commuting-product.proof-raise-to-kill-one-factor
theorem commutingBoundsByKillingFactors {a b : G} (h : Commute a b)
    (ha : IsOfFinOrder a) (_hb : IsOfFinOrder b) :
    orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b) ∧
      Nat.lcm (orderOf a) (orderOf b) / Nat.gcd (orderOf a) (orderOf b) ∣ orderOf (a * b) := by
  let m := orderOf a
  let n := orderOf b
  let d := m.gcd n
  let k := orderOf (a * b)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ ha.orderOf_pos
  have md : d ∣ m := Nat.gcd_dvd_left _ _
  have nd : d ∣ n := Nat.gcd_dvd_right _ _
  have ml : d ∣ m.lcm n := md.trans (Nat.dvd_lcm_left _ _)
  have cop : (m / d).Coprime (n / d) := Nat.coprime_div_gcd_div_gcd dp
  have strip (x y : ℕ) (xd : d ∣ x) (yd : d ∣ y) (hdiv : x ∣ k * y) :
      x / d ∣ k * (y / d) := by
    apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [Nat.mul_div_cancel' xd, mul_left_comm, Nat.mul_div_cancel' yd]
    exact hdiv
  have hk := pow_orderOf_eq_one (a * b)
  have hks : (b * a) ^ k = 1 := by rw [h.symm.eq]; exact hk
  have left := cop.dvd_of_dvd_mul_right (strip m n md nd (killRightFactor h hk))
  have right := cop.symm.dvd_of_dvd_mul_right (strip n m nd md (killRightFactor h.symm hks))
  have sizes : (m / d) * (n / d) = m.lcm n / d := by
    apply Nat.eq_of_mul_eq_mul_left dp
    apply Nat.eq_of_mul_eq_mul_left dp
    calc d * (d * ((m / d) * (n / d))) = (d * (m / d)) * (d * (n / d)) := by ac_rfl
      _ = m * n := by rw [Nat.mul_div_cancel' md, Nat.mul_div_cancel' nd]
      _ = d * (d * (m.lcm n / d)) := by rw [Nat.mul_div_cancel' ml]; exact (Nat.gcd_mul_lcm m n).symm
  exact ⟨productOrderDvdLcm h, sizes ▸ cop.mul_dvd_of_dvd_of_dvd left right⟩

-- grp.foundations.order-of-commuting-product.proof-measure-the-shared-powers
theorem commutingBoundsBySharedPowers {a b : G} (h : Commute a b)
    (ha : IsOfFinOrder a) (_hb : IsOfFinOrder b) :
    let c := Nat.card (zpowers a ⊓ zpowers b : Subgroup G)
    let L := Nat.lcm (orderOf a) (orderOf b)
    let d := Nat.gcd (orderOf a) (orderOf b)
    orderOf (a * b) ∣ L ∧ c ∣ d ∧ L / c ∣ orderOf (a * b) ∧ L / d ∣ orderOf (a * b) ∧
      (zpowers a ⊓ zpowers b = ⊥ → orderOf (a * b) = L) := by
  intro c L d
  let C := zpowers a ⊓ zpowers b
  have ca : c ∣ orderOf a := by rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le inf_le_left
  have cb : c ∣ orderOf b := by rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le inf_le_right
  have cd : c ∣ d := Nat.dvd_gcd ca cb
  have dl : d ∣ L := (Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_left _ _)
  have cl : c ∣ L := cd.trans dl
  have cp := Nat.pos_of_dvd_of_pos ca ha.orderOf_pos
  let k := orderOf (a * b)
  have he := powerInBoth h (pow_orderOf_eq_one (a * b))
  have az : a ^ k ∈ C := by
    refine ⟨(zpowers a).pow_mem (mem_zpowers a) k, ?_⟩
    rw [he]
    exact (zpowers b).inv_mem ((zpowers b).pow_mem (mem_zpowers b) k)
  have hpow : (a ^ k) ^ c = 1 := by
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a ^ k, az⟩ : C)))
  have left : orderOf a ∣ k * c := orderOf_dvd_of_pow_eq_one (by rwa [pow_mul])
  have right : orderOf b ∣ k * c := by
    rw [he, inv_pow, inv_eq_one] at hpow
    exact orderOf_dvd_of_pow_eq_one (by rwa [pow_mul])
  have main : L / c ∣ k := by
    apply Nat.dvd_of_mul_dvd_mul_right cp
    rw [Nat.div_mul_cancel cl]
    exact Nat.lcm_dvd left right
  refine ⟨productOrderDvdLcm h, cd, main, ?_, ?_⟩
  · have intermediate : L / d ∣ L / c := by
      apply (Nat.dvd_div_iff_mul_dvd cl).mpr
      exact (Nat.mul_dvd_mul cd (dvd_refl (L / d))).trans (by rw [Nat.mul_div_cancel' dl])
    exact intermediate.trans main
  · intro ht
    have one : c = 1 := by change Nat.card (C : Subgroup G) = 1; rw [show C = ⊥ from ht, Subgroup.card_bot]
    rw [one, Nat.div_one] at main
    exact Nat.dvd_antisymm (productOrderDvdLcm h) main

private def Factorises (g : G) (m n : ℕ) (p : G × G) : Prop :=
  p.1 * p.2 = g ∧ Commute p.1 p.2 ∧ orderOf p.1 = m ∧ orderOf p.2 = n

private theorem factorOrderByGcd {g : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hg : orderOf g = m * n)
    {u v : ℤ} (hbez : u * (m : ℤ) + v * (n : ℤ) = 1) :
    orderOf (g ^ (v * (n : ℤ))) = m := by
  let c := Int.gcd (m : ℤ) v
  have hc : c = 1 := by
    have hu : (c : ℤ) ∣ u * (m : ℤ) := dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
    have hv : (c : ℤ) ∣ v * (n : ℤ) := dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _
    have hd := dvd_add hu hv
    rw [hbez] at hd
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (show (c : ℤ) ∣ (1 : ℤ) from hd))
  have hgcd : (m * n).gcd (v * (n : ℤ)).natAbs = n := by
    have h := Int.gcd_eq_natAbs_gcd_natAbs ((m : ℤ) * (n : ℤ)) (v * (n : ℤ))
    rw [← Nat.cast_mul, Int.natAbs_natCast] at h
    rw [← h, Nat.cast_mul, Int.gcd_mul_right]
    change c * ((n : ℤ).natAbs) = n
    rw [hc, one_mul, Int.natAbs_natCast]
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (hg.symm ▸ Nat.mul_pos hm hn)
  rw [← orderOf_pow_natAbs, hf.orderOf_pow, hg, hgcd, Nat.mul_div_cancel _ hn]

-- grp.foundations.coprime-factorisation.proof-bezout-split
theorem factorisationForAnyBezout {g : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : orderOf g = m * n) {u v : ℤ} (hbez : u * (m : ℤ) + v * (n : ℤ) = 1) :
    Factorises g m n (g ^ (v * (n : ℤ)), g ^ (u * (m : ℤ))) := by
  have product : g ^ (v * (n : ℤ)) * g ^ (u * (m : ℤ)) = g := by
    rw [← zpow_add, show v * (n : ℤ) + u * (m : ℤ) = 1 by linarith, zpow_one]
  refine ⟨product, (Commute.refl g).zpow_zpow _ _, ?_, ?_⟩
  · exact factorOrderByGcd hm hn hg hbez
  · exact factorOrderByGcd hn hm (hg.trans (Nat.mul_comm m n)) (by linarith)

theorem factorisationUniqueByBezout {g : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : orderOf g = m * n) (hc : m.Coprime n) :
    ∃! p : G × G, Factorises g m n p := by
  obtain ⟨u, v, hbez⟩ := natBezout hc
  refine ⟨_, factorisationForAnyBezout hm hn hg hbez, ?_⟩
  rintro ⟨x, y⟩ ⟨hproduct, hcommute, hx, hy⟩
  have recovered := recoverFactorsWithBezout hcommute (u := u) (v := v) (by rwa [hx, hy])
  rw [hproduct, hx, hy] at recovered
  exact Prod.ext recovered.1.symm recovered.2.symm

private theorem orderOfPowerByDivisor {g : G} {m : ℕ} (hf : IsOfFinOrder g)
    (hm : m ∣ orderOf g) : orderOf (g ^ m) = orderOf g / m := by
  rw [hf.orderOf_pow, Nat.gcd_eq_right hm]

private theorem commuteOfSharedGenerator {g x y : G} (hx : x ∈ zpowers g) (hy : y ∈ zpowers g) :
    Commute x y := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
  exact (Commute.refl g).zpow_zpow i j

private theorem equalityFromQuotients {x y x' y' : G} (e : x * y = x' * y') :
    x'⁻¹ * x = y' * y⁻¹ := by
  calc x'⁻¹ * x = x'⁻¹ * (x * y) * y⁻¹ := by simp [mul_assoc]
    _ = y' * y⁻¹ := by rw [e]; simp

private theorem equalFactorsOfIdentityQuotient {x y x' y' : G}
    (e : x'⁻¹ * x = y' * y⁻¹) (h : x'⁻¹ * x = 1) : x = x' ∧ y = y' := by
  refine ⟨?_, ?_⟩
  · exact (inv_mul_eq_one.mp h).symm
  · exact (mul_inv_eq_one.mp (e.symm.trans h)).symm

-- grp.foundations.coprime-factorisation.proof-count-the-products-then-squeeze
theorem factorisationUniqueByCounting {g : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg : orderOf g = m * n) (hc : m.Coprime n) :
    ∃! p : G × G, Factorises g m n p := by
  classical
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (hg.symm ▸ Nat.mul_pos hm hn)
  have hoA : orderOf (g ^ n) = m := by
    rw [orderOfPowerByDivisor hf (hg.symm ▸ dvd_mul_left n m), hg, Nat.mul_div_cancel _ hn]
  have hoB : orderOf (g ^ m) = n := by
    rw [orderOfPowerByDivisor hf (hg.symm ▸ dvd_mul_right m n), hg, Nat.mul_div_cancel_left _ hm]
  let A := zpowers (g ^ n)
  let B := zpowers (g ^ m)
  let P := zpowers g
  have leA : A ≤ P := zpowers_le.mpr (P.pow_mem (mem_zpowers g) n)
  have leB : B ≤ P := zpowers_le.mpr (P.pow_mem (mem_zpowers g) m)
  have sizeA : Nat.card A = m := (Nat.card_zpowers _).trans hoA
  have sizeB : Nat.card B = n := (Nat.card_zpowers _).trans hoB
  have sizeP : Nat.card P = m * n := (Nat.card_zpowers _).trans hg
  have : Finite A := Nat.finite_of_card_ne_zero (sizeA.symm ▸ hm.ne')
  have : Finite B := Nat.finite_of_card_ne_zero (sizeB.symm ▸ hn.ne')
  have : Finite P := Nat.finite_of_card_ne_zero (sizeP.symm ▸ (Nat.mul_pos hm hn).ne')
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let : Fintype P := Fintype.ofFinite P
  let f (p : A × B) : P := ⟨p.1.val * p.2.val, P.mul_mem (leA p.1.property) (leB p.2.property)⟩
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨x', y'⟩ e
      have hxy := equalityFromQuotients (congrArg Subtype.val e)
      have left : x'.val⁻¹ * x.val ∈ A := A.mul_mem (A.inv_mem x'.property) x.property
      have right : x'.val⁻¹ * x.val ∈ B := hxy.symm ▸ B.mul_mem y'.property (B.inv_mem y.property)
      have h1 := commonDivisorForcesIdentity hc (hoA ▸ orderOf_dvd_of_mem_zpowers left)
        (hoB ▸ orderOf_dvd_of_mem_zpowers right)
      obtain ⟨hxa, hya⟩ := equalFactorsOfIdentityQuotient hxy h1
      exact Prod.ext (Subtype.ext hxa) (Subtype.ext hya)
    · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, sizeA, sizeB, sizeP]
  obtain ⟨⟨x, y⟩, hxy⟩ := bij.surjective ⟨g, mem_zpowers g⟩
  have hxy' : x.val * y.val = g := congrArg Subtype.val hxy
  have xd : orderOf x.val ∣ m := hoA ▸ orderOf_dvd_of_mem_zpowers x.property
  have yd : orderOf y.val ∣ n := hoB ▸ orderOf_dvd_of_mem_zpowers y.property
  have cxy := commuteOfSharedGenerator (leA x.property) (leB y.property)
  have oxy : orderOf x.val * orderOf y.val = m * n := by
    rw [← coprimeOrderByIntersection cxy (hc.coprime_dvd_left xd |>.coprime_dvd_right yd), hxy', hg]
  have yp := Nat.pos_of_dvd_of_pos yd hn
  have xord : orderOf x.val = m := by
    apply le_antisymm (Nat.le_of_dvd hm xd)
    by_contra! lower
    have lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lower yp)
      (Nat.mul_le_mul_left m (Nat.le_of_dvd hn yd))
    rw [oxy] at lt
    omega
  have yord : orderOf y.val = n := by
    rw [xord] at oxy
    exact Nat.eq_of_mul_eq_mul_left hm oxy
  refine ⟨(x.val, y.val), ⟨hxy', cxy, xord, yord⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hxy'', comm, hx', hy'⟩
  have xg : Commute x' g := by rw [← hxy'']; exact (Commute.refl x').mul_right comm
  have yg : Commute y' g := by rw [← hxy'']; exact comm.symm.mul_right (Commute.refl y')
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (leA x.property)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (leB y.property)
  have dx : Commute x'⁻¹ x.val := hi ▸ xg.inv_left.zpow_right i
  have dy : Commute y' y.val⁻¹ := hj ▸ (yg.zpow_right j).inv_right
  have e := equalityFromQuotients (hxy'.trans hxy''.symm)
  have xpow : x.val ^ m = 1 := xord ▸ pow_orderOf_eq_one x.val
  have xpow' : x' ^ m = 1 := hx' ▸ pow_orderOf_eq_one x'
  have ypow : y.val ^ n = 1 := yord ▸ pow_orderOf_eq_one y.val
  have ypow' : y' ^ n = 1 := hy' ▸ pow_orderOf_eq_one y'
  have first : orderOf (x'⁻¹ * x.val) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [dx.mul_pow, inv_pow, xpow', xpow, inv_one, mul_one]
  have second : orderOf (x'⁻¹ * x.val) ∣ n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [e, dy.mul_pow, inv_pow, ypow', ypow, inv_one, mul_one]
  obtain ⟨hx, hy⟩ := equalFactorsOfIdentityQuotient e (commonDivisorForcesIdentity hc first second)
  exact Prod.ext hx.symm hy.symm

-- grp.foundations.element-of-lcm-order.proof-split-the-lcm-into-coprime-parts
theorem lcmOrderByPrimeAllocation {a b : G} (h : Commute a b)
    (hf : IsOfFinOrder a) (hg : IsOfFinOrder b) :
    let m := orderOf a
    let n := orderOf b
    let m' := Nat.factorizationLCMLeft m n
    let n' := Nat.factorizationLCMRight m n
    orderOf (a ^ (m / m') * b ^ (n / n')) = Nat.lcm m n := by
  intro m n m' n'
  have md : m' ∣ m := Nat.factorizationLCMLeft_dvd_left m n
  have nd : n' ∣ n := Nat.factorizationLCMRight_dvd_right m n
  have sm : orderOf (a ^ (m / m')) = m' := orderOf_pow_orderOf_div hf.orderOf_pos.ne' md
  have sn : orderOf (b ^ (n / n')) = n' := orderOf_pow_orderOf_div hg.orderOf_pos.ne' nd
  have cop : (orderOf (a ^ (m / m'))).Coprime (orderOf (b ^ (n / n'))) := by
    rw [sm, sn]
    exact Nat.coprime_factorizationLCMLeft_factorizationLCMRight m n
  rw [coprimeOrderByIntersection (h.pow_pow _ _) cop, sm, sn]
  exact Nat.factorizationLCMLeft_mul_factorizationLCMRight hf.orderOf_pos.ne' hg.orderOf_pos.ne'

private def powersProducts (a b : G) (ab : Commute a b) : Subgroup G where
  carrier := {x | ∃ i j : ℤ, a ^ i * b ^ j = x}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    refine ⟨i + k, j + l, ?_⟩
    rw [zpow_add, zpow_add]
    calc a ^ i * a ^ k * (b ^ j * b ^ l) = a ^ i * (a ^ k * b ^ j) * b ^ l := by simp [mul_assoc]
      _ = a ^ i * (b ^ j * a ^ k) * b ^ l := by rw [(ab.zpow_zpow k j).eq]
      _ = a ^ i * b ^ j * (a ^ k * b ^ l) := by simp [mul_assoc]
  inv_mem' := by
    rintro x ⟨i, j, rfl⟩
    refine ⟨-i, -j, ?_⟩
    rw [zpow_neg, zpow_neg, mul_inv_rev, (ab.zpow_zpow i j).inv_inv.eq]

private theorem powersProductsCommute {a b : G} (ab : Commute a b)
    {x y : G} (hx : x ∈ powersProducts a b ab) (hy : y ∈ powersProducts a b ab) :
    Commute x y := by
  obtain ⟨i, j, rfl⟩ := hx
  obtain ⟨k, l, rfl⟩ := hy
  exact (((Commute.refl a).zpow_zpow i k).mul_right (ab.zpow_zpow i l)).mul_left
    (((ab.symm.zpow_zpow j k).mul_right ((Commute.refl b).zpow_zpow j l)))

-- grp.foundations.element-of-lcm-order.proof-element-of-largest-order
theorem lcmOrderByLargestElement {a b : G} (ab : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    ∃ i j : ℤ, orderOf (a ^ i * b ^ j) = Nat.lcm (orderOf a) (orderOf b) := by
  classical
  let H := powersProducts a b ab
  let L := Nat.lcm (orderOf a) (orderOf b)
  have Lp : 0 < L := Nat.lcm_pos ha.orderOf_pos hb.orderOf_pos
  have orderDvd (x : H) : orderOf x.val ∣ L := by
    obtain ⟨i, j, h⟩ := x.property
    rw [← h]
    apply (productOrderDvdLcm (ab.zpow_zpow i j)).trans
    exact Nat.lcm_dvd
      ((orderOf_dvd_of_mem_zpowers (mem_zpowers_iff.mpr ⟨i, rfl⟩)).trans (Nat.dvd_lcm_left _ _))
      ((orderOf_dvd_of_mem_zpowers (mem_zpowers_iff.mpr ⟨j, rfl⟩)).trans (Nat.dvd_lcm_right _ _))
  have : Finite (zpowers a) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact ha.orderOf_pos.ne')
  have : Finite (zpowers b) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hb.orderOf_pos.ne')
  let f (z : zpowers a × zpowers b) : H := ⟨z.1.val * z.2.val, by
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp z.1.property
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp z.2.property
    exact ⟨i, j, by rw [hi, hj]⟩⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, j, hij⟩ := x.property
    exact ⟨⟨⟨a ^ i, mem_zpowers_iff.mpr ⟨i, rfl⟩⟩, ⟨b ^ j, mem_zpowers_iff.mpr ⟨j, rfl⟩⟩⟩,
      Subtype.ext hij⟩
  have : Finite H := Finite.of_surjective f hf
  obtain ⟨h, largest⟩ := Finite.exists_max (fun x : H => orderOf x.val)
  let M := orderOf h.val
  have mp : 0 < M := Nat.pos_of_dvd_of_pos (orderDvd h) Lp
  have allDvd (x : H) : orderOf x.val ∣ M := by
    let k := orderOf x.val
    have kp : 0 < k := Nat.pos_of_dvd_of_pos (orderDvd x) Lp
    by_contra hd
    have notLE : ¬ k.factorization ≤ M.factorization :=
      mt (Nat.factorization_le_iff_dvd kp.ne' mp.ne').mp hd
    obtain ⟨p, hp⟩ : ∃ p : ℕ, M.factorization p < k.factorization p := by
      by_contra hn
      apply notLE
      intro p
      exact le_of_not_gt (fun hp => hn ⟨p, hp⟩)
    have prime : p.Prime := by
      by_contra np
      rw [Nat.factorization_eq_zero_of_not_prime k np] at hp
      omega
    let s := M.factorization p
    let t := k.factorization p
    let M₀ := M / p ^ s
    let k₀ := k / p ^ t
    have sd : p ^ s ∣ M := (prime.pow_dvd_iff_le_factorization mp.ne').mpr le_rfl
    have td : p ^ t ∣ k := (prime.pow_dvd_iff_le_factorization kp.ne').mpr le_rfl
    have md : p ^ s * M₀ = M := Nat.mul_div_cancel' sd
    have h_order : orderOf (h.val ^ p ^ s) = M₀ :=
      orderOfPowerByDivisor (orderOf_pos_iff.mp mp) sd
    have x_order : orderOf (x.val ^ k₀) = p ^ t :=
      orderOf_pow_orderOf_div kp.ne' td
    have hc : M₀.Coprime (p ^ t) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply (Nat.coprime_or_dvd_of_prime prime M₀).resolve_right
      intro pd
      have higher : p ^ (s + 1) ∣ M := by
        rw [← md, pow_succ]
        exact Nat.mul_dvd_mul (dvd_refl _) pd
      have := (prime.pow_dvd_iff_le_factorization mp.ne').mp higher
      change s + 1 ≤ s at this
      omega
    let u : H := h ^ p ^ s
    let v : H := x ^ k₀
    have comm : Commute (h.val ^ p ^ s) (x.val ^ k₀) := powersProductsCommute ab u.property v.property
    have hprod : orderOf (u * v : H).val = M₀ * p ^ t := by
      change orderOf (h.val ^ p ^ s * x.val ^ k₀) = _
      rw [coprimeOrderByIntersection comm (by rwa [h_order, x_order]), h_order, x_order]
    have M₀p : 0 < M₀ := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, mul_zero] at md
      exact mp.ne' md.symm
    have bigger : M < M₀ * p ^ t := by
      calc M = M₀ * p ^ s := by rw [mul_comm]; exact md.symm
        _ < M₀ * p ^ t := Nat.mul_lt_mul_of_pos_left ((pow_lt_pow_iff_right₀ prime.one_lt).mpr hp) M₀p
    exact (not_lt_of_ge (largest (u * v))) (hprod.symm ▸ bigger)
  have am : a ∈ H := ⟨1, 0, by simp⟩
  have bm : b ∈ H := ⟨0, 1, by simp⟩
  have hL : M = L := Nat.dvd_antisymm (orderDvd h) (Nat.lcm_dvd (allDvd ⟨a, am⟩) (allDvd ⟨b, bm⟩))
  obtain ⟨i, j, hij⟩ := h.property
  exact ⟨i, j, by rw [hij]; exact hL⟩

-- grp.foundations.exponent-and-element-orders.proof-divide-by-the-exponent
theorem exponentByIntegerRemainder (G : Type*) [Group G] (finite : Monoid.ExponentExists G) (k : ℤ) :
    (Monoid.exponent G : ℤ) ∣ k ↔ ∀ x : G, x ^ k = 1 := by
  let n := Monoid.exponent G
  have hn : 0 < n := (Monoid.exponent_pos (G := G)).mpr finite
  have period (x : G) : x ^ (n : ℤ) = 1 := by rw [zpow_natCast]; exact Monoid.pow_exponent_eq_one x
  constructor
  · rintro ⟨t, rfl⟩ x
    rw [zpow_mul, period, one_zpow]
  · intro hx
    let r := k % (n : ℤ)
    have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have hpos : 0 < (n : ℤ) := by exact_mod_cast hn
    have rnonneg : 0 ≤ r := Int.emod_nonneg _ hne
    have rlt : r < (n : ℤ) := Int.emod_lt_of_pos _ hpos
    have divide : r + (n : ℤ) * (k / (n : ℤ)) = k := Int.emod_add_mul_ediv _ _
    have killR (x : G) : x ^ r = 1 := by
      rw [show r = k - (n : ℤ) * (k / (n : ℤ)) by linarith, zpow_sub, zpow_mul,
        hx x, period, one_zpow, inv_one, mul_one]
    have rzero : r = 0 := by
      by_contra hr
      have rpc : 0 < r.toNat := by omega
      have rnc : r.toNat < n := by omega
      obtain ⟨x, hx⟩ := Monoid.exponent_min (G := G) r.toNat rpc rnc
      have h := killR x
      rw [← Int.toNat_of_nonneg rnonneg, zpow_natCast] at h
      exact hx h
    exact ⟨k / (n : ℤ), by linarith⟩

private theorem exponentDivisibilityFromRemainder (G : Type*) [Group G]
    (finite : Monoid.ExponentExists G) {k : ℕ} (period : ∀ x : G, x ^ k = 1) :
    Monoid.exponent G ∣ k := by
  apply Int.natCast_dvd_natCast.mp
  apply (exponentByIntegerRemainder G finite (k : ℤ)).mpr
  intro x
  rw [zpow_natCast, period x]

theorem finiteExponentAndOrders (G : Type*) [Group G] :
    Monoid.ExponentExists G ↔ (∀ x : G, IsOfFinOrder x) ∧ (Set.range (orderOf : G → ℕ)).Finite := by
  constructor
  · intro hexp
    have hp : Monoid.exponent G ≠ 0 := (Monoid.exponent_ne_zero (G := G)).mpr hexp
    refine ⟨fun _ => hexp.isOfFinOrder, (Monoid.exponent G).divisors.finite_toSet.subset ?_⟩
    rintro n ⟨x, rfl⟩
    exact Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x), hp⟩
  · rintro ⟨ht, hf⟩
    classical
    let l := hf.toFinset.lcm id
    have hpos : 0 < l := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (by
      intro i hi
      obtain ⟨x, rfl⟩ := hf.mem_toFinset.mp hi
      exact (ht x).orderOf_pos.ne'))
    have hperiod (x : G) : x ^ l = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_lcm (hf.mem_toFinset.mpr (Set.mem_range_self x)))
    exact ⟨l, hpos, hperiod⟩

theorem exponentByLcmOfOrders (G : Type*) [Group G]
    (finite : Monoid.ExponentExists G) :
    Monoid.exponent G = ((finiteExponentAndOrders G).mp finite).2.toFinset.lcm id := by
  classical
  let hf := ((finiteExponentAndOrders G).mp finite).2
  apply Nat.dvd_antisymm
  · apply exponentDivisibilityFromRemainder G finite
    intro x
    exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (hf.mem_toFinset.mpr (Set.mem_range_self x)))
  · apply Finset.lcm_dvd
    intro n hn
    obtain ⟨x, rfl⟩ := hf.mem_toFinset.mp hn
    exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)

theorem exponentOfFiniteGroupByRemainder (G : Type*) [Group G] [Fintype G] :
    Monoid.ExponentExists G ∧ Monoid.exponent G ∣ Fintype.card G := by
  have h : Monoid.ExponentExists G := (finiteExponentAndOrders G).mpr
    ⟨isOfFinOrder_of_finite, Set.finite_range _⟩
  exact ⟨h, exponentDivisibilityFromRemainder G h (fun _ => pow_card_eq_one)⟩

theorem subgroupExponentByRemainder (H : Subgroup G) (finite : Monoid.ExponentExists G) :
    Monoid.ExponentExists H ∧ Monoid.exponent H ∣ Monoid.exponent G := by
  have period (x : H) : x ^ Monoid.exponent G = 1 :=
    Subtype.ext (Monoid.pow_exponent_eq_one (x : G))
  have expH : Monoid.ExponentExists H := ⟨_, (Monoid.exponent_pos (G := G)).mpr finite, period⟩
  exact ⟨expH, exponentDivisibilityFromRemainder H expH period⟩

private theorem splitQuotientEqTail {r : ℕ} (q : Fin r → ℕ) {i : Fin r} (hi : 0 < q i) :
    (∏ j, q j) / q i = ∏ j ∈ Finset.univ.erase i, q j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.mul_div_cancel _ hi]

-- grp.foundations.primary-factorisation-of-element.proof-exponents-then-peel-off-one-factor
theorem primaryExponentsExist {r : ℕ} (q : Fin r → ℕ) (positive : ∀ i, 0 < q i)
    (coprime : ∀ i j, i ≠ j → (q i).Coprime (q j)) :
    ∃ e : Fin r → ℤ, ∀ i, (q i : ℤ) ∣ e i - 1 ∧ (((∏ j, q j) / q i : ℕ) : ℤ) ∣ e i := by
  classical
  have one (i : Fin r) : ∃ e : ℤ, (q i : ℤ) ∣ e - 1 ∧ (((∏ j, q j) / q i : ℕ) : ℤ) ∣ e := by
    let N := (∏ j, q j) / q i
    have hc : (q i).Coprime N := by
      rw [show N = _ from splitQuotientEqTail q (positive i), Nat.coprime_prod_right_iff]
      intro j hj
      exact coprime i j (Finset.ne_of_mem_erase hj).symm
    obtain ⟨u, v, h⟩ := natBezout hc
    exact ⟨v * (N : ℤ), ⟨-u, by linarith⟩, ⟨v, by ring⟩⟩
  choose e he using one
  exact ⟨e, he⟩

private theorem listProductOfPowers (g : G) (l : List ℤ) :
    (l.map (fun k : ℤ => g ^ k)).prod = g ^ l.sum := by
  induction l with
  | nil => simp
  | cons k ks ih => rw [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add]

theorem primaryPowersFactorise {g : G} {r : ℕ} (q : Fin r → ℕ) (positive : ∀ i, 0 < q i)
    (coprime : ∀ i j, i ≠ j → (q i).Coprime (q j)) (order : orderOf g = ∏ i, q i)
    (e : Fin r → ℤ)
    (congruences : ∀ i, (q i : ℤ) ∣ e i - 1 ∧ (((∏ j, q j) / q i : ℕ) : ℤ) ∣ e i) :
    let xs := List.ofFn fun i => g ^ e i
    xs.prod = g ∧ xs.Pairwise Commute ∧ xs.map orderOf = List.ofFn q := by
  classical
  have vanish (i : Fin r) : (q i : ℤ) ∣ (∑ j, e j) - 1 := by
    have other (j : Fin r) (hj : j ∈ Finset.univ.erase i) : (q i : ℤ) ∣ e j := by
      refine (Int.natCast_dvd_natCast.mpr ?_).trans (congruences j).2
      rw [splitQuotientEqTail q (positive j)]
      exact Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ _⟩)
    have hsum : (q i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, e j := Finset.dvd_sum other
    have h := dvd_add hsum (congruences i).1
    rwa [← add_sub_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  have d_all : (orderOf g : ℤ) ∣ (∑ j, e j) - 1 := by
    rw [Int.natCast_dvd, order]
    rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := q) (by
      intro i _ j _ hij
      exact coprime i j hij)]
    exact Finset.lcm_dvd fun i _ => Int.natCast_dvd.mp (vanish i)
  have he : g ^ (∑ i, e i) = g := by
    calc
      g ^ (∑ i, e i) = g ^ (1 : ℤ) := (orderOf_dvd_sub_iff_zpow_eq_zpow).mp d_all
      _ = g := zpow_one g
  have horders (i : Fin r) : orderOf (g ^ e i) = q i := by
    let N := (∏ j, q j) / q i
    have eqN : N = ∏ j ∈ Finset.univ.erase i, q j := splitQuotientEqTail q (positive i)
    have Np : 0 < N := by rw [eqN]; exact Finset.prod_pos fun i _ => positive i
    have factorN : q i * N = orderOf g := by
      rw [order, eqN, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    obtain ⟨w, hw⟩ := (congruences i).2
    obtain ⟨u, hu⟩ := (congruences i).1
    rw [hw, mul_comm]
    exact factorOrderByGcd (positive i) Np factorN.symm (u := -u) (by
      change e i = (N : ℤ) * w at hw
      linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.ofFn_comp' e (fun k : ℤ => g ^ k), listProductOfPowers, List.sum_ofFn, he]
  · exact List.pairwise_ofFn.mpr (fun {_ _} _ => (Commute.refl g).zpow_zpow _ _)
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext horders)

theorem primaryFactorisationUniqueByPeeling (qs : List ℕ) (hc : qs.Pairwise Nat.Coprime)
    (xs ys : List G) (hx : xs.map orderOf = qs) (hy : ys.map orderOf = qs)
    (xc : xs.Pairwise Commute) (yc : ys.Pairwise Commute) (eq : xs.prod = ys.prod) :
    xs = ys := by
  induction qs generalizing xs ys with
  | nil =>
    have : xs = [] := List.map_eq_nil_iff.mp hx
    have : ys = [] := List.map_eq_nil_iff.mp hy
    simp_all
  | cons q qs ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        obtain ⟨xq, hx⟩ := List.cons.inj hx
        obtain ⟨yq, hy⟩ := List.cons.inj hy
        obtain ⟨hcx, hxs⟩ := List.pairwise_cons.mp xc
        obtain ⟨hcy, hys⟩ := List.pairwise_cons.mp yc
        obtain ⟨qTail, tail⟩ := List.pairwise_cons.mp hc
        have xs_cop : xs.Pairwise (fun a b => (orderOf a).Coprime (orderOf b)) := by
          rw [← hx, List.pairwise_map] at tail
          exact tail
        have ys_cop : ys.Pairwise (fun a b => (orderOf a).Coprime (orderOf b)) := by
          rw [← hy, List.pairwise_map] at tail
          exact tail
        have ox : orderOf xs.prod = qs.prod := (pairwiseCoprimeOrderByInduction xs hxs xs_cop).trans (congrArg List.prod hx)
        have oy : orderOf ys.prod = qs.prod := (pairwiseCoprimeOrderByInduction ys hys ys_cop).trans (congrArg List.prod hy)
        obtain ⟨u, v, bez⟩ := natBezout (Nat.coprime_list_prod_right_iff.mpr qTail)
        have recX := recoverFactorsWithBezout (Commute.list_prod_right xs x hcx) (u := u) (v := v)
          (by rwa [xq, ox])
        have recY := recoverFactorsWithBezout (Commute.list_prod_right ys y hcy) (u := u) (v := v)
          (by rwa [yq, oy])
        rw [xq, ox] at recX
        rw [yq, oy] at recY
        rw [List.prod_cons, List.prod_cons] at eq
        rw [eq] at recX
        have heads : x = y := recX.1.symm.trans recY.1
        have tails : xs.prod = ys.prod := recX.2.symm.trans recY.2
        rw [heads, ih tail xs ys hx hy hxs hys tails]

-- grp.foundations.eg-sums-in-z12-against-the-bounds
private noncomputable def residueOrderRow (ab : ℕ × ℕ) : List ℕ :=
  let a := ab.1
  let b := ab.2
  let m := addOrderOf (a : ZMod 12)
  let n := addOrderOf (b : ZMod 12)
  let L := m.lcm n
  let c := ((Finset.range 12).image (fun j => j • (a : ZMod 12)) ∩
    (Finset.range 12).image (fun j => j • (b : ZMod 12))).card
  [m, n, L, L / m.gcd n, c, L / c, addOrderOf ((a + b : ℕ) : ZMod 12)]

theorem residueOrderTable :
    ([(4, 3), (6, 4), (6, 3), (2, 4), (2, 8), (1, 2), (2, 2), (2, 10), (3, 3), (1, 5)] :
      List (ℕ × ℕ)).map residueOrderRow =
    [[3, 4, 12, 12, 1, 12, 12], [2, 3, 6, 6, 1, 6, 6], [2, 4, 4, 2, 2, 2, 4],
      [6, 3, 6, 2, 3, 2, 2], [6, 3, 6, 2, 3, 2, 6], [12, 6, 12, 2, 6, 2, 4],
      [6, 6, 6, 1, 6, 1, 3], [6, 6, 6, 1, 6, 1, 1], [4, 4, 4, 1, 4, 1, 2],
      [12, 12, 12, 1, 12, 1, 2]] := by
  simp only [List.map_cons, List.map_nil, residueOrderRow, ZMod.addOrderOf_coe _ (by decide : (12 : ℕ) ≠ 0)]
  decide

-- grp.foundations.eg-order-30-split-into-three-factors
theorem orderThirtySplit (g : G) (hg : orderOf g = 30) :
    g ^ (15 : ℕ) * g ^ (10 : ℕ) * g ^ (6 : ℕ) = g ∧
      orderOf (g ^ (15 : ℕ)) = 2 ∧ orderOf (g ^ (10 : ℕ)) = 3 ∧ orderOf (g ^ (6 : ℕ)) = 5 := by
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg]; decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pow_add, ← pow_add, ← pow_mod_orderOf, hg]
    change g ^ (1 : ℕ) = g
    simp
  all_goals rw [hf.orderOf_pow, hg]; decide

theorem orderThirtySplitModThirtyOne :
    (3 : ZMod 31) ^ 15 = 30 ∧ (3 : ZMod 31) ^ 10 = 25 ∧
      (3 : ZMod 31) ^ 6 = 16 ∧ (30 * 25 * 16 : ZMod 31) = 3 := by decide

-- x.grp.foundations.coprime-orders.11
def torsionBySubgroupTest (A : Type*) [CommGroup A] : Subgroup A where
  carrier := {x | IsOfFinOrder x}
  one_mem' := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by simp⟩
  inv_mem' := fun hx => hx.inv
  mul_mem' := fun {x y} hx hy =>
    orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos (productOrderDvdLcm (Commute.all x y))
      (Nat.lcm_pos hx.orderOf_pos hy.orderOf_pos))

-- x.grp.foundations.coprime-orders.12
theorem abelianLargestOrderIsExponent {A : Type*} [CommGroup A] (hf : Monoid.ExponentExists A) :
    ∃ h : A, orderOf h = Monoid.exponent A := by
  classical
  let orders := ((finiteExponentAndOrders A).mp hf).2
  have ne : orders.toFinset.Nonempty := ⟨orderOf (1 : A), orders.mem_toFinset.mpr (Set.mem_range_self 1)⟩
  obtain ⟨h, hh⟩ := orders.mem_toFinset.mp (Finset.max'_mem _ ne)
  have max (x : A) : orderOf x ≤ orderOf h :=
    hh ▸ Finset.le_max' _ _ (orders.mem_toFinset.mpr (Set.mem_range_self x))
  have divides (x : A) : orderOf x ∣ orderOf h := by
    obtain ⟨i, j, ho⟩ :=
      lcmOrderByLargestElement (Commute.all h x) hf.isOfFinOrder hf.isOfFinOrder
    have le : (orderOf h).lcm (orderOf x) ≤ orderOf h := ho ▸ max (h ^ i * x ^ j)
    have hL : Nat.lcm (orderOf h) (orderOf x) = orderOf h := le_antisymm le
      (Nat.le_of_dvd (Nat.lcm_pos (hf.orderOf_pos h) (hf.orderOf_pos x)) (Nat.dvd_lcm_left _ _))
    exact hL ▸ Nat.dvd_lcm_right _ _
  refine ⟨h, Nat.dvd_antisymm ?_ ?_⟩
  · exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one h)
  · exact exponentDivisibilityFromRemainder A hf (fun x => orderOf_dvd_iff_pow_eq_one.mp (divides x))

-- x.grp.foundations.coprime-orders.14
theorem pairOrderByCoordinates {H : Type*} [Group H] (x : G) (y : H) :
    orderOf (x, y) = (orderOf x).lcm (orderOf y) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply Prod.ext
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  · have h := pow_orderOf_eq_one (x, y)
    exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one (congrArg Prod.fst h))
      (orderOf_dvd_of_pow_eq_one (congrArg Prod.snd h))

-- x.grp.foundations.coprime-orders.17
theorem commutingPowersInjectInTorsionFree {x y : G} (h : Commute x y)
    (torsionFree : ∀ x : G, IsOfFinOrder x → x = 1)
    {n : ℕ} (hn : 0 < n) (eq : x ^ n = y ^ n) : x = y := by
  have kill : (x * y⁻¹) ^ n = 1 := by rw [h.inv_right.mul_pow, inv_pow, eq, mul_inv_cancel]
  exact mul_inv_eq_one.mp (torsionFree _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, kill⟩))

-- x.grp.foundations.coprime-orders.18
theorem commutingFiniteInfiniteProductOrder {a b : G} (h : Commute a b)
    (ha : IsOfFinOrder a) (hb : ¬IsOfFinOrder b) : ¬IsOfFinOrder (a * b) := by
  rintro hf
  let k := orderOf (a * b)
  have eq := powerInBoth h (pow_orderOf_eq_one (a * b))
  have first : a ^ (k * orderOf a) = 1 := by
    rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have next : (a ^ k) ^ orderOf a = 1 := by rwa [← pow_mul]
  rw [eq, inv_pow, inv_eq_one, ← pow_mul] at next
  exact hb (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * orderOf a, Nat.mul_pos hf.orderOf_pos ha.orderOf_pos, next⟩)

section ExerciseChecks

open Subgroup

private theorem exercisesOrderFromDivisors {M : Type*} [Monoid M] (x : M) (n : ℕ)
    (period : x ^ n = 1) (positive : 0 < n)
    (reject : ∀ i : Fin n, 0 < i.val → i.val ∣ n → x ^ i.val ≠ 1) : orderOf x = n := by
  have divides := orderOf_dvd_of_pow_eq_one period
  have pos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, period⟩)
  have bound := Nat.le_of_dvd positive divides
  by_contra neq
  exact reject ⟨orderOf x, lt_of_le_of_ne bound neq⟩ pos divides (pow_orderOf_eq_one x)

-- x.grp.foundations.coprime-orders.01
theorem exerciseAdditiveOrdersTwenty :
    [addOrderOf (4 : ZMod 20), addOrderOf (5 : ZMod 20), addOrderOf ((4 : ZMod 20) + 5),
      addOrderOf (2 : ZMod 20), addOrderOf (6 : ZMod 20), addOrderOf ((2 : ZMod 20) + 6),
      addOrderOf (10 : ZMod 20), addOrderOf (5 : ZMod 20), addOrderOf ((10 : ZMod 20) + 5)] =
      [5, 4, 20, 10, 10, 5, 2, 4, 4] := by
  have ab : (4 : ZMod 20) + 5 = 9 := by decide
  have cd : (2 : ZMod 20) + 6 = 8 := by decide
  have ef : (10 : ZMod 20) + 5 = 15 := by decide
  rw [ab, cd, ef]
  change [addOrderOf ((4 : ℕ) : ZMod 20), addOrderOf ((5 : ℕ) : ZMod 20),
    addOrderOf ((9 : ℕ) : ZMod 20), addOrderOf ((2 : ℕ) : ZMod 20),
    addOrderOf ((6 : ℕ) : ZMod 20), addOrderOf ((8 : ℕ) : ZMod 20),
    addOrderOf ((10 : ℕ) : ZMod 20), addOrderOf ((5 : ℕ) : ZMod 20),
    addOrderOf ((15 : ℕ) : ZMod 20)] = _
  repeat rw [ZMod.addOrderOf_coe _ (by decide : (20 : ℕ) ≠ 0)]
  decide

theorem exerciseOrdersModuloThirteen :
    orderOf (5 : ZMod 13) = 4 ∧ orderOf (3 : ZMod 13) = 3 ∧ orderOf (12 : ZMod 13) = 2 ∧
    orderOf (4 : ZMod 13) = 6 ∧ orderOf (10 : ZMod 13) = 6 ∧
    orderOf ((5 : ZMod 13) * 3) = 12 ∧ orderOf ((12 : ZMod 13) * 5) = 4 ∧
    orderOf ((4 : ZMod 13) * 10) = 1 := by
  repeat' apply And.intro
  all_goals exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)

theorem exerciseBoundsTable :
    ([(5, 4), (10, 10), (2, 4), (4, 3), (2, 4), (6, 6)] : List (ℕ × ℕ)).map
      (fun (m, n) => (m.lcm n, m.lcm n / m.gcd n)) =
      [(20, 20), (10, 1), (4, 2), (12, 12), (4, 2), (6, 1)] := by decide

-- x.grp.foundations.coprime-orders.02
theorem exerciseSplitOrderTwelve {G : Type*} [Group G] (g : G) (hg : orderOf g = 12) :
    orderOf (g ^ 9) = 4 ∧ orderOf (g ^ 4) = 3 ∧ g ^ 9 * g ^ 4 = g := by
  have finite : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  constructor
  · rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
    decide
  constructor
  · rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
    decide
  rw [← pow_add]
  simpa only [pow_one] using finite.pow_eq_pow_iff_modEq.mpr (show 9 + 4 ≡ 1 [MOD orderOf g] by
    rw [hg]
    decide)

theorem exerciseSplitOrderTwelveModuloThirteen :
    (2 : ZMod 13) ^ 9 = 5 ∧ (2 : ZMod 13) ^ 4 = 3 ∧ (5 : ZMod 13) * 3 = 2 := by decide

theorem exerciseSplitOrderThreeHundredSixty {G : Type*} [Group G] (g : G) (hg : orderOf g = 360) :
    orderOf (g ^ 225) = 8 ∧ orderOf (g ^ 280) = 9 ∧ orderOf (g ^ 216) = 5 ∧
    g ^ 225 * g ^ 280 * g ^ 216 = g := by
  have finite : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
    decide
  · rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
    decide
  · rw [IsOfFinOrder.orderOf_pow _ _ finite, hg]
    decide
  · rw [← pow_add, ← pow_add]
    simpa only [pow_one] using finite.pow_eq_pow_iff_modEq.mpr
      (show 225 + 280 + 216 ≡ 1 [MOD orderOf g] by rw [hg]; decide)

theorem exerciseSplitResidues :
    45 * 5 = 225 ∧ 225 % 8 = 1 ∧ 40 * 7 = 280 ∧ 280 % 9 = 1 ∧
    72 * 3 = 216 ∧ 216 % 5 = 1 := by decide

-- x.grp.foundations.coprime-orders.03
theorem exerciseOrderProductBound {G : Type*} [Group G] (a b : G) (commute : Commute a b) :
    orderOf (a * b) ∣ (orderOf a).lcm (orderOf b) := by
  let L := (orderOf a).lcm (orderOf b)
  have first : a ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have second : b ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  exact orderOf_dvd_of_pow_eq_one (by rw [commute.mul_pow, first, second, mul_one])

theorem exerciseOrderProductForcesCoprime {G : Type*} [Group G] (a b : G) (commute : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (eq : orderOf (a * b) = orderOf a * orderOf b) :
    (orderOf a).Coprime (orderOf b) := by
  have divides := exerciseOrderProductBound a b commute
  rw [eq] at divides
  have positive : 0 < (orderOf a).lcm (orderOf b) :=
    Nat.lcm_pos (orderOf_pos_iff.mpr ha) (orderOf_pos_iff.mpr hb)
  have bound := Nat.le_of_dvd positive divides
  have product := Nat.gcd_mul_lcm (orderOf a) (orderOf b)
  change (orderOf a).gcd (orderOf b) = 1
  have one : (orderOf a).gcd (orderOf b) ≤ 1 := by
    apply (Nat.mul_le_mul_right_iff positive).mp
    rwa [one_mul, product]
  exact le_antisymm one (Nat.gcd_pos_of_pos_left _ (orderOf_pos_iff.mpr ha))

theorem exerciseProductCounterexampleInTwo :
    addOrderOf (1 : ZMod 2) = 2 ∧ addOrderOf ((1 : ZMod 2) + 1) = 1 := by
  rw [ZMod.addOrderOf_one]
  have zero : (1 : ZMod 2) + 1 = 0 := by decide
  rw [zero, addOrderOf_zero]
  decide

theorem exerciseProductCounterexampleInS3 :
    let a := Equiv.swap (0 : Fin 3) 1
    let b := a * Equiv.swap (1 : Fin 3) 2
    orderOf a = 2 ∧ orderOf b = 3 ∧ a * b = Equiv.swap (1 : Fin 3) 2 ∧ orderOf (a * b) = 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)
  · exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)
  · decide
  · exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)

-- x.grp.foundations.coprime-orders.04
theorem exerciseKillTheSecondFactor {G : Type*} [Group G] (a b : G) (k : ℕ)
    (commute : Commute a b) (coprime : (orderOf a).Coprime (orderOf b))
    (eq : (a * b) ^ k = 1) : orderOf a ∣ k := by
  let n := orderOf b
  have both : (a * b) ^ (k * n) = 1 := by rw [pow_mul, eq, one_pow]
  rw [commute.mul_pow] at both
  have second : b ^ (k * n) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have first : a ^ (k * n) = 1 := by rwa [second, mul_one] at both
  exact coprime.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one first)

-- x.grp.foundations.coprime-orders.20(a), the larger p-adic exponent survives.
theorem exerciseUnequalValuation {G : Type*} [Group G] {a b : G} (commute : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) {p : ℕ} (hp : p.Prime)
    (different : (orderOf a).factorization p ≠ (orderOf b).factorization p) :
    (orderOf (a * b)).factorization p = ((orderOf a).lcm (orderOf b)).factorization p := by
  let m := orderOf a
  let n := orderOf b
  let L := m.lcm n
  let k := orderOf (a * b)
  have hm := orderOf_pos_iff.mpr ha
  have hn := orderOf_pos_iff.mpr hb
  have hL : 0 < L := Nat.lcm_pos hm hn
  have dk : k ∣ L := exerciseOrderProductBound a b commute
  have hk := Nat.pos_of_dvd_of_pos dk hL
  have dm : m ∣ L := Nat.dvd_lcm_left _ _
  have dn : n ∣ L := Nat.dvd_lcm_right _ _
  have factorLe {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x ∣ y) (q : ℕ) :
      x.factorization q ≤ y.factorization q :=
    (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr h q
  have maximum : L.factorization p = max (m.factorization p) (n.factorization p) := by
    change (m.lcm n).factorization p = _
    rw [Nat.factorization_lcm hm.ne' hn.ne', Finsupp.sup_apply]
  have dropLower {x : ℕ} (hx : 0 < x) (divides : x ∣ L)
      (less : x.factorization p < L.factorization p) (pdiv : p ∣ L) : x ∣ L / p := by
    have quotient := Nat.div_pos (Nat.le_of_dvd hL pdiv) hp.pos
    apply (Nat.factorization_le_iff_dvd hx.ne' quotient.ne').mp
    intro q
    rw [Nat.factorization_div pdiv, Finsupp.tsub_apply, hp.factorization]
    by_cases same : q = p
    · subst q
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne same, tsub_zero]
      exact factorLe hx hL divides q
  have pDvd (positive : 0 < L.factorization p) : p ∣ L :=
    by simpa using (hp.pow_dvd_iff_le_factorization hL.ne').mpr (show 1 ≤ L.factorization p from positive)
  have cannotDrop {x : G} (hx : IsOfFinOrder x) (h : (orderOf x).factorization p = L.factorization p)
      (positive : 0 < L.factorization p) :
      x ^ (L / p) ≠ 1 := by
    intro gone
    have div := pDvd positive
    have quotient := Nat.div_pos (Nat.le_of_dvd hL div) hp.pos
    have compare := factorLe (orderOf_pos_iff.mpr hx) quotient (orderOf_dvd_of_pow_eq_one gone) p
    rw [Nat.factorization_div div, Finsupp.tsub_apply, hp.factorization, Finsupp.single_eq_same,
      h] at compare
    omega
  by_contra neq
  have smaller := lt_of_le_of_ne (factorLe hk hL dk p) neq
  have pos : 0 < L.factorization p := by omega
  have productOne : a ^ (L / p) * b ^ (L / p) = 1 := by
    rw [← commute.mul_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (dropLower hk dk smaller (pDvd pos))
  rcases lt_or_gt_of_ne different with h | h
  · rw [max_eq_right h.le] at maximum
    have vanish : a ^ (L / p) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dropLower hm dm (h.trans_eq maximum.symm) (pDvd pos))
    rw [vanish, one_mul] at productOne
    exact cannotDrop hb maximum.symm pos productOne
  · rw [max_eq_left h.le] at maximum
    have vanish : b ^ (L / p) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dropLower hn dn (h.trans_eq maximum.symm) (pDvd pos))
    rw [vanish, mul_one] at productOne
    exact cannotDrop ha maximum.symm pos productOne

private theorem exercisePowersTwoThreeValuations (i j : ℕ) :
    (Nat.factorization (2 ^ i * 3 ^ j)) 2 = i ∧ (Nat.factorization (2 ^ i * 3 ^ j)) 3 = j := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow]
  simp [Finsupp.add_apply]

-- x.grp.foundations.coprime-orders.20(c)
private theorem exerciseOrderFromTwoDifferentPrimeValuations {G : Type*} [Group G] {a b : G}
    (commute : Commute a b) {i j r s : ℕ}
    (ha : orderOf a = 2 ^ i * 3 ^ j) (hb : orderOf b = 2 ^ r * 3 ^ s)
    (diffTwo : i ≠ r) (diffThree : j ≠ s)
    (lcm : (orderOf a).lcm (orderOf b) = 2 ^ max i r * 3 ^ max j s) :
    orderOf (a * b) = (orderOf a).lcm (orderOf b) := by
  have afin : IsOfFinOrder a := orderOf_pos_iff.mp (by rw [ha]; positivity)
  have bfin : IsOfFinOrder b := orderOf_pos_iff.mp (by rw [hb]; positivity)
  have diff2 : (orderOf a).factorization 2 ≠ (orderOf b).factorization 2 := by
    rwa [ha, hb, (exercisePowersTwoThreeValuations i j).1, (exercisePowersTwoThreeValuations r s).1]
  have diff3 : (orderOf a).factorization 3 ≠ (orderOf b).factorization 3 := by
    rwa [ha, hb, (exercisePowersTwoThreeValuations i j).2, (exercisePowersTwoThreeValuations r s).2]
  have powTwo := exerciseUnequalValuation commute afin bfin Nat.prime_two diff2
  have powThree := exerciseUnequalValuation commute afin bfin Nat.prime_three diff3
  rw [lcm, (exercisePowersTwoThreeValuations (max i r) (max j s)).1] at powTwo
  rw [lcm, (exercisePowersTwoThreeValuations (max i r) (max j s)).2] at powThree
  have kpos : 0 < orderOf (a * b) :=
    Nat.pos_of_dvd_of_pos (exerciseOrderProductBound a b commute) (by rw [lcm]; positivity)
  have d2 := (Nat.prime_two.pow_dvd_iff_le_factorization kpos.ne').mpr powTwo.ge
  have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization kpos.ne').mpr powThree.ge
  have coprime : (2 ^ max i r).Coprime (3 ^ max j s) :=
    (show (2 : ℕ).Coprime 3 by decide).pow _ _
  apply Nat.dvd_antisymm (exerciseOrderProductBound a b commute)
  rw [lcm]
  exact coprime.mul_dvd_of_dvd_of_dvd d2 d3

theorem exerciseOrderFourAndSix {G : Type*} [Group G] {a b : G} (commute : Commute a b)
    (ha : orderOf a = 4) (hb : orderOf b = 6) : orderOf (a * b) = 12 := by
  have h := exerciseOrderFromTwoDifferentPrimeValuations commute
    (i := 2) (j := 0) (r := 1) (s := 1) ha hb (by decide) (by decide) (by rw [ha, hb]; decide)
  rw [ha, hb] at h
  exact h

theorem exerciseOrderTwelveAndEighteen {G : Type*} [Group G] {a b : G} (commute : Commute a b)
    (ha : orderOf a = 12) (hb : orderOf b = 18) : orderOf (a * b) = 36 := by
  have h := exerciseOrderFromTwoDifferentPrimeValuations commute
    (i := 2) (j := 1) (r := 1) (s := 2) ha hb (by decide) (by decide) (by rw [ha, hb]; decide)
  rw [ha, hb] at h
  exact h

-- x.grp.foundations.coprime-orders.20(d)
theorem exerciseTwoInKleinFour :
    let a : ZMod 2 × ZMod 2 := (1, 0)
    let b : ZMod 2 × ZMod 2 := (0, 1)
    addOrderOf a = 2 ∧ addOrderOf b = 2 ∧ addOrderOf (a + b) = 2 := by
  dsimp only
  have primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  repeat' apply And.intro
  all_goals exact addOrderOf_eq_prime (by decide) (by decide)

-- x.grp.foundations.coprime-orders.20(b), primes in the lost factor.
theorem exerciseLostOrderFactor {G : Type*} [Group G] {a b : G} (commute : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    let m := orderOf a
    let n := orderOf b
    let L := m.lcm n
    let k := orderOf (a * b)
    L / k ∣ m.gcd n ∧
      ∀ p : ℕ, p.Prime → p ∣ L / k → m.factorization p = n.factorization p ∧ 0 < m.factorization p := by
  let m := orderOf a
  let n := orderOf b
  let L := m.lcm n
  let k := orderOf (a * b)
  let d := m.gcd n
  change L / k ∣ d ∧ _
  have hm := orderOf_pos_iff.mpr ha
  have hn := orderOf_pos_iff.mpr hb
  have hL : 0 < L := Nat.lcm_pos hm hn
  have ⟨kd, lower⟩ := commutingBoundsByKillingFactors commute ha hb
  have hk : 0 < k := Nat.pos_of_dvd_of_pos kd hL
  have ddiv : d ∣ L := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left _ _)
  have pd : 0 < L / d := Nat.div_pos (Nat.le_of_dvd hL ddiv) (Nat.pos_of_dvd_of_pos ddiv hL)
  obtain ⟨j, hj⟩ := lower
  obtain ⟨e, he⟩ := kd
  change k = L / d * j at hj
  change L = k * e at he
  have exactD : d = j * e := by
    apply Nat.eq_of_mul_eq_mul_left pd
    calc
      L / d * d = L := Nat.div_mul_cancel ddiv
      _ = k * e := he
      _ = L / d * (j * e) := by rw [hj, mul_assoc]
  have eEq : L / k = e := by
    rw [he, Nat.mul_div_cancel_left _ hk]
  have lostDvd : L / k ∣ d := by rw [eEq, exactD]; exact dvd_mul_left _ _
  refine ⟨lostDvd, ?_⟩
  intro p hp hdiv
  have hpL : p ∣ e := eEq ▸ hdiv
  have epos : 0 < e := Nat.pos_of_dvd_of_pos (show e ∣ L from ⟨k, he.trans (mul_comm _ _)⟩) hL
  have heVal : 0 < e.factorization p := by
    have := (hp.pow_dvd_iff_le_factorization epos.ne').mp (by simpa using hpL : p ^ 1 ∣ e)
    omega
  have LVal : L.factorization p = k.factorization p + e.factorization p := by
    rw [he, Nat.factorization_mul hk.ne' epos.ne', Finsupp.add_apply]
  have equal : m.factorization p = n.factorization p := by
    by_contra neq
    have survives := exerciseUnequalValuation commute ha hb hp neq
    change k.factorization p = L.factorization p at survives
    omega
  have pm : p ∣ m := hdiv.trans (lostDvd.trans (Nat.gcd_dvd_left m n))
  exact ⟨equal, (hp.pow_dvd_iff_le_factorization hm.ne').mp (by simpa using pm : p ^ 1 ∣ m)⟩

end ExerciseChecks

end Arche.Lessons.Foundations.CoprimeOrders
