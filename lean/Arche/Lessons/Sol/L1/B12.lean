import Mathlib

/-!
Certificates for worked solutions on coprime orders and on recognising cyclic groups by counting.
-/

namespace Arche.Lessons.Sol.L1.B12

/-! ### coprime-orders 07 -/

/-- `x.grp.foundations.coprime-orders.07.solution`. -/
theorem reorderedProof :
    (∀ (G : Type*) [Group G] (a b : G), Commute a b →
      Nat.Coprime (orderOf a) (orderOf b) →
      (∀ k : ℤ, (a * b) ^ k = a ^ k * b ^ k) ∧
      (a * b) ^ (orderOf a * orderOf b) = 1 ∧
      (∀ u v : ℤ, u * (orderOf a) + v * (orderOf b) = 1 →
        (a * b) ^ (v * (orderOf b)) = a ^ (v * (orderOf b)) ∧
        a ^ (v * (orderOf b)) = a ∧
        (a * b) ^ (u * (orderOf a)) = b ∧
        Int.gcd (orderOf a) (v * (orderOf b)) = 1 ∧
        (((orderOf a : ℤ) ∣ v * (orderOf b)) ↔ orderOf a = 1) ∧
        (a ^ (v * (orderOf b)) = 1 → a = 1)) ∧
      orderOf a ∣ orderOf (a * b) ∧ orderOf b ∣ orderOf (a * b) ∧
      orderOf a * orderOf b ∣ orderOf (a * b) ∧
      orderOf (a * b) = orderOf a * orderOf b) ∧
    (∃ (a b : Multiplicative (ZMod 12)) (u v : ℤ), orderOf a = 4 ∧ orderOf b = 3 ∧
      u * 4 + v * 3 = 1 ∧ v = -1 ∧ a = (a * b) ^ (v * 3) ∧
      ((orderOf (a * b) : ℤ) / (v * 3) < 0) ∧
      (orderOf a : ℤ) ≠ (orderOf (a * b) : ℤ) / (v * 3)) ∧
    (∀ (G : Type*) [Group G] (c : G) (k : ℕ), k ≠ 0 →
      orderOf (c ^ k) = orderOf c / Nat.gcd (orderOf c) k) := by
  refine ⟨?_, ?_, fun G _ c k hk => orderOf_pow' c hk⟩
  · intro G _ a b hab hco
    have hz : ∀ k : ℤ, (a * b) ^ k = a ^ k * b ^ k := fun k => hab.mul_zpow k
    have hmul : orderOf (a * b) = orderOf a * orderOf b :=
      hab.orderOf_mul_eq_mul_orderOf_of_coprime hco
    refine ⟨hz, ?_, ?_, ?_, ?_, ?_, hmul⟩
    · rw [← hmul]; exact pow_orderOf_eq_one _
    · intro u v huv
      have ha : a ^ ((orderOf a : ℤ)) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
      have hb : b ^ ((orderOf b : ℤ)) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
      have hbv : b ^ (v * (orderOf b : ℤ)) = 1 := by
        rw [mul_comm, zpow_mul, hb, one_zpow]
      have hau : a ^ (u * (orderOf a : ℤ)) = 1 := by
        rw [mul_comm, zpow_mul, ha, one_zpow]
      have h1 : (a * b) ^ (v * (orderOf b : ℤ)) = a ^ (v * (orderOf b : ℤ)) := by
        rw [hz, hbv, mul_one]
      have h2 : a ^ (v * (orderOf b : ℤ)) = a := by
        have e : v * (orderOf b : ℤ) = 1 - u * (orderOf a) := by omega
        rw [e, zpow_sub, zpow_one, hau, inv_one, mul_one]
      have h3 : (a * b) ^ (u * (orderOf a : ℤ)) = b := by
        have e : u * (orderOf a : ℤ) = 1 - v * (orderOf b) := by omega
        rw [hz, hau, one_mul, e, zpow_sub, zpow_one, hbv, inv_one, mul_one]
      have hg : Int.gcd (orderOf a) (v * (orderOf b)) = 1 := by
        rw [← Int.isCoprime_iff_gcd_eq_one]
        exact ⟨u, 1, by rw [one_mul]; exact huv⟩
      refine ⟨h1, h2, h3, hg, ?_, ?_⟩
      · constructor
        · intro hd
          have : ((orderOf a : ℤ)) ∣ 1 := by
            rw [← huv]
            exact dvd_add (dvd_mul_left _ _) hd
          exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) this
        · intro h
          rw [h]
          simp
      · intro h
        rw [← h2]; exact h
    · rw [hmul]; exact dvd_mul_right _ _
    · rw [hmul]; exact dvd_mul_left _ _
    · rw [hmul]
  · have h4 : orderOf (Multiplicative.ofAdd (3 : ZMod 12)) = 4 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    have h3 : orderOf (Multiplicative.ofAdd (4 : ZMod 12)) = 3 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    have h12 : orderOf (Multiplicative.ofAdd (3 : ZMod 12) * Multiplicative.ofAdd 4) = 12 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    refine ⟨Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, 1, -1, h4, h3, by norm_num, rfl,
      by decide, ?_, ?_⟩
    · rw [h12]; decide
    · rw [h12, h4]; decide

/-! ### coprime-orders 09 -/

theorem exponent_eq_of {G : Type*} [Monoid G] (n : ℕ) (h : ∀ g : G, g ^ n = 1)
    (h' : n ∣ Monoid.exponent G) : Monoid.exponent G = n :=
  Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one h) h'

set_option maxRecDepth 20000 in
/-- `x.grp.foundations.coprime-orders.09.solution`. -/
theorem exponents :
    (Nat.card (ZMod 24)ˣ = 8 ∧ (∀ x : (ZMod 24)ˣ, x ≠ 1 → orderOf x = 2) ∧
      Monoid.exponent (ZMod 24)ˣ = 2 ∧ ∃ x : (ZMod 24)ˣ, orderOf x = 2) ∧
    (Nat.card (ZMod 16)ˣ = 8 ∧ (∀ x : (ZMod 16)ˣ, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4) ∧
      Monoid.exponent (ZMod 16)ˣ = 4 ∧ ∃ x : (ZMod 16)ˣ, (x : ZMod 16) = 3 ∧ orderOf x = 4) ∧
    (Monoid.exponent (alternatingGroup (Fin 4)) = 6 ∧
      (∀ x : alternatingGroup (Fin 4), orderOf x ≠ 6) ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      Nat.card {x : alternatingGroup (Fin 4) // x ^ 2 = 1 ∧ x ≠ 1} = 3 ∧
      Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1 ∧ x ≠ 1} = 8) ∧
    (Monoid.exponent (Equiv.Perm (Fin 5)) = 60 ∧
      (∀ x : Equiv.Perm (Fin 5), orderOf x ≤ 6) ∧ (∃ x : Equiv.Perm (Fin 5), orderOf x = 6) ∧
      ∀ x : Equiv.Perm (Fin 5), orderOf x ≠ 60) ∧
    ((∀ x : ZMod 6, ∀ y : ZMod 10, addOrderOf (x, y) = Nat.lcm (addOrderOf x) (addOrderOf y)) ∧
      addOrderOf ((1, 1) : ZMod 6 × ZMod 10) = 30 ∧
      AddMonoid.exponent (ZMod 6 × ZMod 10) = 30 ∧ Nat.card (ZMod 6 × ZMod 10) = 60) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h2 : ∀ x : (ZMod 24)ˣ, x ^ 2 = 1 := by decide
    have ho : ∀ x : (ZMod 24)ˣ, x ≠ 1 → orderOf x = 2 := fun x hx =>
      orderOf_eq_prime (h2 x) hx
    have ex : ∃ x : (ZMod 24)ˣ, x ≠ 1 := by decide
    obtain ⟨x, hx⟩ := ex
    refine ⟨?_, ho, ?_, x, ho x hx⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · exact exponent_eq_of 2 h2 (ho x hx ▸ Monoid.order_dvd_exponent x)
  · have h4 : ∀ x : (ZMod 16)ˣ, x ^ 4 = 1 := by decide
    let t : (ZMod 16)ˣ := ⟨3, 11, by decide, by decide⟩
    have ht : orderOf t = 4 := by
      rw [orderOf_eq_iff (by norm_num)]; decide
    refine ⟨?_, ?_, ?_, t, rfl, ht⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · intro x
      have hd : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (h4 x)
      obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rw [he]
      interval_cases k <;> simp
    · exact exponent_eq_of 4 h4 (ht ▸ Monoid.order_dvd_exponent t)
  · have h6 : ∀ x : alternatingGroup (Fin 4), x ^ 6 = 1 := by decide
    have h23 : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
    have e2 : ∃ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∧ x ≠ 1 := by decide
    have e3 : ∃ x : alternatingGroup (Fin 4), x ^ 3 = 1 ∧ x ≠ 1 := by decide
    obtain ⟨a, ha, ha1⟩ := e2
    obtain ⟨b, hb, hb1⟩ := e3
    have oa : orderOf a = 2 := orderOf_eq_prime ha ha1
    have ob : orderOf b = 3 := orderOf_eq_prime hb hb1
    refine ⟨exponent_eq_of 6 h6 ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
        (oa ▸ Monoid.order_dvd_exponent a) (ob ▸ Monoid.order_dvd_exponent b)
    · intro x hx
      rcases h23 x with h | h
      · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
      · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · have h60 : ∀ x : Equiv.Perm (Fin 5), x ^ 60 = 1 := by decide +kernel
    have hsmall : ∀ x : Equiv.Perm (Fin 5), x ^ 4 = 1 ∨ x ^ 5 = 1 ∨ x ^ 6 = 1 := by decide +kernel
    have e4 : ∃ x : Equiv.Perm (Fin 5), x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by decide +kernel
    have e5 : ∃ x : Equiv.Perm (Fin 5), x ^ 5 = 1 ∧ x ≠ 1 := by decide +kernel
    have e6 : ∃ x : Equiv.Perm (Fin 5), x ^ 6 = 1 ∧ x ^ 3 ≠ 1 ∧ x ^ 2 ≠ 1 := by decide +kernel
    obtain ⟨a, ha, ha1⟩ := e4
    obtain ⟨b, hb, hb1⟩ := e5
    obtain ⟨c, hc, hc3, hc2⟩ := e6
    have oa : orderOf a = 2 ^ 2 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using ha1) (by simpa using ha)
    have ob : orderOf b = 5 := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime hb hb1
    have oc : orderOf c = 6 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨hc, fun m hm hm0 h => ?_⟩
      interval_cases m
      · exact hc2 (by rw [pow_one] at h; rw [h, one_pow])
      · exact hc2 h
      · exact hc3 h
      · exact hc2 (by
          have : c ^ 6 = c ^ 4 * c ^ 2 := by rw [← pow_add]
          rw [h, one_mul, hc] at this
          exact this.symm)
      · have : c ^ 6 = c ^ 5 * c := by rw [← pow_succ]
        rw [h, one_mul, hc] at this
        exact hc2 (by rw [← this, one_pow])
    have hle : ∀ x : Equiv.Perm (Fin 5), orderOf x ≤ 6 := by
      intro x
      rcases hsmall x with h | h | h
      all_goals
        have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
    refine ⟨exponent_eq_of 60 h60 ?_, hle, ⟨c, oc⟩, fun x h => ?_⟩
    · have d4 := Monoid.order_dvd_exponent a
      have d5 := Monoid.order_dvd_exponent b
      have d6 := Monoid.order_dvd_exponent c
      rw [oa] at d4; rw [ob] at d5; rw [oc] at d6
      omega
    · have := hle x; omega
  · have hp : ∀ x : ZMod 6, ∀ y : ZMod 10,
        addOrderOf (x, y) = Nat.lcm (addOrderOf x) (addOrderOf y) :=
      fun x y => Prod.addOrderOf (x, y)
    have h1 : addOrderOf ((1, 1) : ZMod 6 × ZMod 10) = 30 := by
      rw [hp, ZMod.addOrderOf_one, ZMod.addOrderOf_one]; decide
    refine ⟨hp, h1, ?_, by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]⟩
    refine Nat.dvd_antisymm ?_ (h1 ▸ AddMonoid.addOrder_dvd_exponent _)
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g => ?_
    revert g; decide

/-! ### coprime-orders 10 -/

theorem eq_of_two_in_cyclic {G : Type*} [Group G] [IsCyclic G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
  have key : ∀ k : ℤ, (g ^ k) ^ 2 = 1 → g ^ k ≠ 1 →
      ∃ s : ℤ, (orderOf g : ℤ) * (2 * s + 1) = 2 * k := by
    intro k h2 h1
    have h2' : g ^ (2 * k) = 1 := by
      rw [mul_comm, zpow_mul]; exact_mod_cast h2
    obtain ⟨t, ht⟩ := orderOf_dvd_iff_zpow_eq_one.2 h2'
    rcases Int.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exfalso
      apply h1
      apply orderOf_dvd_iff_zpow_eq_one.1
      refine ⟨s, ?_⟩
      have : 2 * k = 2 * ((orderOf g : ℤ) * s) := by rw [ht]; ring
      omega
    · exact ⟨s, ht.symm⟩
  obtain ⟨s, hs⟩ := key i hx hx1
  obtain ⟨t, ht⟩ := key j hy hy1
  have heven : Even ((orderOf g : ℤ)) := by
    have : Even ((orderOf g : ℤ) * (2 * s + 1)) := by rw [hs]; exact even_two_mul i
    rcases Int.even_mul.1 this with h | h
    · exact h
    · exact absurd h (Int.not_even_iff_odd.2 ⟨s, rfl⟩)
  obtain ⟨M, hM⟩ := heven
  have hi : i = M * (2 * s + 1) := by
    have : 2 * i = 2 * (M * (2 * s + 1)) := by rw [← hs, hM]; ring
    omega
  have hj : j = M * (2 * t + 1) := by
    have : 2 * j = 2 * (M * (2 * t + 1)) := by rw [← ht, hM]; ring
    omega
  have hd : (orderOf g : ℤ) ∣ i - j := ⟨s - t, by rw [hi, hj, hM]; ring⟩
  have := orderOf_dvd_iff_zpow_eq_one.1 hd
  rwa [zpow_sub, mul_inv_eq_one] at this

theorem order_six_ten {G : Type*} [Group G] (a b : G) (hab : Commute a b)
    (ha : orderOf a = 6) (hb : orderOf b = 10) :
    orderOf (a * b) = 15 ∨ orderOf (a * b) = 30 := by
  have h30 : orderOf (a * b) ∣ 30 := by
    have := hab.orderOf_mul_dvd_lcm
    rwa [ha, hb] at this
  have h1 : a ^ orderOf (a * b) * b ^ orderOf (a * b) = 1 := by
    rw [← hab.mul_pow, pow_orderOf_eq_one]
  have key : ∀ k : ℕ, a ^ (orderOf (a * b) * k) * b ^ (orderOf (a * b) * k) = 1 := by
    intro k
    rw [pow_mul, pow_mul, ← (hab.pow_pow _ _).mul_pow, h1, one_pow]
  have h3 : 6 ∣ orderOf (a * b) * 10 := by
    rw [← ha]; apply orderOf_dvd_of_pow_eq_one
    have hb' : b ^ (orderOf (a * b) * 10) = 1 := by
      rw [mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
    have := key 10
    rwa [hb', mul_one] at this
  have h5 : 10 ∣ orderOf (a * b) * 6 := by
    rw [← hb]; apply orderOf_dvd_of_pow_eq_one
    have ha' : a ^ (orderOf (a * b) * 6) = 1 := by
      rw [mul_comm, pow_mul, ← ha, pow_orderOf_eq_one, one_pow]
    have := key 6
    rwa [ha', one_mul] at this
  have hle : orderOf (a * b) ≤ 30 := Nat.le_of_dvd (by norm_num) h30
  have hpos : orderOf (a * b) ≠ 0 := fun h => by simp [h] at h30
  generalize orderOf (a * b) = d at h3 h5 hle hpos ⊢
  omega

/-- `x.grp.foundations.coprime-orders.10.solution`. -/
theorem sixAndTen :
    (addOrderOf (5 : ZMod 30) = 6 ∧ addOrderOf (3 : ZMod 30) = 10 ∧
      addOrderOf ((5 : ZMod 30) + 3) = 15) ∧
    (addOrderOf ((1, 0) : ZMod 6 × ZMod 10) = 6 ∧ addOrderOf ((0, 1) : ZMod 6 × ZMod 10) = 10 ∧
      addOrderOf ((1, 0) + (0, 1) : ZMod 6 × ZMod 10) = 30 ∧
      (∀ i j : ℤ, i • ((1, 0) : ZMod 6 × ZMod 10) = j • (0, 1) → i • ((1, 0) : ZMod 6 × ZMod 10) = 0)) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → orderOf a = 6 → orderOf b = 10 →
      orderOf (a * b) ≠ 6) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] (a b : G), orderOf a = 6 → orderOf b = 10 →
      orderOf (a * b) = 15 ∧ orderOf (a * b) ≠ 30) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · intro i j h
      have h1 := congrArg Prod.fst h
      simp at h1
      ext <;> simp [h1]
  · intro G _ a b hab ha hb h
    rcases order_six_ten a b hab ha hb with h' | h' <;> omega
  · intro G _ _ a b ha hb
    have hab : Commute a b := by
      let := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    have h2 : (a ^ 3) ^ 2 = 1 := by
      rw [← pow_mul]; show a ^ 6 = 1
      rw [← ha, pow_orderOf_eq_one]
    have h3 : (b ^ 5) ^ 2 = 1 := by
      rw [← pow_mul]; show b ^ 10 = 1
      rw [← hb, pow_orderOf_eq_one]
    have h4 : a ^ 3 ≠ 1 := fun h => by
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
    have h5 : b ^ 5 ≠ 1 := fun h => by
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
    have hz : b ^ 5 = a ^ 3 := (eq_of_two_in_cyclic h2 h3 h4 h5).symm
    have h15 : (a * b) ^ 15 = 1 := by
      have e1 : a ^ 15 = (a ^ 3) ^ 5 := by rw [← pow_mul]
      have e2 : b ^ 15 = (b ^ 5) ^ 3 := by rw [← pow_mul]
      rw [hab.mul_pow, e1, e2, hz, ← pow_add]
      show (a ^ 3) ^ (2 * 4) = 1
      rw [pow_mul, h2, one_pow]
    have hle := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h15)
    rcases order_six_ten a b hab ha hb with h' | h' <;> omega

/-! ### coprime-orders 11 -/

/-- `x.grp.foundations.coprime-orders.11.solution`. -/
theorem torsionSubgroup :
    (∀ (G : Type*) [CommGroup G], ∃ T : Subgroup G, (T : Set G) = {x | IsOfFinOrder x}) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ p : ℤ × ZMod n, IsOfFinAddOrder p ↔ p.1 = 0) ∧
      (∃ T : AddSubgroup (ℤ × ZMod n),
        (T : Set (ℤ × ZMod n)) = {p | IsOfFinAddOrder p} ∧
        (T : Set (ℤ × ZMod n)) = {p | p.1 = 0} ∧ Nat.card T = n) ∧
      addOrderOf ((0, 1) : ℤ × ZMod n) = n ∧
      ¬ IsOfFinAddOrder ((1, 0) : ℤ × ZMod n) ∧
      ¬ (∀ p : ℤ × ZMod n, IsOfFinAddOrder p) ∧
      ¬ (∀ p : ℤ × ZMod n, p ≠ 0 → ¬ IsOfFinAddOrder p)) := by
  constructor
  · intro G _
    exact ⟨CommGroup.torsion G, rfl⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨by omega⟩
    have h01 : addOrderOf ((0, 1) : ℤ × ZMod n) = n := by
      rw [Prod.addOrderOf]; simp [ZMod.addOrderOf_one]
    have hiff : ∀ p : ℤ × ZMod n, IsOfFinAddOrder p ↔ p.1 = 0 := by
      intro p
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      constructor
      · rintro ⟨k, hk, h⟩
        have := congrArg Prod.fst h
        simp at this
        rcases this with h | h
        · omega
        · exact h
      · intro h
        refine ⟨n, by omega, ?_⟩
        ext
        · simp [h]
        · simp
    have hfin : IsOfFinAddOrder ((0, 1) : ℤ × ZMod n) := (hiff _).2 rfl
    have h10 : ¬ IsOfFinAddOrder ((1, 0) : ℤ × ZMod n) := by
      rw [hiff]; simp
    refine ⟨hiff, ?_, h01, h10, fun h => h10 (h _), fun h => h (0, 1) ?_ hfin⟩
    · refine ⟨(AddMonoidHom.fst ℤ (ZMod n)).ker, ?_, ?_, ?_⟩
      · ext p; simp [AddSubgroup.mem_prod, hiff]
      · ext p; simp [AddSubgroup.mem_prod]
      · have e : (AddMonoidHom.fst ℤ (ZMod n)).ker ≃ ZMod n :=
          { toFun := fun p => p.1.2
            invFun := fun y => ⟨(0, y), by simp [AddSubgroup.mem_prod]⟩
            left_inv := fun p => by
              have h : p.1.1 = 0 := p.2
              apply Subtype.ext
              exact Prod.ext h.symm rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_zmod]
    · intro h
      have := congrArg Prod.snd h
      exact one_ne_zero this

/-! ### coprime-orders 13 -/

/-- `x.grp.foundations.coprime-orders.13.solution`. -/
theorem elementsFromCoprimeOrders :
    (∃ a b : (ZMod 13)ˣ, (a : ZMod 13) = 5 ∧ (b : ZMod 13) = 3 ∧ ((a * b : (ZMod 13)ˣ) : ZMod 13) = 2 ∧
      orderOf a = 4 ∧ orderOf b = 3 ∧ orderOf (a * b) = 12) ∧
    (∃ a b c : (ZMod 31)ˣ, (a : ZMod 31) = 30 ∧ (b : ZMod 31) = 5 ∧ (c : ZMod 31) = 2 ∧
      orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf c = 5 ∧
      ((a * b * c : (ZMod 31)ˣ) : ZMod 31) = 21 ∧ orderOf (a * b * c) = 30) ∧
    (∃ a b : (ZMod 41)ˣ, (a : ZMod 41) = 3 ∧ (b : ZMod 41) = 10 ∧ orderOf a = 8 ∧ orderOf b = 5 ∧
      ((a * b : (ZMod 41)ˣ) : ZMod 41) = 30 ∧ orderOf (a * b) = 40) ∧
    (IsCyclic (ZMod 13)ˣ ∧ IsCyclic (ZMod 31)ˣ ∧ IsCyclic (ZMod 41)ˣ ∧
      (∀ x : (ZMod 13)ˣ, (x : ZMod 13) = 2 → Subgroup.zpowers x = ⊤) ∧
      (∀ x : (ZMod 31)ˣ, (x : ZMod 31) = 21 → Subgroup.zpowers x = ⊤) ∧
      (∀ x : (ZMod 41)ˣ, (x : ZMod 41) = 30 → Subgroup.zpowers x = ⊤)) := by
  have gen : ∀ (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ), orderOf x = p - 1 →
      Subgroup.zpowers x = ⊤ := by
    intro p _ x h
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, h, Nat.card_eq_fintype_card, ZMod.card_units]
  have o13 : ∀ x : (ZMod 13)ˣ, (x : ZMod 13) = 2 → orderOf x = 12 := by
    intro x hx
    rw [← orderOf_units, hx, orderOf_eq_iff (by norm_num)]; decide
  have o31 : ∀ x : (ZMod 31)ˣ, (x : ZMod 31) = 21 → orderOf x = 30 := by
    intro x hx
    rw [← orderOf_units, hx, orderOf_eq_iff (by norm_num)]; decide
  have o41 : ∀ x : (ZMod 41)ˣ, (x : ZMod 41) = 30 → orderOf x = 40 := by
    intro x hx
    rw [← orderOf_units, hx, orderOf_eq_iff (by norm_num)]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨5, 8, by decide, by decide⟩, ⟨3, 9, by decide, by decide⟩, rfl, rfl, by decide, ?_, ?_,
      o13 _ (by decide)⟩
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
  · refine ⟨⟨30, 30, by decide, by decide⟩, ⟨5, 25, by decide, by decide⟩,
      ⟨2, 16, by decide, by decide⟩, rfl, rfl, rfl, ?_, ?_, ?_, by decide, o31 _ (by decide)⟩
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
  · refine ⟨⟨3, 14, by decide, by decide⟩, ⟨10, 37, by decide, by decide⟩, rfl, rfl, ?_, ?_,
      by decide, o41 _ (by decide)⟩
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
    · rw [← orderOf_units, orderOf_eq_iff (by norm_num)]; decide
  · have p13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have p31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    have p41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    exact ⟨inferInstance, inferInstance, inferInstance,
      fun x hx => gen 13 x (o13 x hx), fun x hx => gen 31 x (o31 x hx),
      fun x hx => gen 41 x (o41 x hx)⟩

/-! ### coprime-orders 14 -/

/-- `x.grp.foundations.coprime-orders.14.solution`. -/
theorem productOfCyclic (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card (ZMod m × ZMod n) = m * n ∧
    (∀ (x : ZMod m) (y : ZMod n), addOrderOf (x, y) = Nat.lcm (addOrderOf x) (addOrderOf y)) ∧
    (∀ p : ZMod m × ZMod n, addOrderOf p ∣ Nat.lcm m n) ∧
    addOrderOf ((1, 1) : ZMod m × ZMod n) = Nat.lcm m n ∧
    (IsAddCyclic (ZMod m × ZMod n) ↔ Nat.gcd m n = 1) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hc : Nat.card (ZMod m × ZMod n) = m * n := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hp : ∀ (x : ZMod m) (y : ZMod n),
      addOrderOf (x, y) = Nat.lcm (addOrderOf x) (addOrderOf y) :=
    fun x y => Prod.addOrderOf (x, y)
  have hd : ∀ p : ZMod m × ZMod n, addOrderOf p ∣ Nat.lcm m n := by
    rintro ⟨x, y⟩
    rw [hp]
    have h1 : addOrderOf x ∣ m := by
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
    have h2 : addOrderOf y ∣ n := by
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard y
    exact Nat.lcm_dvd (h1.trans (Nat.dvd_lcm_left _ _)) (h2.trans (Nat.dvd_lcm_right _ _))
  refine ⟨hc, hp, hd, by rw [hp, ZMod.addOrderOf_one, ZMod.addOrderOf_one], ?_⟩
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := ZMod m × ZMod n)
    have ho : addOrderOf g = m * n := by
      rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hc]
    have hdvd : m * n ∣ Nat.lcm m n := ho ▸ hd g
    have hpos : 0 < Nat.lcm m n := Nat.lcm_pos (by omega) (by omega)
    have h1 := Nat.le_of_dvd hpos hdvd
    have h2 := Nat.gcd_mul_lcm m n
    have h3 : Nat.gcd m n * Nat.lcm m n ≤ 1 * Nat.lcm m n := by
      rw [one_mul, h2]; exact h1
    have h4 := Nat.le_of_mul_le_mul_right h3 hpos
    have h5 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  · intro h
    have e := (ZMod.chineseRemainder (m := m) (n := n) h).toAddEquiv
    exact isAddCyclic_of_surjective e.toAddMonoidHom e.surjective

/-! ### coprime-orders 17 -/

/-- The map `f_{k,l}(x, y) = (x + k, (-1)^k y + l)` of the plane. -/
def glide (k l : ℤ) : Equiv.Perm (ℝ × ℝ) where
  toFun p := (p.1 + k, ((k.negOnePow : ℤ) : ℝ) * p.2 + l)
  invFun p := (p.1 - k, ((k.negOnePow : ℤ) : ℝ) * (p.2 - l))
  left_inv p := by
    have h : (((k.negOnePow : ℤ) : ℝ)) * ((k.negOnePow : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    ext
    · simp
    · show _ * (_ * p.2 + (l : ℝ) - l) = p.2
      rw [add_sub_cancel_right, ← mul_assoc, h, one_mul]
  right_inv p := by
    have h : (((k.negOnePow : ℤ) : ℝ)) * ((k.negOnePow : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    ext
    · simp
    · show _ * (_ * (p.2 - l)) + (l : ℝ) = p.2
      rw [← mul_assoc, h, one_mul, sub_add_cancel]

theorem glide_apply (k l : ℤ) (p : ℝ × ℝ) :
    glide k l p = (p.1 + k, ((k.negOnePow : ℤ) : ℝ) * p.2 + l) := rfl

theorem glide_mul (k l k' l' : ℤ) :
    glide k l * glide k' l' = glide (k + k') ((k.negOnePow : ℤ) * l' + l) := by
  refine Equiv.ext fun p => ?_
  rw [Equiv.Perm.mul_apply, glide_apply, glide_apply, glide_apply]
  refine Prod.ext ?_ ?_
  · push_cast; ring
  · simp only [Int.negOnePow_add, Units.val_mul]
    push_cast; ring

theorem glide_inj {k l k' l' : ℤ} : glide k l = glide k' l' ↔ k = k' ∧ l = l' := by
  constructor
  · intro h
    have := congrArg (fun f : Equiv.Perm (ℝ × ℝ) => f (0, 0)) h
    simp [glide_apply] at this
    exact this
  · rintro ⟨rfl, rfl⟩; rfl

theorem glide_one : glide 0 0 = 1 := by
  refine Equiv.ext fun p => ?_
  simp [glide_apply]

/-- `x.grp.foundations.coprime-orders.17.solution`. -/
theorem rootsAndGlides :
    (∀ (G : Type*) [CommGroup G], (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
      ∀ (n : ℕ), 1 ≤ n → ∀ x y : G, x ^ n = y ^ n → x = y) ∧
    ((∀ k l k' l' : ℤ,
        glide k l * glide k' l' = glide (k + k') ((k.negOnePow : ℤ) * l' + l)) ∧
      (∀ k l k' l' : ℤ, glide k l = glide k' l' ↔ k = k' ∧ l = l') ∧
      (∃ K : Subgroup (Equiv.Perm (ℝ × ℝ)),
        (K : Set (Equiv.Perm (ℝ × ℝ))) = Set.range (fun p : ℤ × ℤ => glide p.1 p.2)) ∧
      (∀ k l : ℤ, glide k l ^ 2 = glide 2 0 ↔ k = 1) ∧
      Set.Infinite {f : Equiv.Perm (ℝ × ℝ) | (∃ k l, f = glide k l) ∧ f ^ 2 = glide 2 0} ∧
      (∀ k l : ℤ, glide k l ^ 2 = glide 0 2 ↔ k = 0 ∧ l = 1)) ∧
    (glide 1 0 ^ 2 = glide 1 1 ^ 2 ∧ glide 1 0 ≠ glide 1 1 ∧
      glide 1 0 * (glide 1 1)⁻¹ = glide 0 (-1) ∧
      (glide 1 0 * (glide 1 1)⁻¹) ^ 2 = glide 0 (-2) ∧ glide 0 (-2) ≠ 1 ∧
      (glide 1 0 * (glide 1 1)⁻¹) ^ 2 ≠ glide 1 0 ^ 2 * (glide 1 1)⁻¹ ^ 2 ∧
      ¬ Commute (glide 1 0) (glide 1 1) ∧
      (∀ (k l : ℤ) (n : ℕ), 1 ≤ n → glide k l ^ n = 1 → glide k l = 1)) := by
  have sq : ∀ k l : ℤ, glide k l ^ 2 = glide (k + k) ((k.negOnePow : ℤ) * l + l) := by
    intro k l; rw [pow_two, glide_mul]
  have s20 : ∀ k l : ℤ, glide k l ^ 2 = glide 2 0 ↔ k = 1 := by
    intro k l
    rw [sq, glide_inj]
    constructor
    · intro h; omega
    · rintro rfl; simp
  have s02 : ∀ k l : ℤ, glide k l ^ 2 = glide 0 2 ↔ k = 0 ∧ l = 1 := by
    intro k l
    rw [sq, glide_inj]
    constructor
    · rintro ⟨h1, h2⟩
      have hk : k = 0 := by omega
      subst hk
      simp at h2
      omega
    · rintro ⟨rfl, rfl⟩; simp
  have inv : ∀ k l : ℤ, (glide k l)⁻¹ = glide (-k) (-(((-k).negOnePow : ℤ) * l)) := by
    intro k l
    apply inv_eq_of_mul_eq_one_left
    rw [glide_mul, neg_add_cancel, add_neg_cancel, glide_one]
  refine ⟨?_, ⟨glide_mul, fun _ _ _ _ => glide_inj, ?_, s20, ?_, s02⟩, ?_⟩
  · intro G _ htf n hn x y h
    by_contra hne
    have h1 : x * y⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.1 e)
    apply htf _ h1
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn, by rw [mul_pow, inv_pow, h, mul_inv_cancel]⟩
  · refine ⟨{ carrier := Set.range (fun p : ℤ × ℤ => glide p.1 p.2),
              mul_mem' := ?_, one_mem' := ⟨(0, 0), glide_one⟩, inv_mem' := ?_ }, rfl⟩
    · rintro _ _ ⟨⟨k, l⟩, rfl⟩ ⟨⟨k', l'⟩, rfl⟩
      exact ⟨(_, _), (glide_mul k l k' l').symm⟩
    · rintro _ ⟨⟨k, l⟩, rfl⟩
      exact ⟨(_, _), (inv k l).symm⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun l : ℤ => glide 1 l) ?_ ?_
    · intro a b h
      exact (glide_inj.1 h).2
    · intro l
      exact ⟨⟨1, l, rfl⟩, (s20 1 l).2 rfl⟩
  · have hxy : glide 1 0 * (glide 1 1)⁻¹ = glide 0 (-1) := by
      rw [inv, glide_mul, glide_inj]; decide
    have h2 : glide 0 (-1) ^ 2 = glide 0 (-2) := by
      rw [sq, glide_inj]; decide
    have hne : glide 0 (-2) ≠ 1 := by
      rw [← glide_one, Ne, glide_inj]; omega
    have heq : glide 1 0 ^ 2 = glide 1 1 ^ 2 := by
      rw [sq, sq, glide_inj]; decide
    refine ⟨heq, ?_, hxy, by rw [hxy, h2], hne, ?_, ?_, ?_⟩
    · rw [Ne, glide_inj]; omega
    · rw [hxy, h2, heq, inv_pow, mul_inv_cancel]; exact hne
    · intro h
      have := h.eq
      rw [glide_mul, glide_mul, glide_inj] at this
      revert this; decide
    · intro k l n hn h
      have first : ∀ m : ℕ, ((glide k l ^ m) (0, 0)).1 = m * k := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, glide_apply]
          show ((glide k l ^ m) (0, 0)).1 + (k : ℝ) = _
          rw [ih]; push_cast; ring
      have hk : k = 0 := by
        have h1 := first n
        rw [h] at h1
        simp at h1
        rcases h1 with h1 | h1
        · omega
        · exact h1
      subst hk
      have pw : ∀ m : ℕ, glide 0 l ^ m = glide 0 (m * l) := by
        intro m
        induction m with
        | zero => simp [glide_one]
        | succ m ih =>
          rw [pow_succ, ih, glide_mul, glide_inj]
          refine ⟨by simp, ?_⟩
          simp; ring
      rw [pw, ← glide_one, glide_inj] at h
      have hl : l = 0 := by
        rcases mul_eq_zero.1 h.2 with h | h
        · omega
        · exact h
      rw [hl, glide_one]

/-! ### coprime-orders 18 -/

/-- `x.grp.foundations.coprime-orders.18.solution`. -/
theorem trueOrFalse :
    ((∃ (G : Type) (_ : CommGroup G), Infinite G ∧ Monoid.exponent G = 2) ∧
      ¬ (∀ (G : Type) [Group G], Monoid.exponent G ≠ 0 → Finite G) ∧
      -- the witness of (a): sequences of zeros and ones
      (Infinite (ℕ → ZMod 2) ∧ (∀ x : ℕ → ZMod 2, x + x = 0) ∧
        AddMonoid.exponent (ℕ → ZMod 2) = 2)) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → IsOfFinOrder a → ¬ IsOfFinOrder b →
      ¬ IsOfFinOrder (a * b)) ∧
    ((¬ IsOfFinAddOrder (1 : ℤ) ∧ ¬ IsOfFinAddOrder (-1 : ℤ) ∧
        addOrderOf ((1 : ℤ) + (-1)) = 1) ∧
      ¬ (∀ (G : Type) [Group G] (a b : G), Commute a b → ¬ IsOfFinOrder a → ¬ IsOfFinOrder b →
        ¬ IsOfFinOrder (a * b))) ∧
    ((addOrderOf (3 : ZMod 6) = 2 ∧ addOrderOf (1 : ZMod 6) = 6 ∧
        addOrderOf ((3 : ZMod 6) + 1) = 3) ∧
      ¬ (∀ (G : Type) [Group G] (a b : G), Commute a b → orderOf a ∣ orderOf b →
        orderOf (a * b) = orderOf b)) := by
  have e1 : ∃ (G : Type) (_ : CommGroup G), Infinite G ∧ Monoid.exponent G = 2 := by
    refine ⟨Multiplicative (ℕ → ZMod 2), inferInstance, ?_, ?_⟩
    · exact inferInstanceAs (Infinite (ℕ → ZMod 2))
    · have h2 : ∀ x : Multiplicative (ℕ → ZMod 2), x ^ 2 = 1 := by
        intro x
        have : ∀ f : ℕ → ZMod 2, (2 : ℕ) • f = 0 := by
          intro f; funext i
          have : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
          exact this _
        exact this (Multiplicative.toAdd x)
      let y : Multiplicative (ℕ → ZMod 2) := Multiplicative.ofAdd (fun _ => 1)
      have hy : y ≠ 1 := by
        intro h
        have : (1 : ZMod 2) = 0 := congrFun (congrArg Multiplicative.toAdd h) 0
        exact one_ne_zero this
      have oy : orderOf y = 2 := orderOf_eq_prime (h2 y) hy
      have d2 := Monoid.order_dvd_exponent y
      rw [oy] at d2
      exact exponent_eq_of 2 h2 d2
  have inf : ∀ k : ℤ, k ≠ 0 → ¬ IsOfFinOrder (Multiplicative.ofAdd k) := by
    intro k hk h
    rw [isOfFinOrder_iff_pow_eq_one] at h
    obtain ⟨n, hn, h⟩ := h
    have : n • k = 0 := congrArg Multiplicative.toAdd h
    simp at this
    omega
  have c1 : orderOf (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1)) = 1 := by
    rw [orderOf_eq_one_iff]; rfl
  have d : addOrderOf (3 : ZMod 6) = 2 ∧ addOrderOf (1 : ZMod 6) = 6 ∧
      addOrderOf ((3 : ZMod 6) + 1) = 3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
    · exact ZMod.addOrderOf_one 6
    · rw [addOrderOf_eq_iff (by norm_num)]; decide
  have seq2 : ∀ x : ℕ → ZMod 2, x + x = 0 := by
    intro x; funext i
    have : ∀ z : ZMod 2, z + z = 0 := by decide
    exact this _
  have seqexp : AddMonoid.exponent (ℕ → ZMod 2) = 2 := by
    have h2 : AddMonoid.exponent (ℕ → ZMod 2) ∣ 2 :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (fun x => by rw [two_nsmul]; exact seq2 x)
    have o : addOrderOf (fun _ => 1 : ℕ → ZMod 2) = 2 := by
      refine addOrderOf_eq_prime (by rw [two_nsmul]; exact seq2 _) ?_
      intro h
      exact one_ne_zero (congrFun h 0)
    have d := AddMonoid.addOrder_dvd_exponent (fun _ => 1 : ℕ → ZMod 2)
    rw [o] at d
    exact Nat.dvd_antisymm h2 d
  have ninf : ∀ k : ℤ, k ≠ 0 → ¬ IsOfFinAddOrder k := by
    intro k hk h
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h
    obtain ⟨n, hn, h⟩ := h
    simp at h
    omega
  refine ⟨⟨e1, ?_, inferInstance, seq2, seqexp⟩, ?_,
    ⟨⟨ninf 1 one_ne_zero, ninf (-1) (by norm_num), by simp⟩, ?_⟩, d, ?_⟩
  · intro h
    obtain ⟨G, _, hinf, he⟩ := e1
    have := h G (by rw [he]; norm_num)
    exact not_finite G
  · intro G _ a b hab ha hb h
    apply hb
    obtain ⟨k, hk, hk'⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k * m, Nat.mul_pos hk hm, ?_⟩
    have h1 : a ^ (k * m) * b ^ (k * m) = 1 := by
      rw [← hab.mul_pow, pow_mul, hk', one_pow]
    have h2 : a ^ (k * m) = 1 := by rw [mul_comm, pow_mul, hm', one_pow]
    rwa [h2, one_mul] at h1
  · intro h
    exact h (Multiplicative ℤ) _ _ (Commute.all _ _) (inf 1 one_ne_zero) (inf (-1) (by norm_num))
      (orderOf_eq_one_iff.1 c1 ▸ IsOfFinOrder.one)
  · intro h
    have := h (Multiplicative (ZMod 6)) (Multiplicative.ofAdd 3) (Multiplicative.ofAdd 1)
      (Commute.all _ _) (by rw [orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf, d.1, d.2.1]; norm_num)
    rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf, d.2.1, d.2.2] at this
    omega

/-! ### cyclic-by-counting 01 -/

theorem zpowers_top_iff {G : Type*} [Group G] [Finite G] (x : G) :
    Subgroup.zpowers x = ⊤ ↔ orderOf x = Nat.card G := by
  constructor
  · intro h
    rw [← Nat.card_zpowers, h, Subgroup.card_top]
  · intro h
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, h]

theorem not_cyclic_of_pow {G : Type*} [Group G] [Finite G] (d : ℕ) (hd : 0 < d)
    (h : ∀ x : G, x ^ d = 1) (hc : d < Nat.card G) : ¬ IsCyclic G := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have := orderOf_eq_card_of_forall_mem_zpowers hg
  have := Nat.le_of_dvd hd (orderOf_dvd_of_pow_eq_one (h g))
  omega

/-- Number of solutions of `x ^ d = 1` in the units mod `n`. -/
def sols (n d : ℕ) [NeZero n] : ℕ := (Finset.univ.filter (fun x : (ZMod n)ˣ => x ^ d = 1)).card

theorem sols_eq (n d : ℕ) [NeZero n] : Nat.card {x : (ZMod n)ˣ // x ^ d = 1} = sols n d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

/-- `x.grp.foundations.cyclic-by-counting.01.solution`. -/
theorem countSolutions :
    (Nat.card (ZMod 9)ˣ = 6 ∧ Nat.card {x : (ZMod 9)ˣ // x ^ 1 = 1} = 1 ∧
      Nat.card {x : (ZMod 9)ˣ // x ^ 2 = 1} = 2 ∧ Nat.card {x : (ZMod 9)ˣ // x ^ 3 = 1} = 3 ∧
      Nat.card {x : (ZMod 9)ˣ // x ^ 6 = 1} = 6) ∧
    (Nat.card (ZMod 12)ˣ = 4 ∧ Nat.card {x : (ZMod 12)ˣ // x ^ 1 = 1} = 1 ∧
      Nat.card {x : (ZMod 12)ˣ // x ^ 2 = 1} = 4 ∧ Nat.card {x : (ZMod 12)ˣ // x ^ 4 = 1} = 4) ∧
    (Nat.card (ZMod 16)ˣ = 8 ∧ Nat.card {x : (ZMod 16)ˣ // x ^ 1 = 1} = 1 ∧
      Nat.card {x : (ZMod 16)ˣ // x ^ 2 = 1} = 4 ∧ Nat.card {x : (ZMod 16)ˣ // x ^ 4 = 1} = 8 ∧
      Nat.card {x : (ZMod 16)ˣ // x ^ 8 = 1} = 8) ∧
    (IsCyclic (ZMod 9)ˣ ∧ ¬ IsCyclic (ZMod 12)ˣ ∧ ¬ IsCyclic (ZMod 16)ˣ) ∧
    (∀ x : (ZMod 9)ˣ, Subgroup.zpowers x = ⊤ ↔ (x : ZMod 9) = 2 ∨ (x : ZMod 9) = 5) := by
  have c9 : Nat.card (ZMod 9)ˣ = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have c12 : Nat.card (ZMod 12)ˣ = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have c16 : Nat.card (ZMod 16)ˣ = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have gen : ∀ x : (ZMod 9)ˣ, Subgroup.zpowers x = ⊤ ↔ (x : ZMod 9) = 2 ∨ (x : ZMod 9) = 5 := by
    intro x
    rw [zpowers_top_iff, c9, orderOf_eq_iff (by norm_num)]
    revert x; decide
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, gen⟩
  · simp only [sols_eq]
    exact ⟨c9, by decide, by decide, by decide, by decide⟩
  · simp only [sols_eq]
    exact ⟨c12, by decide, by decide, by decide⟩
  · simp only [sols_eq]
    exact ⟨c16, by decide, by decide, by decide, by decide⟩
  · have e : ∃ x : (ZMod 9)ˣ, (x : ZMod 9) = 2 := ⟨⟨2, 5, by decide, by decide⟩, rfl⟩
    obtain ⟨x, hx⟩ := e
    refine ⟨x, fun y => ?_⟩
    have : y ∈ Subgroup.zpowers x := by rw [(gen x).2 (Or.inl hx)]; trivial
    exact this
  · exact not_cyclic_of_pow 2 (by norm_num) (by decide) (by omega)
  · exact not_cyclic_of_pow 4 (by norm_num) (by decide) (by omega)

/-! ### cyclic-by-counting 02 -/

theorem orderOf_test {M : Type*} [Monoid M] (g : M) (n : ℕ) (hn : 0 < n) :
    orderOf g = n ↔ g ^ n = 1 ∧ ∀ d ∈ n.properDivisors, g ^ d ≠ 1 := by
  constructor
  · rintro rfl
    refine ⟨pow_orderOf_eq_one g, fun d hd h => ?_⟩
    rw [Nat.mem_properDivisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn
    have := Nat.le_of_dvd hd0 (orderOf_dvd_of_pow_eq_one h)
    omega
  · rintro ⟨h1, h2⟩
    have hd := orderOf_dvd_of_pow_eq_one h1
    by_contra hne
    have hlt : orderOf g < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
    exact h2 _ (Nat.mem_properDivisors.2 ⟨hd, hlt⟩) (pow_orderOf_eq_one g)

/-- `x.grp.foundations.cyclic-by-counting.02.solution`. -/
theorem primitiveRoots :
    (orderOf (2 : ZMod 29) = 28 ∧ (∀ g : ℕ, 1 ≤ g → g < 2 → orderOf (g : ZMod 29) ≠ 28) ∧
      Nat.card {g : ZMod 29 // orderOf g = 28} = 12 ∧ Nat.totient 28 = 12) ∧
    (orderOf (3 : ZMod 31) = 30 ∧ (∀ g : ℕ, 1 ≤ g → g < 3 → orderOf (g : ZMod 31) ≠ 30) ∧
      Nat.card {g : ZMod 31 // orderOf g = 30} = 8 ∧ Nat.totient 30 = 8) ∧
    (orderOf (2 : ZMod 37) = 36 ∧ (∀ g : ℕ, 1 ≤ g → g < 2 → orderOf (g : ZMod 37) ≠ 36) ∧
      Nat.card {g : ZMod 37 // orderOf g = 36} = 12 ∧ Nat.totient 36 = 12) ∧
    (orderOf (6 : ZMod 41) = 40 ∧ (∀ g : ℕ, 1 ≤ g → g < 6 → orderOf (g : ZMod 41) ≠ 40) ∧
      Nat.card {g : ZMod 41 // orderOf g = 40} = 16 ∧ Nat.totient 40 = 16) ∧
    (∀ g : ZMod 31, orderOf g = 30 ↔
      g ∈ ({3, 11, 12, 13, 17, 21, 22, 24} : Finset (ZMod 31))) := by
  have card : ∀ (p n : ℕ) [NeZero p], 0 < n →
      Nat.card {g : ZMod p // orderOf g = n} =
      (Finset.univ.filter (fun g : ZMod p => g ^ n = 1 ∧ ∀ d ∈ n.properDivisors, g ^ d ≠ 1)).card := by
    intro p n _ hn
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : ZMod p => orderOf_test g n hn)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [orderOf_test _ _ (by norm_num)]; decide +kernel
  · intro g h1 h2
    rw [Ne, orderOf_test _ _ (by norm_num)]
    interval_cases g <;> decide +kernel
  · rw [card 29 28 (by norm_num)]; decide +kernel
  · decide +kernel
  · rw [orderOf_test _ _ (by norm_num)]; decide +kernel
  · intro g h1 h2
    rw [Ne, orderOf_test _ _ (by norm_num)]
    interval_cases g <;> decide +kernel
  · rw [card 31 30 (by norm_num)]; decide +kernel
  · decide +kernel
  · rw [orderOf_test _ _ (by norm_num)]; decide +kernel
  · intro g h1 h2
    rw [Ne, orderOf_test _ _ (by norm_num)]
    interval_cases g <;> decide +kernel
  · rw [card 37 36 (by norm_num)]; decide +kernel
  · decide +kernel
  · rw [orderOf_test _ _ (by norm_num)]; decide +kernel
  · intro g h1 h2
    rw [Ne, orderOf_test _ _ (by norm_num)]
    interval_cases g <;> decide +kernel
  · rw [card 41 40 (by norm_num)]; decide +kernel
  · decide +kernel
  · intro g
    rw [orderOf_test _ _ (by norm_num)]
    revert g; decide +kernel

end Arche.Lessons.Sol.L1.B12
