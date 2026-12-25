import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.order-of-commuting-product.two-orders`.
The identity `e` is `1`. In a product of maps the right factor acts first. `orderOf x` is the order of `x`,
and it is `0` if the order is infinite. The residues modulo `n` under addition are written as the
multiplicative group `Multiplicative (ZMod n)`, in which `ofAdd x * ofAdd y = ofAdd (x + y)`. -/

set_option autoImplicit false

open Multiplicative (ofAdd)

namespace Arche.Drills.Items.TwoOrders

/-! ### Tools -/

/-- If `a` and `b` commute and their orders are coprime, then `(ab)^k = a^i b^j` exactly when `k` and `i`
have the same residue modulo the order of `a`, and `k` and `j` modulo the order of `b`. -/
theorem sorted_power {G : Type*} [Group G] {a b : G} (h : a * b = b * a)
    (co : (orderOf a).Coprime (orderOf b)) (k i j : ℤ) :
    (a * b) ^ k = a ^ i * b ^ j ↔ k ≡ i [ZMOD orderOf a] ∧ k ≡ j [ZMOD orderOf b] := by
  have hc : Commute a b := h
  rw [← zpow_eq_zpow_iff_modEq, ← zpow_eq_zpow_iff_modEq, hc.mul_zpow]
  refine ⟨fun e => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have e1 : a ^ (k - i) * b ^ (k - j) = 1 := by
    rw [sub_eq_neg_add, zpow_add, zpow_sub, mul_assoc, ← mul_assoc (a ^ k), e]
    group
  have o := ((hc.zpow_zpow (k - i) (k - j))).orderOf_mul_eq_mul_orderOf_of_coprime
    ((co.coprime_dvd_left (orderOf_dvd_of_mem_zpowers ⟨_, rfl⟩)).coprime_dvd_right
      (orderOf_dvd_of_mem_zpowers ⟨_, rfl⟩))
  rw [e1, orderOf_one] at o
  obtain ⟨o1, o2⟩ := mul_eq_one.1 o.symm
  rw [orderOf_eq_one_iff, zpow_sub, mul_inv_eq_one] at o1 o2
  exact ⟨o1, o2⟩

/-- The order of the residue of `x` modulo `n` under addition is `n / gcd(n, x)`. -/
theorem order_residue (n x : ℕ) (hn : n ≠ 0) :
    orderOf (ofAdd (x : ZMod n)) = n / n.gcd x := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe x hn]

/-! ### Powers of a product -/

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/two-remainders`. In every group, if `ab =
ba` and `a`, `b` have the orders `3` and `5`, then among the exponents `0 ≤ i ≤ 2` and `0 ≤ j ≤ 4` only `i =
1, j = 0` give `(ab)^100`, and only `i = 2, j = 1` give `(ab)^(-4)`. The residues `5` and `3` modulo `15` are
such elements. -/
theorem two_remainders :
    (∀ (G : Type*) [Group G] (a b : G), a * b = b * a → orderOf a = 3 → orderOf b = 5 →
      (∀ i j : ℕ, i ≤ 2 → j ≤ 4 →
        ((a * b) ^ 100 = a ^ i * b ^ j ↔ i = 1 ∧ j = 0) ∧
        ((a * b) ^ (-4 : ℤ) = a ^ i * b ^ j ↔ i = 2 ∧ j = 1)) ∧
      (a * b) ^ 100 = a ^ 100 * b ^ 100 ∧ (a * b) ^ 100 = a ∧
      (a * b) ^ (-4 : ℤ) = a ^ (-4 : ℤ) * b ^ (-4 : ℤ) ∧ (a * b) ^ (-4 : ℤ) = a ^ 2 * b) ∧
    ((100 : ℤ) = 33 * 3 + 1 ∧ (100 : ℤ) = 20 * 5 ∧ (-4 : ℤ) = -2 * 3 + 2 ∧ (-4 : ℤ) = -5 + 1) ∧
    (∃ a b : Multiplicative (ZMod 15), a * b = b * a ∧ orderOf a = 3 ∧ orderOf b = 5) := by
  refine ⟨fun G _ a b h ha hb => ?_, by norm_num, ofAdd ((5 : ℕ) : ZMod 15), ofAdd ((3 : ℕ) : ZMod 15),
    mul_comm _ _, order_residue 15 5 (by norm_num), order_residue 15 3 (by norm_num)⟩
  have hc : Commute a b := h
  have key : ∀ i j : ℕ, i ≤ 2 → j ≤ 4 →
      ((a * b) ^ 100 = a ^ i * b ^ j ↔ i = 1 ∧ j = 0) ∧
      ((a * b) ^ (-4 : ℤ) = a ^ i * b ^ j ↔ i = 2 ∧ j = 1) := by
    intro i j hi hj
    have s := fun k : ℤ => sorted_power h (by rw [ha, hb]; norm_num) k i j
    simp only [ha, hb, Int.ModEq, zpow_natCast] at s
    have s1 := s (100 : ℕ)
    rw [zpow_natCast] at s1
    rw [s1, s (-4)]
    constructor <;> omega
  refine ⟨key, hc.mul_pow 100, ?_, hc.mul_zpow (-4), ?_⟩
  · simpa using ((key 1 0 (by norm_num) (by norm_num)).1).2 ⟨rfl, rfl⟩
  · simpa using ((key 2 1 (by norm_num) (by norm_num)).2).2 ⟨rfl, rfl⟩

/-! ### Back to the factors -/

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/which-power-is-the-factor`. In every
group, if `ab = ba` and `a`, `b` have the orders `4` and `9`, then for `0 ≤ k ≤ 35` the power `(ab)^k` is `a`
only for `k = 9`, `b` only for `k = 28` and `a⁻¹` only for `k = 27`. The next part is the explanation, for
every integer `k`: which remainders decide this, and that `ab` has order `36`. The residues `9` and `4` modulo
`36` are such elements. -/
theorem which_power_is_the_factor :
    (∀ (G : Type*) [Group G] (a b : G), a * b = b * a → orderOf a = 4 → orderOf b = 9 →
      (∀ k : ℕ, k ≤ 35 → ((a * b) ^ k = a ↔ k = 9) ∧ ((a * b) ^ k = b ↔ k = 28) ∧
        ((a * b) ^ k = a⁻¹ ↔ k = 27)) ∧
      (∀ k : ℤ, ((a * b) ^ k = a ↔ 9 ∣ k ∧ k % 4 = 1) ∧ ((a * b) ^ k = b ↔ 4 ∣ k ∧ k % 9 = 1) ∧
        ((a * b) ^ k = a⁻¹ ↔ 9 ∣ k ∧ k % 4 = 3)) ∧
      orderOf (a * b) = 36) ∧
    (∃ a b : Multiplicative (ZMod 36), a * b = b * a ∧ orderOf a = 4 ∧ orderOf b = 9) := by
  refine ⟨fun G _ a b h ha hb => ?_, ofAdd ((9 : ℕ) : ZMod 36), ofAdd ((4 : ℕ) : ZMod 36),
    mul_comm _ _, order_residue 36 9 (by norm_num), order_residue 36 4 (by norm_num)⟩
  have co : (orderOf a).Coprime (orderOf b) := by rw [ha, hb]; norm_num
  have s := sorted_power h co
  simp only [ha, hb, Int.ModEq] at s
  have key : ∀ k : ℤ, ((a * b) ^ k = a ↔ 9 ∣ k ∧ k % 4 = 1) ∧
      ((a * b) ^ k = b ↔ 4 ∣ k ∧ k % 9 = 1) ∧ ((a * b) ^ k = a⁻¹ ↔ 9 ∣ k ∧ k % 4 = 3) := by
    intro k
    have s1 := s k 1 0
    have s2 := s k 0 1
    have s3 := s k (-1) 0
    simp only [zpow_one, zpow_zero, mul_one, one_mul, zpow_neg] at s1 s2 s3
    rw [s1, s2, s3]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨fun k hk => ?_, key, ?_⟩
  · have := key k
    rw [zpow_natCast] at this
    rw [this.1, this.2.1, this.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime h co, ha, hb]

/-! ### What can the order be? -/

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/orders-ten-and-fifteen`. In every group,
if `ab = ba` and `a`, `b` have the orders `10` and `15`, then the order of `ab` divides `30` and is a multiple
of `6`, so it is `6` or `30`, and not `5`, `10` or `15`. Both occur modulo `30` under addition: `3` has order
`10`, `2` and `4` have order `15`, `3 + 2 = 5` has order `6` and `3 + 4 = 7` has order `30`. -/
theorem orders_ten_and_fifteen :
    (∀ (G : Type*) [Group G] (a b : G), a * b = b * a → orderOf a = 10 → orderOf b = 15 →
      (orderOf (a * b) ∣ 30 ∧ 6 ∣ orderOf (a * b)) ∧ (orderOf (a * b) = 6 ∨ orderOf (a * b) = 30) ∧
      orderOf (a * b) ≠ 5 ∧ orderOf (a * b) ≠ 10 ∧ orderOf (a * b) ≠ 15) ∧
    (∀ a b c : Multiplicative (ZMod 30), a = ofAdd 3 → b = ofAdd 2 → c = ofAdd 4 →
      a * b = b * a ∧ a * c = c * a ∧ orderOf a = 10 ∧ orderOf b = 15 ∧ orderOf c = 15 ∧
      a * b = ofAdd 5 ∧ orderOf (a * b) = 6 ∧ a * c = ofAdd 7 ∧ orderOf (a * c) = 30) ∧
    (Nat.lcm 10 15 = 30 ∧ Nat.gcd 10 15 = 5 ∧ 30 / 5 = 6) := by
  refine ⟨fun G _ a b h ha hb => ?_, ?_, by decide⟩
  · have hc : Commute a b := h
    have h1 : orderOf (a * b) ∣ 30 := by
      have := hc.orderOf_mul_dvd_lcm
      rwa [ha, hb] at this
    have h2 : 15 ∣ Nat.lcm 10 (orderOf (a * b)) := by
      have := hc.orderOf_dvd_lcm_mul
      rwa [ha, hb] at this
    have h3 : 10 ∣ Nat.lcm 15 (orderOf (a * b)) := by
      have := hc.symm.orderOf_dvd_lcm_mul
      rwa [ha, hb, ← h] at this
    have hle := Nat.le_of_dvd (by norm_num) h1
    generalize orderOf (a * b) = n at *
    interval_cases n <;> revert h1 h2 h3 <;> decide
  · rintro a b c rfl rfl rfl
    have o := fun x : ℕ => order_residue 30 x (by norm_num)
    have e5 : (ofAdd 3 * ofAdd 2 : Multiplicative (ZMod 30)) = ofAdd 5 := by decide
    have e7 : (ofAdd 3 * ofAdd 4 : Multiplicative (ZMod 30)) = ofAdd 7 := by decide
    exact ⟨mul_comm _ _, mul_comm _ _, o 3, o 2, o 4, e5, e5 ▸ o 5, e7, e7 ▸ o 7⟩

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/two-different-ones-of-order-two`. In
every group, if `a` and `b` are different, have order `2` and commute, then `ab` has order `2`. The rest is
the explanation: `(ab)² = a²b² = e`, and `ab = e` would give `b = a⁻¹ = a`. There are such elements. -/
theorem two_different_ones_of_order_two :
    (∀ (G : Type*) [Group G] (a b : G), a ≠ b → orderOf a = 2 → orderOf b = 2 → a * b = b * a →
      orderOf (a * b) = 2 ∧ (a * b) ^ 2 = a ^ 2 * b ^ 2 ∧ a ^ 2 * b ^ 2 = 1 ∧
      (a * b = 1 → b = a⁻¹) ∧ a⁻¹ = a) ∧
    (∃ a b : Multiplicative (ZMod 2 × ZMod 2),
      a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2 ∧ a * b = b * a) := by
  refine ⟨fun G _ a b ne ha hb h => ?_, ofAdd (1, 0), ofAdd (0, 1), by decide,
    orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide), mul_comm _ _⟩
  have a2 : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
  have b2 : b ^ 2 = 1 := hb ▸ pow_orderOf_eq_one b
  have hp : (a * b) ^ 2 = a ^ 2 * b ^ 2 := Commute.mul_pow h 2
  have e : a ^ 2 * b ^ 2 = 1 := by rw [a2, b2, one_mul]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq, a2])
  have ib : a * b = 1 → b = a⁻¹ := fun h => (inv_eq_of_mul_eq_one_right h).symm
  exact ⟨orderOf_eq_prime (hp.trans e) fun h1 => ne ((ib h1).trans ia).symm, hp, e, ib, ia⟩

/-! ### Build an element -/

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/an-element-of-order-sixty`. In every
group, if `ab = ba` and `a`, `b` have the orders `20` and `30`, then `ab^10` and `a^5b^2` have order `60`. The
order of `a^2b` divides `30` and `a^4b^5` has order `30`, so neither ever has order `60`. And `ab` need not
have order `60`: modulo `60` under addition `3` has order `20`, `2` has order `30`, and `3 + 2 = 5` has order
`12`. The orders of the powers are those of the explanation. -/
theorem an_element_of_order_sixty :
    (∀ (G : Type*) [Group G] (a b : G), a * b = b * a → orderOf a = 20 → orderOf b = 30 →
      (orderOf (a * b ^ 10) = 60 ∧ orderOf (a ^ 5 * b ^ 2) = 60 ∧
        orderOf (a ^ 2 * b) ≠ 60 ∧ orderOf (a ^ 4 * b ^ 5) ≠ 60) ∧
      (orderOf (b ^ 10) = 3 ∧ orderOf (a ^ 5) = 4 ∧ orderOf (b ^ 2) = 15 ∧ orderOf (a ^ 2) = 10 ∧
        orderOf (a ^ 2 * b) ∣ 30 ∧ orderOf (a ^ 4) = 5 ∧ orderOf (b ^ 5) = 6 ∧
        orderOf (a ^ 4 * b ^ 5) = 30)) ∧
    (∀ a b : Multiplicative (ZMod 60), a = ofAdd 3 → b = ofAdd 2 →
      a * b = b * a ∧ orderOf a = 20 ∧ orderOf b = 30 ∧ a * b = ofAdd 5 ∧ orderOf (a * b) = 12) := by
  refine ⟨fun G _ a b h ha hb => ?_, ?_⟩
  · have hc : Commute a b := h
    have pa : ∀ n, n ≠ 0 → orderOf (a ^ n) = 20 / Nat.gcd 20 n := fun n hn => by rw [orderOf_pow' a hn, ha]
    have pb : ∀ n, n ≠ 0 → orderOf (b ^ n) = 30 / Nat.gcd 30 n := fun n hn => by rw [orderOf_pow' b hn, hb]
    have b10 : orderOf (b ^ 10) = 3 := pb 10 (by norm_num)
    have a5 : orderOf (a ^ 5) = 4 := pa 5 (by norm_num)
    have b2 : orderOf (b ^ 2) = 15 := pb 2 (by norm_num)
    have a2 : orderOf (a ^ 2) = 10 := pa 2 (by norm_num)
    have a4 : orderOf (a ^ 4) = 5 := pa 4 (by norm_num)
    have b5 : orderOf (b ^ 5) = 6 := pb 5 (by norm_num)
    have d : orderOf (a ^ 2 * b) ∣ 30 := by
      have := (hc.pow_left 2).orderOf_mul_dvd_lcm
      rwa [a2, hb] at this
    have o45 : orderOf (a ^ 4 * b ^ 5) = 30 := by
      rw [(hc.pow_pow 4 5).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [a4, b5]; norm_num), a4, b5]
    refine ⟨⟨?_, ?_, fun e => ?_, by rw [o45]; norm_num⟩, b10, a5, b2, a2, d, a4, b5, o45⟩
    · rw [(hc.pow_right 10).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, b10]; norm_num), ha, b10]
    · rw [(hc.pow_pow 5 2).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [a5, b2]; norm_num), a5, b2]
    · rw [e] at d
      revert d
      decide
  · rintro a b rfl rfl
    have o := fun x : ℕ => order_residue 60 x (by norm_num)
    have e5 : (ofAdd 3 * ofAdd 2 : Multiplicative (ZMod 60)) = ofAdd 5 := by decide
    exact ⟨mul_comm _ _, o 3, o 2, e5, e5 ▸ o 5⟩

/-! ### If they do not commute -/

/-- The bijection `s(x) = -x` of a commutative group written with `+`, such as the residues modulo `n` or
the real line. -/
def s (A : Type*) [AddCommGroup A] : Equiv.Perm A := ⟨fun x => -x, fun x => -x, neg_neg, neg_neg⟩

/-- The bijection `r(x) = c - x`. -/
def r {A : Type*} [AddCommGroup A] (c : A) : Equiv.Perm A :=
  ⟨fun x => c - x, fun x => c - x, sub_sub_cancel c, sub_sub_cancel c⟩

/-- The product `sr`, in which `r` acts first, subtracts `c`. -/
theorem s_mul_r {A : Type*} [AddCommGroup A] (c x : A) : (s A * r c) x = x - c := neg_sub c x

/-- The `k`-th power of `sr` subtracts `c` exactly `k` times. -/
theorem s_mul_r_pow {A : Type*} [AddCommGroup A] (c : A) (k : ℕ) (x : A) :
    ((s A * r c) ^ k) x = x - k • c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, s_mul_r, succ_nsmul, sub_sub]

/-- The order of `sr` is the order of `c` under addition. -/
theorem order_s_mul_r {A : Type*} [AddCommGroup A] (c : A) : orderOf (s A * r c) = addOrderOf c := by
  rw [← orderOf_ofAdd_eq_addOrderOf, orderOf_eq_orderOf_iff]
  intro k
  rw [← ofAdd_nsmul, ofAdd_eq_one]
  constructor
  · intro h
    have := s_mul_r_pow c k 0
    rw [h, Equiv.Perm.one_apply, zero_sub, eq_comm, neg_eq_zero] at this
    exact this
  · intro h
    ext x
    rw [s_mul_r_pow, h, sub_zero, Equiv.Perm.one_apply]

/-- If some element is not its own negative, then `s` and `r` have order `2`. -/
theorem order_two {A : Type*} [AddCommGroup A] (c y : A) (hy : -y ≠ y) :
    orderOf (s A) = 2 ∧ orderOf (r c) = 2 := by
  constructor
  · refine orderOf_eq_prime (Equiv.ext fun x => neg_neg x) fun h => hy ?_
    exact Equiv.congr_fun h y
  · refine orderOf_eq_prime (Equiv.ext fun x => sub_sub_cancel c x) fun h => hy ?_
    have h0 : c - 0 = 0 := Equiv.congr_fun h 0
    have h1 : c - y = y := Equiv.congr_fun h y
    rw [sub_zero] at h0
    rwa [h0, zero_sub] at h1

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/two-reflections-of-a-clock`. The order of
`sr` in the four rows is `6`, `3`, `9` and `4`. In general `sr` subtracts `c`, its order is the order of `c`
under addition modulo `n`, and this is `n / gcd(n, c)`. For `n ≥ 3`, so in all four rows, `s` and `r` have
order `2`. -/
theorem two_reflections_of_a_clock :
    (orderOf (s (ZMod 6) * r (1 : ZMod 6)) = 6 ∧ orderOf (s (ZMod 6) * r (2 : ZMod 6)) = 3 ∧
      orderOf (s (ZMod 9) * r (2 : ZMod 9)) = 9 ∧ orderOf (s (ZMod 8) * r (6 : ZMod 8)) = 4) ∧
    (∀ (n : ℕ) (c x : ZMod n), s (ZMod n) x = -x ∧ r c x = c - x ∧
      (s (ZMod n) * r c) x = s (ZMod n) (r c x) ∧ (s (ZMod n) * r c) x = x - c) ∧
    (∀ (n : ℕ) (c : ZMod n), orderOf (s (ZMod n) * r c) = addOrderOf c) ∧
    (∀ n c : ℕ, n ≠ 0 → orderOf (s (ZMod n) * r (c : ZMod n)) = n / n.gcd c) ∧
    (∀ (n : ℕ) (c : ZMod n), 3 ≤ n → orderOf (s (ZMod n)) = 2 ∧ orderOf (r c) = 2) := by
  have g : ∀ n c : ℕ, n ≠ 0 → orderOf (s (ZMod n) * r (c : ZMod n)) = n / n.gcd c := fun n c hn => by
    rw [order_s_mul_r, ZMod.addOrderOf_coe c hn]
  refine ⟨⟨by simpa using g 6 1 (by norm_num), g 6 2 (by norm_num), g 9 2 (by norm_num),
    g 8 6 (by norm_num)⟩, fun n c x => ⟨rfl, rfl, rfl, s_mul_r c x⟩, fun n c => order_s_mul_r c, g,
    fun n c hn => order_two c 1 fun h => ?_⟩
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    push_cast
    rw [← one_add_one_eq_two]
    nth_rewrite 1 [← h]
    exact neg_add_cancel 1
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 h2)
  omega

/-- `a` and `bab⁻¹` have the same order. -/
theorem order_conj {G : Type*} [Group G] (a b : G) : orderOf (b * a * b⁻¹) = orderOf a := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [conj_pow, conj_eq_one_iff]

/-- `ba` is `ab` with `a⁻¹` on the left and `a` on the right. -/
theorem ba_eq {G : Type*} [Group G] (a b : G) : b * a = a⁻¹ * (a * b) * a := by group

/-- `ab` and `ba` have the same order. -/
theorem order_swap {G : Type*} [Group G] (a b : G) : orderOf (b * a) = orderOf (a * b) := by
  have := order_conj (a * b) a⁻¹
  rwa [inv_inv, ← ba_eq] at this

/-- Drill `dev.grp.foundations.order-of-commuting-product.two-orders/what-still-holds`. In every group, for
all `a` and `b`, of finite order or not, `a` and `a⁻¹` have the same order, so do `a` and `bab⁻¹`, and so do
`ab` and `ba`; if one of the two orders is infinite, so is the other. But `(ab)² = a²b²` holds exactly when
`ba = ab`, and it fails for two permutations of three points, which have finite order. And the reflections `x
↦ -x` and `x ↦ 1 - x` of the real line have order `2`, while their products are the shifts by `-1` and `1` and
have infinite order. The rest are the reasons given. -/
theorem what_still_holds :
    (∀ (G : Type*) [Group G] (a b : G),
      (orderOf a⁻¹ = orderOf a ∧ orderOf (b * a * b⁻¹) = orderOf a ∧ orderOf (b * a) = orderOf (a * b)) ∧
      ((a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ b * a = a * b) ∧
      (∀ k : ℤ, a⁻¹ ^ k = (a ^ k)⁻¹ ∧ (a⁻¹ ^ k = 1 ↔ a ^ k = 1) ∧
        (b * a * b⁻¹) ^ k = b * a ^ k * b⁻¹ ∧ ((b * a * b⁻¹) ^ k = 1 ↔ a ^ k = 1)) ∧
      b * a = a⁻¹ * (a * b) * a) ∧
    (∃ a b : Equiv.Perm (Fin 3), IsOfFinOrder a ∧ IsOfFinOrder b ∧ (a * b) ^ 2 ≠ a ^ 2 * b ^ 2) ∧
    (∃ a b : Equiv.Perm ℝ, (∀ x, a x = -x) ∧ (∀ x, b x = 1 - x) ∧ orderOf a = 2 ∧ orderOf b = 2 ∧
      (∀ x, (a * b) x = x - 1) ∧ (∀ x, (b * a) x = x + 1) ∧
      ¬ IsOfFinOrder (a * b) ∧ ¬ IsOfFinOrder (b * a)) := by
  refine ⟨fun G _ a b => ⟨⟨orderOf_inv a, order_conj a b, order_swap a b⟩, ?_,
    fun k => ⟨inv_zpow a k, ?_, conj_zpow, ?_⟩,
    ba_eq a b⟩, ⟨c[0, 1], c[1, 2], isOfFinOrder_of_finite _, isOfFinOrder_of_finite _, by decide⟩, ?_⟩
  · rw [sq, sq, sq, mul_assoc, mul_assoc, mul_left_cancel_iff, ← mul_assoc, ← mul_assoc,
      mul_right_cancel_iff]
  · rw [inv_zpow, inv_eq_one]
  · rw [conj_zpow, conj_eq_one_iff]
  · obtain ⟨o1, o2⟩ := order_two (1 : ℝ) 1 (by norm_num)
    have inf : ¬ IsOfFinOrder (s ℝ * r (1 : ℝ)) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨k, hk, h⟩
      have := s_mul_r_pow (1 : ℝ) k 0
      rw [h, Equiv.Perm.one_apply, nsmul_eq_mul, mul_one, zero_sub, eq_comm, neg_eq_zero,
        Nat.cast_eq_zero] at this
      omega
    refine ⟨s ℝ, r 1, fun _ => rfl, fun _ => rfl, o1, o2, s_mul_r 1, fun x => ?_, inf, ?_⟩
    · change 1 - -x = x + 1
      ring
    · rwa [← orderOf_pos_iff, order_swap, orderOf_pos_iff]

end Arche.Drills.Items.TwoOrders
