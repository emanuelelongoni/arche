import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.order-of-power.come-back`. The identity `e`
is `1`, and `orderOf g` is the least `k ≥ 1` with `g ^ k = 1`, or `0` if there is none. Exponents are
integers where the drill has a negative one. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ComeBack

/-- For every `n ≥ 1` there is a group with an element of order `n`: the residue `1` modulo `n` under
addition. So the elements that the drills speak of exist. -/
theorem exists_order (n : ℕ) : ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n :=
  ⟨Multiplicative (ZMod n), inferInstance, Multiplicative.ofAdd 1, by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩

/-- Two powers are equal exactly when the order divides the difference of the exponents. -/
theorem equal_powers {G : Type*} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) (i j : ℤ) :
    g ^ i = g ^ j ↔ (n : ℤ) ∣ i - j := by
  rw [← h, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]

/-! ### Which powers agree? -/

/-- Drill `…come-back/smaller-exponents`. If `g` has order `7`, then for `0 ≤ r ≤ 6` the four elements are
`g ^ r` exactly for `r = 2`, `4`, `5` and `6`. Two powers of `g` are equal exactly when the exponents have
the same remainder on division by `7`. The rest are the computations of the explanation. -/
theorem smaller_exponents :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 7 →
      (∀ r : ℤ, 0 ≤ r → r ≤ 6 →
        (g ^ (100 : ℤ) = g ^ r ↔ r = 2) ∧ (g ^ (-3 : ℤ) = g ^ r ↔ r = 4) ∧
        (g ^ (21 : ℤ) * g ^ (5 : ℤ) = g ^ r ↔ r = 5) ∧ ((g ^ (4 : ℤ)) ^ (5 : ℤ) = g ^ r ↔ r = 6)) ∧
      (∀ i j : ℤ, g ^ i = g ^ j ↔ i % 7 = j % 7) ∧
      g ^ (21 : ℤ) * g ^ (5 : ℤ) = g ^ (26 : ℤ) ∧ (g ^ (4 : ℤ)) ^ (5 : ℤ) = g ^ (20 : ℤ)) ∧
    ((100 : ℤ) = 14 * 7 + 2 ∧ (-3 : ℤ) = -7 + 4 ∧ (26 : ℤ) = 3 * 7 + 5 ∧ (20 : ℤ) = 2 * 7 + 6) := by
  refine ⟨fun G _ g h => ?_, by norm_num⟩
  have a : g ^ (21 : ℤ) * g ^ (5 : ℤ) = g ^ (26 : ℤ) := by rw [← zpow_add]; norm_num
  have b : (g ^ (4 : ℤ)) ^ (5 : ℤ) = g ^ (20 : ℤ) := by rw [← zpow_mul]; norm_num
  refine ⟨fun r h0 h6 => ?_, fun i j => ?_, a, b⟩
  · rw [a, b]
    simp only [equal_powers h]
    omega
  · rw [equal_powers h]
    omega

/-- An element of order `3` satisfies `g ^ 10 = g ^ 25`, and `g ^ 5 = g ^ 2` is not `e`. -/
theorem three {G : Type*} [Group G] (g : G) (h : orderOf g = 3) :
    g ^ 10 = g ^ 25 ∧ g ^ 5 = g ^ 2 ∧ g ^ 5 ≠ 1 := by
  have h3 : g ^ 3 = 1 := h ▸ pow_orderOf_eq_one g
  refine ⟨?_, ?_, fun h5 => ?_⟩
  · rw [show 25 = 10 + 3 * 5 from rfl, pow_add, pow_mul, h3, one_pow, mul_one]
  · rw [show 5 = 2 + 3 from rfl, pow_add, h3, mul_one]
  · have := orderOf_dvd_of_pow_eq_one h5
    rw [h] at this
    omega

/-- Drill `…come-back/two-powers-are-equal`. From `g ^ 10 = g ^ 25` it follows in every group that
`g ^ 15 = e`, that the order is finite and divides `15`, so that it is `1`, `3`, `5` or `15`, and that
`g ^ 40 = g ^ 10`. All four orders occur. It does not follow that `g ^ 5 = e` or that the order is `15`:
an element of order `3` satisfies the equation, and for it `g ^ 5 = g ^ 2` is not `e`. The residue `1`
modulo `3` under addition is such an element. -/
theorem two_powers_are_equal :
    (∀ (G : Type*) [Group G] (g : G), g ^ 10 = g ^ 25 →
      g ^ 15 = 1 ∧ orderOf g ∣ 15 ∧ g ^ 40 = g ^ 10 ∧
      IsOfFinOrder g ∧ (orderOf g = 1 ∨ orderOf g = 3 ∨ orderOf g = 5 ∨ orderOf g = 15)) ∧
    (¬ ∀ (G : Type) [Group G] (g : G), g ^ 10 = g ^ 25 → g ^ 5 = 1) ∧
    (¬ ∀ (G : Type) [Group G] (g : G), g ^ 10 = g ^ 25 → orderOf g = 15) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 3 → g ^ 10 = g ^ 25 ∧ g ^ 5 = g ^ 2 ∧ g ^ 5 ≠ 1) ∧
    (∀ n : ℕ, n ∣ 15 → ∃ (G : Type) (_ : Group G) (g : G), g ^ 10 = g ^ 25 ∧ orderOf g = n) ∧
    addOrderOf (1 : ZMod 3) = 3 := by
  obtain ⟨G₃, _, g₃, h₃⟩ := exists_order 3
  refine ⟨fun G _ g h => ?_, fun H => (three g₃ h₃).2.2 (H G₃ g₃ (three g₃ h₃).1), fun H => ?_,
    fun G _ g h => three g h, fun n hn => ?_, ZMod.addOrderOf_one 3⟩
  · have h15 : g ^ 15 = 1 := by
      rw [show 25 = 10 + 15 from rfl, pow_add] at h
      exact left_eq_mul.1 h
    have hd := orderOf_dvd_of_pow_eq_one h15
    refine ⟨h15, hd, ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨15, by norm_num, h15⟩, ?_⟩
    · rw [show 40 = 10 + 15 * 2 from rfl, pow_add, pow_mul, h15, one_pow, mul_one]
    · have hle := Nat.le_of_dvd (by norm_num) hd
      generalize orderOf g = n at hd hle
      interval_cases n <;> omega
  · have := H G₃ g₃ (three g₃ h₃).1
    omega
  · obtain ⟨G, i, g, h⟩ := exists_order n
    have h15 : g ^ 15 = 1 := orderOf_dvd_iff_pow_eq_one.1 (h ▸ hn)
    exact ⟨G, i, g, by rw [show 25 = 10 + 15 from rfl, pow_add, h15, mul_one], h⟩

/-! ### Find the order -/

/-- Drill `…come-back/orders-from-a-few-powers`. In every group each of the four descriptions holds exactly
for the elements of order `30`, `9`, `8` and `2`. Such elements exist. Every divisor of `30` except `30`
divides `15`, `10` or `6`. -/
theorem orders_from_a_few_powers :
    (∀ (G : Type*) [Group G] (g : G),
      ((g ^ 30 = 1 ∧ g ^ 15 ≠ 1 ∧ g ^ 10 ≠ 1 ∧ g ^ 6 ≠ 1) ↔ orderOf g = 30) ∧
      ((g ^ 9 = 1 ∧ g ^ 6 ≠ 1) ↔ orderOf g = 9) ∧
      ((g ^ 8 = 1 ∧ g ^ 4 ≠ 1) ↔ orderOf g = 8) ∧
      ((g ^ 14 = 1 ∧ g ^ 20 = 1 ∧ g ≠ 1) ↔ orderOf g = 2)) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n) ∧
    (∀ d : ℕ, d ∣ 30 → d ≠ 30 → d ∣ 15 ∨ d ∣ 10 ∨ d ∣ 6) := by
  refine ⟨fun G _ g => ?_, exists_order, fun d hd h => ?_⟩
  · rw [ne_eq g 1, ← orderOf_eq_one_iff (x := g)]
    simp only [ne_eq, ← orderOf_dvd_iff_pow_eq_one]
    generalize orderOf g = n
    refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · have hle := Nat.le_of_dvd (by norm_num) h.1
      interval_cases n <;> omega
    · rintro rfl; decide
    · have hle := Nat.le_of_dvd (by norm_num) h.1
      interval_cases n <;> omega
    · rintro rfl; decide
    · have hle := Nat.le_of_dvd (by norm_num) h.1
      interval_cases n <;> omega
    · rintro rfl; decide
    · have hle := Nat.le_of_dvd (by norm_num) h.1
      interval_cases n <;> omega
    · rintro rfl; decide
  · have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> omega

/-! ### How many come back? -/

/-- Drill `…come-back/count-finite-orders`. The integers have one element of finite order, `0`; the
rational numbers except `0` have two, `1` and `-1`; the pairs of an integer and a residue modulo `3` have
three, those with first entry `0`; and all nine residues modulo `9` have finite order, as every element of
a finite group has. If `x ^ k = 1` for a rational number `x` and some `k ≥ 1`, then `|x| = 1`. -/
theorem count_finite_orders :
    ({x : ℤ | IsOfFinAddOrder x}.ncard = 1 ∧ {x : ℚˣ | IsOfFinOrder x}.ncard = 2 ∧
      {p : ℤ × ZMod 3 | IsOfFinAddOrder p}.ncard = 3 ∧ {x : ZMod 9 | IsOfFinAddOrder x}.ncard = 9) ∧
    ({x : ℤ | IsOfFinAddOrder x} = {0} ∧ {x : ℚˣ | IsOfFinOrder x} = {1, -1} ∧
      (∀ (x : ℤ) (y : ZMod 3), IsOfFinAddOrder (x, y) ↔ x = 0)) ∧
    (∀ (x : ℤ) (k : ℕ), 1 ≤ k → k • x = 0 → x = 0) ∧
    (∀ (x : ℚ) (k : ℕ), 1 ≤ k → x ^ k = 1 → |x| = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G), IsOfFinOrder g) := by
  have int : ∀ (x : ℤ) (k : ℕ), 1 ≤ k → k • x = 0 → x = 0 := by
    intro x k hk h
    exact (smul_eq_zero.1 h).resolve_left (Nat.ne_of_gt hk)
  have rat : ∀ (x : ℚ) (k : ℕ), 1 ≤ k → x ^ k = 1 → |x| = 1 := by
    intro x k hk h
    have hk0 : k ≠ 0 := by omega
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg x) hk0).1 (by rw [← abs_pow, h, abs_one])
  have s1 : {x : ℤ | IsOfFinAddOrder x} = {0} := by
    ext x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
      exact int x k hk e
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact IsOfFinAddOrder.zero
  have s2 : {x : ℚˣ | IsOfFinOrder x} = {1, -1} := by
    ext x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      have e' : (x : ℚ) ^ k = 1 := by rw [← Units.val_pow_eq_pow_val, e, Units.val_one]
      rcases (abs_eq zero_le_one).1 (rat x k hk e') with h1 | h1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext h1)
    · refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
      rcases h with rfl | rfl
      · exact one_pow 2
      · exact neg_one_sq
  have s3 : ∀ (x : ℤ) (y : ZMod 3), IsOfFinAddOrder (x, y) ↔ x = 0 := by
    intro x y
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨k, hk, e⟩
      exact int x k hk (congrArg Prod.fst e)
    · rintro rfl
      refine ⟨3, by norm_num, Prod.ext (smul_zero 3) ?_⟩
      revert y
      decide
  refine ⟨⟨by rw [s1, Set.ncard_singleton], ?_, ?_, ?_⟩, ⟨s1, s2, s3⟩, int, rat,
    fun G _ _ g => isOfFinOrder_of_finite g⟩
  · rw [s2, Set.ncard_pair]
    intro h
    have := congrArg Units.val h
    norm_num at this
  · have : {p : ℤ × ZMod 3 | IsOfFinAddOrder p} = (fun y : ZMod 3 => ((0 : ℤ), y)) '' Set.univ := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, s3, Set.image_univ, Set.mem_range, Prod.mk.injEq]
      exact ⟨fun h => ⟨y, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
    rw [this, Set.ncard_image_of_injective _ (fun a b h => congrArg Prod.snd h), Set.ncard_univ,
      Nat.card_zmod]
  · have : {x : ZMod 9 | IsOfFinAddOrder x} = Set.univ :=
      Set.eq_univ_of_forall fun x => isOfFinAddOrder_of_finite x
    rw [this, Set.ncard_univ, Nat.card_zmod]

/-! ### Powers of a power -/

/-- If `g` has the finite order `n`, then `g ^ k` has the order `n / gcd (n, k)`, in any group. -/
theorem order_zpow {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n) (h : orderOf g = n) (k : ℤ) :
    orderOf (g ^ k) = n / Int.gcd n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zpow_zero, orderOf_one, Int.gcd_zero_right, Int.natAbs_natCast, Nat.div_self hn]
  · rw [orderOf_zpow' g hk, h]
    rfl

/-- Drill `…come-back/orders-of-four-powers`. If `g` has order `30`, then `g ^ 12`, `g ^ (-9)`, `g ^ 25`
and `g ^ 7` have the orders `5`, `10`, `6` and `30`, and `g ^ k` has the order `30 / gcd (30, k)` for every
integer `k`. The four greatest common divisors are `6`, `3`, `5` and `1`. In every group `g ^ (-9)` is the
inverse of `g ^ 9`, and an element and its inverse have the same order. -/
theorem orders_of_four_powers :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 30 →
      (orderOf (g ^ (12 : ℤ)) = 5 ∧ orderOf (g ^ (-9 : ℤ)) = 10 ∧ orderOf (g ^ (25 : ℤ)) = 6 ∧
        orderOf (g ^ (7 : ℤ)) = 30) ∧
      ∀ k : ℤ, orderOf (g ^ k) = 30 / Int.gcd 30 k) ∧
    (Int.gcd 30 12 = 6 ∧ Int.gcd 30 (-9) = 3 ∧ Int.gcd 30 25 = 5 ∧ Int.gcd 30 7 = 1) ∧
    (∀ (G : Type*) [Group G] (g : G), g ^ (-9 : ℤ) = (g ^ (9 : ℤ))⁻¹ ∧ orderOf g⁻¹ = orderOf g) := by
  refine ⟨fun G _ g h => ?_, by decide, fun G _ g => ⟨zpow_neg g 9, orderOf_inv g⟩⟩
  have key : ∀ k : ℤ, orderOf (g ^ k) = 30 / Int.gcd 30 k := order_zpow (by norm_num) h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, key⟩ <;> rw [key] <;> decide

/-- The set of all powers of `x`, with all integers as exponents. -/
def powers {G : Type*} [Group G] (x : G) : Set G := {y | ∃ k : ℤ, y = x ^ k}

/-- An element has as many powers as its order says, if the order is finite. -/
theorem card_powers {G : Type*} [Group G] (x : G) : (powers x).ncard = orderOf x := by
  have : powers x = (Subgroup.zpowers x : Set G) := by
    ext y
    exact exists_congr fun k => eq_comm
  rw [this, ← Nat.card_zpowers]
  rfl

/-- The powers of `g ^ k` are the powers of `g ^ d`, where `d` is the greatest common divisor of the order
and `k`. -/
theorem powers_gcd {G : Type*} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) (k : ℤ) :
    powers (g ^ k) = powers (g ^ (Int.gcd n k : ℤ)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := Int.gcd_dvd_right (n : ℤ) k
    exact ⟨c * i, by rw [← zpow_mul, ← zpow_mul, ← mul_assoc, ← hc]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Int.gcdB n k * i, ?_⟩
    rw [← zpow_mul, ← zpow_mul, equal_powers h, Int.gcd_eq_gcd_ab]
    exact ⟨Int.gcdA n k * i, by ring⟩

/-- Drill `…come-back/the-same-set-of-powers`. If `g` has order `20`, then `g ^ 2`, `g ^ 14` and `g ^ (-2)`
have the same set of powers as `g ^ 6`, and `g ^ 8` and `g ^ 15` have not. For every integer `k` the sets
for `g ^ k` and `g ^ 6` are equal exactly when `gcd (20, k) = 2`. The elements `g ^ 8`, `g ^ 15` and
`g ^ 6` have `5`, `4` and `10` powers. -/
theorem the_same_set_of_powers :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 20 →
      (powers (g ^ (2 : ℤ)) = powers (g ^ (6 : ℤ)) ∧ powers (g ^ (8 : ℤ)) ≠ powers (g ^ (6 : ℤ)) ∧
        powers (g ^ (14 : ℤ)) = powers (g ^ (6 : ℤ)) ∧ powers (g ^ (15 : ℤ)) ≠ powers (g ^ (6 : ℤ)) ∧
        powers (g ^ (-2 : ℤ)) = powers (g ^ (6 : ℤ))) ∧
      (∀ k : ℤ, powers (g ^ k) = powers (g ^ (6 : ℤ)) ↔ Int.gcd 20 k = 2) ∧
      (powers (g ^ (8 : ℤ))).ncard = 5 ∧ (powers (g ^ (15 : ℤ))).ncard = 4 ∧
      (powers (g ^ (6 : ℤ))).ncard = 10) ∧
    (Int.gcd 20 6 = 2 ∧ Int.gcd 20 2 = 2 ∧ Int.gcd 20 14 = 2 ∧ Int.gcd 20 (-2) = 2 ∧
      Int.gcd 20 8 = 4 ∧ Int.gcd 20 15 = 5) := by
  refine ⟨fun G _ g h => ?_, by decide⟩
  have card : ∀ k : ℤ, (powers (g ^ k)).ncard = 20 / Int.gcd 20 k := by
    intro k
    rw [card_powers]
    exact order_zpow (by norm_num) h k
  have key : ∀ k : ℤ, powers (g ^ k) = powers (g ^ (6 : ℤ)) ↔ Int.gcd 20 k = 2 := by
    intro k
    constructor
    · intro e
      have e' := card k
      rw [e, card 6, show 20 / Int.gcd 20 6 = 10 from by decide] at e'
      have hd : Int.gcd 20 k ∣ 20 := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left 20 k)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize Int.gcd 20 k = d at e' hle
      interval_cases d <;> omega
    · intro e
      have h6 := powers_gcd h 6
      have hk := powers_gcd h k
      rw [show Int.gcd ((20 : ℕ) : ℤ) k = 2 from e] at hk
      rw [show Int.gcd ((20 : ℕ) : ℤ) 6 = 2 from by decide] at h6
      rw [hk, h6]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, key, ?_, ?_, ?_⟩
  all_goals first | rw [card]; decide | rw [ne_eq, key]; decide | rw [key]; decide

/-! ### Solutions among the powers -/

/-- The powers `x` of `g` with `x ^ m = e`. -/
def solutions {G : Type*} [Group G] (g : G) (m : ℤ) : Set G := {x | x ∈ powers g ∧ x ^ m = 1}

/-- If `g` has the finite order `n`, exactly `gcd (m, n)` powers `x` of `g` satisfy `x ^ m = e`. -/
theorem card_solutions {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n) (h : orderOf g = n)
    (m : ℤ) : (solutions g m).ncard = Int.gcd m n := by
  have hd : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_right m (by omega)
  obtain ⟨m', hm⟩ := Int.gcd_dvd_left m (n : ℤ)
  obtain ⟨q, hq⟩ : Int.gcd m n ∣ n := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right m n)
  have cop : IsCoprime (q : ℤ) m' := by
    refine ⟨Int.gcdB m n, Int.gcdA m n, ?_⟩
    have b := Int.gcd_eq_gcd_ab m n
    have hq' : (n : ℤ) = Int.gcd m n * q := by exact_mod_cast hq
    refine mul_left_cancel₀ (show (Int.gcd m n : ℤ) ≠ 0 by omega) ?_
    linear_combination (-1 : ℤ) * b - Int.gcdA m n * hm - Int.gcdB m n * hq'
  have set : solutions g m = powers (g ^ (q : ℤ)) := by
    ext x
    constructor
    · rintro ⟨⟨j, rfl⟩, e⟩
      rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h] at e
      have : (q : ℤ) ∣ j := by
        refine cop.dvd_of_dvd_mul_right ?_
        refine Int.dvd_of_mul_dvd_mul_left (a := (Int.gcd m n : ℤ)) (by omega) ?_
        have hq' : (n : ℤ) = Int.gcd m n * q := by exact_mod_cast hq
        rw [← hq', show (Int.gcd m n : ℤ) * (j * m') = j * (Int.gcd m n * m') by ring, ← hm]
        exact e
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, zpow_mul g q c⟩
    · rintro ⟨c, rfl⟩
      refine ⟨⟨q * c, (zpow_mul g q c).symm⟩, ?_⟩
      rw [← zpow_mul, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h]
      have hq' : (n : ℤ) = Int.gcd m n * q := by exact_mod_cast hq
      exact ⟨c * m', by linear_combination (q : ℤ) * c * hm - c * m' * hq'⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [set, card_powers, zpow_natCast, orderOf_pow_of_dvd hq0.ne' (h ▸ Dvd.intro_left _ hq.symm), h]
  exact Nat.div_eq_of_eq_mul_left hq0 hq

/-- Drill `…come-back/count-the-solutions`. If `g` has order `18`, then `6`, `1`, `9` and `18` powers `x` of
`g` satisfy `x ^ 12 = e`, `x ^ 5 = e`, `x ^ (-9) = e` and `x ^ 36 = e`. For every integer `m` the number of
solutions of `x ^ m = e` is `gcd (m, 18)`. The solutions for `12` are the six powers listed, the only one
for `5` is `e`, and for `36` every power of `g` is one. -/
theorem count_the_solutions :
    ∀ (G : Type*) [Group G] (g : G), orderOf g = 18 →
      ((solutions g 12).ncard = 6 ∧ (solutions g 5).ncard = 1 ∧ (solutions g (-9)).ncard = 9 ∧
        (solutions g 36).ncard = 18) ∧
      (∀ m : ℤ, (solutions g m).ncard = Int.gcd m 18) ∧
      solutions g 12 = {1, g ^ 3, g ^ 6, g ^ 9, g ^ 12, g ^ 15} ∧
      solutions g 5 = {1} ∧ solutions g 36 = powers g := by
  intro G _ g h
  have key : ∀ m : ℤ, (solutions g m).ncard = Int.gcd m 18 := card_solutions (by norm_num) h
  have mem : ∀ j m : ℤ, g ^ j ∈ solutions g m ↔ (18 : ℤ) ∣ j * m := by
    intro j m
    refine ⟨fun e => ?_, fun e => ⟨⟨j, rfl⟩, ?_⟩⟩
    · have := e.2
      rwa [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h] at this
    · rwa [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, key, ?_, ?_, ?_⟩
  · rw [key]; decide
  · rw [key]; decide
  · rw [key]; decide
  · rw [key]; decide
  · have cast : ({1, g ^ 3, g ^ 6, g ^ 9, g ^ 12, g ^ 15} : Set G) =
        {g ^ (0 : ℤ), g ^ (3 : ℤ), g ^ (6 : ℤ), g ^ (9 : ℤ), g ^ (12 : ℤ), g ^ (15 : ℤ)} := by
      rw [zpow_zero]
      norm_cast
    rw [cast]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, e⟩
      have := (mem j 12).1 ⟨⟨j, rfl⟩, e⟩
      simp only [equal_powers h]
      omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [mem] <;> decide
  · ext x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, e⟩
      have := (mem j 5).1 ⟨⟨j, rfl⟩, e⟩
      rw [← zpow_zero g, equal_powers h]
      omega
    · rintro rfl
      exact ⟨⟨0, (zpow_zero g).symm⟩, one_zpow 5⟩
  · ext x
    refine ⟨fun e => e.1, ?_⟩
    rintro ⟨j, rfl⟩
    rw [mem]
    omega

/-! ### One exponent for all -/

/-- Drill `…come-back/least-exponent-for-all`. The least `n ≥ 1` that works for every element is `10` for
the residues modulo `10`, `12` for the pairs of a residue modulo `4` and a residue modulo `6`, and `2` for
the residues `1, 3, 5, 7` modulo `8` under multiplication, which are the residues with an inverse. The rest
is the explanation: `1` has order `10` modulo `10`; `n(1, 0)` is zero exactly if `4` divides `n`, and
`n(0, 1)` exactly if `6` does; the least common multiple of `4` and `6` is `12`; and modulo `8` the squares
of `1, 3, 5, 7` are `1`. -/
theorem least_exponent_for_all :
    (IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x : ZMod 10, n • x = 0} 10 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ p : ZMod 4 × ZMod 6, n • p = 0} 12 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x ∈ ({1, 3, 5, 7} : Set (ZMod 8)), x ^ n = 1} 2) ∧
    (∀ x : ZMod 8, x ∈ ({1, 3, 5, 7} : Set (ZMod 8)) ↔ ∃ y, x * y = 1) ∧
    addOrderOf (1 : ZMod 10) = 10 ∧
    (∀ n : ℕ, (n • ((1, 0) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ n) ∧
      (n • ((0, 1) : ZMod 4 × ZMod 6) = 0 ↔ 6 ∣ n)) ∧
    Nat.lcm 4 6 = 12 ∧
    ((1 : ZMod 8) ^ 2 = 1 ∧ (3 : ZMod 8) ^ 2 = 9 ∧ (5 : ZMod 8) ^ 2 = 25 ∧ (7 : ZMod 8) ^ 2 = 49 ∧
      (9 : ZMod 8) = 1 ∧ (25 : ZMod 8) = 1 ∧ (49 : ZMod 8) = 1) := by
  have pair : ∀ n : ℕ, (n • ((1, 0) : ZMod 4 × ZMod 6) = 0 ↔ 4 ∣ n) ∧
      (n • ((0, 1) : ZMod 4 × ZMod 6) = 0 ↔ 6 ∣ n) := by
    intro n
    simp [Prod.ext_iff, ZMod.natCast_eq_zero_iff]
  refine ⟨⟨⟨⟨by norm_num, by decide⟩, ?_⟩, ⟨⟨by norm_num, by decide⟩, ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩⟩, ?_,
    ZMod.addOrderOf_one 10, pair, by decide, by decide⟩
  · rintro n ⟨hn, h⟩
    have := addOrderOf_dvd_of_nsmul_eq_zero (h 1)
    rw [ZMod.addOrderOf_one] at this
    exact Nat.le_of_dvd hn this
  · rintro n ⟨hn, h⟩
    have h4 := (pair n).1.1 (h _)
    have h6 := (pair n).2.1 (h _)
    omega
  · rintro x (rfl | rfl | rfl | rfl) <;> decide
  · rintro n ⟨hn, h⟩
    by_contra hlt
    obtain rfl : n = 1 := by omega
    have := h 3 (by simp)
    revert this
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

end Arche.Drills.Items.ComeBack
