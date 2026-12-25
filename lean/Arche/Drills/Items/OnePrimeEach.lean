import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! Certificates for the fixed drills of
`dev.grp.foundations.primary-factorisation-of-element.one-prime-each`. The identity `e` is `1`. `orderOf g`
is the order of `g`, and it is `0` if the order is infinite. In a product of permutations the right factor
acts first. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OnePrimeEach

/-! ### Tools -/

/-- For every `n` there is a group with an element of order `n`: the residue `1` modulo `n` under addition.
So the elements that the drills speak of exist. -/
theorem exists_order (n : ℕ) : ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n :=
  ⟨Multiplicative (ZMod n), inferInstance, Multiplicative.ofAdd 1, by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩

/-- If `g` has the finite order `n`, the order of `g ^ i` depends only on the remainder of `i` modulo `n`. -/
theorem order_pow {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n) (h : orderOf g = n) (i : ℕ) :
    orderOf (g ^ i) = n / Nat.gcd (i % n) n := by
  rw [← Nat.gcd_rec]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [pow_zero, orderOf_one, Nat.gcd_zero_right, Nat.div_self hn]
  · rw [orderOf_pow' g hi, h]

/-- `g = g ^ s` exactly when `s` and `1` have the same remainder modulo the order of `g`. -/
theorem eq_pow {G : Type*} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) (s : ℕ) :
    g = g ^ s ↔ 1 % n = s % n := by
  have := pow_eq_pow_iff_modEq (x := g) (n := 1) (m := s)
  rwa [pow_one, h] at this

/-! ### Find two pieces -/

/-- Drill `…one-prime-each/exponents-of-two-pieces`. In every group, if `g` has order `20`, then among the
positive exponents less than `20` only `i = 5`, `j = 16` give `g = g ^ i * g ^ j` with factors of orders `4`
and `5`. If `g` has order `21`, only `i = 7`, `j = 15` give factors of orders `3` and `7`. The second half of
each part is the explanation, for all exponents `i, j ≥ 0`: which divisibility and which remainder decide
this. Elements of these orders exist. -/
theorem exponents_of_two_pieces :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 20 →
      (∀ i j : ℕ, 0 < i → i < 20 → 0 < j → j < 20 →
        ((g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 5) ↔ i = 5 ∧ j = 16)) ∧
      (∀ i j : ℕ, (g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 5) ↔
        (5 ∣ i ∧ i % 4 = 1) ∧ (4 ∣ j ∧ j % 5 = 1))) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 21 →
      (∀ i j : ℕ, 0 < i → i < 21 → 0 < j → j < 21 →
        ((g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 3 ∧ orderOf (g ^ j) = 7) ↔ i = 7 ∧ j = 15)) ∧
      (∀ i j : ℕ, (g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 3 ∧ orderOf (g ^ j) = 7) ↔
        (7 ∣ i ∧ i % 3 = 1) ∧ (3 ∣ j ∧ j % 7 = 1))) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n) ∧
    (7 = 2 * 3 + 1 ∧ 15 = 2 * 7 + 1 ∧ 5 + 16 = 20 + 1 ∧ 7 + 15 = 21 + 1) := by
  refine ⟨fun G _ g h => ?_, fun G _ g h => ?_, exists_order, by norm_num⟩
  · have key : ∀ i j : ℕ, (g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 5) ↔
        (5 ∣ i ∧ i % 4 = 1) ∧ (4 ∣ j ∧ j % 5 = 1) := by
      intro i j
      have a : ∀ r < 20, (20 / Nat.gcd r 20 = 4 ↔ r % 5 = 0 ∧ r % 2 = 1) ∧
          (20 / Nat.gcd r 20 = 5 ↔ r % 4 = 0 ∧ r % 5 ≠ 0) := by decide
      rw [← pow_add, eq_pow h, order_pow (by norm_num) h, order_pow (by norm_num) h,
        (a _ (Nat.mod_lt i (by norm_num))).1, (a _ (Nat.mod_lt j (by norm_num))).2]
      omega
    refine ⟨fun i j _ _ _ _ => ?_, key⟩
    rw [key]
    omega
  · have key : ∀ i j : ℕ, (g = g ^ i * g ^ j ∧ orderOf (g ^ i) = 3 ∧ orderOf (g ^ j) = 7) ↔
        (7 ∣ i ∧ i % 3 = 1) ∧ (3 ∣ j ∧ j % 7 = 1) := by
      intro i j
      have a : ∀ r < 21, (21 / Nat.gcd r 21 = 3 ↔ r % 7 = 0 ∧ r % 3 ≠ 0) ∧
          (21 / Nat.gcd r 21 = 7 ↔ r % 3 = 0 ∧ r % 7 ≠ 0) := by decide
      rw [← pow_add, eq_pow h, order_pow (by norm_num) h, order_pow (by norm_num) h,
        (a _ (Nat.mod_lt i (by norm_num))).1, (a _ (Nat.mod_lt j (by norm_num))).2]
      omega
    refine ⟨fun i j _ _ _ _ => ?_, key⟩
    rw [key]
    omega

/-! ### One number from two remainders -/

/-- Drill `…one-prime-each/number-from-remainders`. Among the numbers from `0` to `34` only `21`, `15` and
`17` leave the remainders `1, 0`, then `0, 1`, then `2, 3` on division by `5` and by `7`. For every pair of
remainders there is exactly one such number, and it is the remainder of `21r + 15s` modulo `35`. The rest are
the reasons given: an integer divisible by `5` and by `7` is divisible by `35`, and the computations. -/
theorem number_from_remainders :
    (∀ n : ℕ, n ≤ 34 → ((n % 5 = 1 ∧ n % 7 = 0) ↔ n = 21) ∧ ((n % 5 = 0 ∧ n % 7 = 1) ↔ n = 15) ∧
      ((n % 5 = 2 ∧ n % 7 = 3) ↔ n = 17)) ∧
    (∀ r s : ℕ, r < 5 → s < 7 → ∀ n : ℕ, n ≤ 34 →
      ((n % 5 = r ∧ n % 7 = s) ↔ n = (r * 21 + s * 15) % 35)) ∧
    (∀ a b : ℤ, 5 ∣ a - b → 7 ∣ a - b → 35 ∣ a - b) ∧
    (21 = 4 * 5 + 1 ∧ 7 ∣ 21 ∧ 15 = 2 * 7 + 1 ∧ 5 ∣ 15 ∧ 2 * 21 + 3 * 15 = 87 ∧
      87 % 5 = 2 ∧ 87 % 7 = 3 ∧ 87 - 2 * 35 = 17) := by
  refine ⟨fun n hn => ?_, fun r s hr hs n hn => ?_, fun a b h5 h7 => ?_, by norm_num⟩
  · refine ⟨?_, ?_, ?_⟩ <;> omega
  · omega
  · omega

/-! ### Which elements can be cut? -/

/-- `g` is a product of two elements that commute and that both have a smaller order than `g`. An infinite
order is not smaller, so both orders are finite. -/
def Cut {G : Type*} [Group G] (g : G) : Prop :=
  ∃ x y : G, g = x * y ∧ x * y = y * x ∧ (IsOfFinOrder x ∧ orderOf x < orderOf g) ∧
    (IsOfFinOrder y ∧ orderOf y < orderOf g)

/-- If `g` has order `mn` and `m`, `n` are coprime, there are commuting pieces of orders `m` and `n`. -/
theorem coprime_pieces {G : Type*} [Group G] {g : G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (co : m.Coprime n) (h : orderOf g = m * n) :
    ∃ x y : G, g = x * y ∧ x * y = y * x ∧ orderOf x = m ∧ orderOf y = n := by
  have b : (m : ℤ) * m.gcdA n + n * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, co.gcd_eq_one, Nat.cast_one]
  have hc : Commute (g ^ (n * m.gcdB n : ℤ)) (g ^ (m * m.gcdA n : ℤ)) := (Commute.refl g).zpow_zpow _ _
  have e : g = g ^ (n * m.gcdB n : ℤ) * g ^ (m * m.gcdA n : ℤ) := by
    rw [← zpow_add, add_comm, b, zpow_one]
  have one : g ^ ((m : ℤ) * n) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, h, Nat.cast_mul]
  have dx : orderOf (g ^ (n * m.gcdB n : ℤ)) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul,
      show (n * m.gcdB n * m : ℤ) = m * n * m.gcdB n by ring, zpow_mul, one, one_zpow]
  have dy : orderOf (g ^ (m * m.gcdA n : ℤ)) ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul,
      show (m * m.gcdA n * n : ℤ) = m * n * m.gcdA n by ring, zpow_mul, one, one_zpow]
  have o := hc.orderOf_mul_eq_mul_orderOf_of_coprime ((co.coprime_dvd_left dx).coprime_dvd_right dy)
  rw [← e, h] at o
  have lx := Nat.le_of_dvd hm dx
  have ly := Nat.le_of_dvd hn dy
  refine ⟨_, _, e, hc, ?_, ?_⟩ <;> nlinarith

/-- If a power of a prime divides the least common multiple of `a` and `b`, it divides `a` or `b`. -/
theorem prime_power_dvd_lcm {p k a b : ℕ} (hp : p.Prime) (h : p ^ k ∣ Nat.lcm a b) :
    p ^ k ∣ a ∨ p ^ k ∣ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl (dvd_zero _)
  rcases eq_or_ne b 0 with rfl | hb
  · exact Or.inr (dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Finsupp.sup_apply, le_sup_iff] at h
  rwa [hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb]

/-- An element of order `mn` with `m, n > 1` coprime has commuting pieces of orders `m` and `n`, and so it
can be cut. -/
theorem cut_coprime {G : Type*} [Group G] (g : G) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (co : Nat.gcd m n = 1) (h : orderOf g = m * n) :
    (∃ x y : G, g = x * y ∧ x * y = y * x ∧ orderOf x = m ∧ orderOf y = n) ∧ Cut g := by
  obtain ⟨x, y, e, c, hx, hy⟩ := coprime_pieces (by omega) (by omega) co h
  refine ⟨⟨x, y, e, c, hx, hy⟩, x, y, e, c, ⟨orderOf_pos_iff.1 (by omega), ?_⟩,
    orderOf_pos_iff.1 (by omega), ?_⟩ <;> rw [h] <;> nlinarith

/-- An element whose order is a power of a prime cannot be cut. -/
theorem not_cut_prime_power {G : Type*} [Group G] (g : G) (p k : ℕ) (hp : p.Prime)
    (h : orderOf g = p ^ k) : ¬ Cut g := by
  rintro ⟨x, y, e, c, ⟨fx, lx⟩, fy, ly⟩
  have d := Commute.orderOf_mul_dvd_lcm (show Commute x y from c)
  rw [← e, h] at d
  rw [h] at lx ly
  rcases prime_power_dvd_lcm hp d with d | d
  · exact absurd (Nat.le_of_dvd fx.orderOf_pos d) (by omega)
  · exact absurd (Nat.le_of_dvd fy.orderOf_pos d) (by omega)

/-- Drill `…one-prime-each/product-of-smaller-orders`. In every group each element of order `6`, `12` or `45`
is a product of two commuting elements of smaller order, and no element of order `8` or `27` is. The rest is
the explanation: an element of order `mn` with `m, n > 1` coprime has commuting pieces of orders `m` and `n`;
an element whose order is a power of a prime can never be cut, because that power divides the least common
multiple of the two orders, and so one of them. Elements of all these orders exist. -/
theorem product_of_smaller_orders :
    (∀ (G : Type*) [Group G] (g : G),
      (orderOf g = 6 → Cut g) ∧ (orderOf g = 8 → ¬ Cut g) ∧ (orderOf g = 12 → Cut g) ∧
      (orderOf g = 27 → ¬ Cut g) ∧ (orderOf g = 45 → Cut g)) ∧
    (∀ (G : Type*) [Group G] (g : G) (m n : ℕ), 1 < m → 1 < n → Nat.gcd m n = 1 → orderOf g = m * n →
      (∃ x y : G, g = x * y ∧ x * y = y * x ∧ orderOf x = m ∧ orderOf y = n) ∧ Cut g) ∧
    (∀ (G : Type*) [Group G] (g : G) (p k : ℕ), p.Prime → orderOf g = p ^ k → ¬ Cut g) ∧
    (∀ (G : Type*) [Group G] (x y : G), x * y = y * x →
      orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y)) ∧
    (∀ p k a b : ℕ, p.Prime → p ^ k ∣ Nat.lcm a b → p ^ k ∣ a ∨ p ^ k ∣ b) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n) := by
  exact ⟨fun G _ g => ⟨fun h => (cut_coprime g 2 3 (by norm_num) (by norm_num) (by norm_num) h).2,
      fun h => not_cut_prime_power g 2 3 Nat.prime_two h,
      fun h => (cut_coprime g 4 3 (by norm_num) (by norm_num) (by norm_num) h).2,
      fun h => not_cut_prime_power g 3 3 Nat.prime_three h,
      fun h => (cut_coprime g 9 5 (by norm_num) (by norm_num) (by norm_num) h).2⟩,
    fun G _ g => cut_coprime g, fun G _ g => not_cut_prime_power g,
    fun G _ x y c => Commute.orderOf_mul_dvd_lcm c, fun p k a b => prime_power_dvd_lcm, exists_order⟩

/-! ### Three pieces -/

/-- Which powers of an element of order `60` have the orders `4`, `3` and `5`. -/
theorem orders_in_sixty {G : Type*} [Group G] {g : G} (h : orderOf g = 60) (i : ℕ) :
    (orderOf (g ^ i) = 4 ↔ i % 15 = 0 ∧ i % 2 = 1) ∧ (orderOf (g ^ i) = 3 ↔ i % 20 = 0 ∧ i % 3 ≠ 0) ∧
      (orderOf (g ^ i) = 5 ↔ i % 12 = 0 ∧ i % 5 ≠ 0) := by
  have a : ∀ r < 60, (60 / Nat.gcd r 60 = 4 ↔ r % 15 = 0 ∧ r % 2 = 1) ∧
      (60 / Nat.gcd r 60 = 3 ↔ r % 20 = 0 ∧ r % 3 ≠ 0) ∧
      (60 / Nat.gcd r 60 = 5 ↔ r % 12 = 0 ∧ r % 5 ≠ 0) := by decide
  have b := a (i % 60) (Nat.mod_lt i (by norm_num))
  rw [← order_pow (by norm_num) h] at b
  have m : ∀ d, d ∣ 60 → i % 60 % d = i % d := fun d hd => Nat.mod_mod_of_dvd i hd
  rwa [m 15 (by norm_num), m 2 (by norm_num), m 20 (by norm_num), m 3 (by norm_num),
    m 12 (by norm_num), m 5 (by norm_num)] at b

/-- For `g` of order `60`: the exponents `i, j, k ≥ 0` that give the three pieces. -/
theorem three_exponents {G : Type*} [Group G] {g : G} (h : orderOf g = 60) (i j k : ℕ) :
    (g = g ^ i * g ^ j * g ^ k ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 3 ∧ orderOf (g ^ k) = 5) ↔
      (15 ∣ i ∧ i % 4 = 1) ∧ (20 ∣ j ∧ j % 3 = 1) ∧ (12 ∣ k ∧ k % 5 = 1) := by
  rw [← pow_add, ← pow_add, eq_pow h, (orders_in_sixty h i).1, (orders_in_sixty h j).2.1,
    (orders_in_sixty h k).2.2]
  have s : ∀ x : ℕ, 1 % 60 = x % 60 ↔ x % 4 = 1 ∧ x % 3 = 1 ∧ x % 5 = 1 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · rintro ⟨h4, h3, h5⟩
      omega
  rw [s]
  constructor
  · rintro ⟨⟨s4, s3, s5⟩, ⟨i1, -⟩, ⟨j1, -⟩, k1, -⟩
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero i1
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero j1
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero k1
    clear i1 j1 k1 s
    exact ⟨⟨⟨a, rfl⟩, by clear s3 s5; omega⟩, ⟨⟨b, rfl⟩, by clear s4 s5; omega⟩, ⟨c, rfl⟩,
      by clear s4 s3; omega⟩
  · rintro ⟨⟨⟨a, rfl⟩, i2⟩, ⟨⟨b, rfl⟩, j2⟩, ⟨c, rfl⟩, k2⟩
    clear s
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- Drill `…one-prime-each/pieces-of-order-sixty`. In every group, if `g` has order `60`, then among the
positive exponents less than `60` only `i = 45`, `j = 40`, `k = 36` give `g = g ^ i * g ^ j * g ^ k` with
factors of orders `4`, `3` and `5`. The next part is the explanation, for all exponents `i, j, k ≥ 0`: which
divisibility and which remainder decide this. Elements of order `60` exist. -/
theorem pieces_of_order_sixty :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 60 →
      (∀ i j k : ℕ, 0 < i → i < 60 → 0 < j → j < 60 → 0 < k → k < 60 →
        ((g = g ^ i * g ^ j * g ^ k ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 3 ∧ orderOf (g ^ k) = 5) ↔
          i = 45 ∧ j = 40 ∧ k = 36)) ∧
      (∀ i j k : ℕ,
        (g = g ^ i * g ^ j * g ^ k ∧ orderOf (g ^ i) = 4 ∧ orderOf (g ^ j) = 3 ∧ orderOf (g ^ k) = 5) ↔
          (15 ∣ i ∧ i % 4 = 1) ∧ (20 ∣ j ∧ j % 3 = 1) ∧ (12 ∣ k ∧ k % 5 = 1))) ∧
    (∃ (G : Type) (_ : Group G) (g : G), orderOf g = 60) ∧
    (45 = 11 * 4 + 1 ∧ 40 = 13 * 3 + 1 ∧ 36 = 7 * 5 + 1 ∧ 45 + 40 + 36 = 121 ∧ 121 = 2 * 60 + 1) := by
  refine ⟨fun G _ g h => ?_, exists_order 60, by norm_num⟩
  have key := three_exponents h
  refine ⟨fun i j k _ _ _ _ _ _ => ?_, key⟩
  rw [key]
  refine and_congr ?_ (and_congr ?_ ?_) <;> omega

/-! ### Ask the pieces -/

/-- If `x` and `y` commute and have orders `2` and `3`, then `(xy)³ = x` and `(xy)⁴ = y`. -/
theorem pieces_of_six {G : Type*} [Group G] {x y : G} (h : x * y = y * x) (hx : orderOf x = 2)
    (hy : orderOf y = 3) : (x * y) ^ 3 = x ∧ (x * y) ^ 4 = y := by
  have hc : Commute x y := h
  have x2 : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
  have y3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  constructor
  · rw [hc.mul_pow, y3, mul_one, pow_succ, x2, one_mul]
  · rw [hc.mul_pow, show 4 = 2 * 2 from rfl, pow_mul x, x2, one_pow, one_mul, show 2 * 2 = 3 + 1 from rfl,
      pow_succ, y3, one_mul]

/-- Drill `…one-prime-each/element-of-order-six`. In every group, if `g = xy = yx`, where `x` has order `2`
and `y` has order `3`, then `x = g³` is a power of `g`, `g² = y²` and `xy⁻¹ = g⁻¹`, but `g³` is not `e`. From
`g = x'y'` with `x'` of order `2` and `y'` of order `3` it does not follow that `x' = x`. The example is that
of the explanation, with the points `0, …, 5` for `1, …, 6`. If `x'` and `y'` also commute, then `x' = x` and
`y' = y`. -/
theorem element_of_order_six :
    (∀ (G : Type*) [Group G] (g x y : G), g = x * y → x * y = y * x → orderOf x = 2 → orderOf y = 3 →
      ((∃ k : ℤ, x = g ^ k) ∧ g ^ 2 = y ^ 2 ∧ g ^ 3 ≠ 1 ∧ x * y⁻¹ = g⁻¹) ∧
      (g ^ 3 = x ^ 3 * y ^ 3 ∧ g ^ 3 = x ∧ g ^ 4 = x ^ 4 * y ^ 4 ∧ g ^ 4 = y ∧ x * y⁻¹ = x⁻¹ * y⁻¹) ∧
      (∀ x' y' : G, g = x' * y' → x' * y' = y' * x' → orderOf x' = 2 → orderOf y' = 3 →
        x' = x ∧ y' = y)) ∧
    (¬ ∀ (G : Type) [Group G] (g x y x' y' : G), g = x * y → x * y = y * x → orderOf x = 2 →
      orderOf y = 3 → g = x' * y' → orderOf x' = 2 → orderOf y' = 3 → x' = x) ∧
    (∀ g x y x' y' : Equiv.Perm (Fin 6), x = c[0, 1] → y = c[3, 4, 5] → g = x * y → x' = c[0, 2] →
      y' = c[0, 1, 2] * c[3, 4, 5] →
      x * y = y * x ∧ orderOf x = 2 ∧ orderOf y = 3 ∧ g = x' * y' ∧ orderOf x' = 2 ∧ orderOf y' = 3 ∧
        x' ≠ x) := by
  have ex : ∀ g x y x' y' : Equiv.Perm (Fin 6), x = c[0, 1] → y = c[3, 4, 5] → g = x * y → x' = c[0, 2] →
      y' = c[0, 1, 2] * c[3, 4, 5] →
      x * y = y * x ∧ orderOf x = 2 ∧ orderOf y = 3 ∧ g = x' * y' ∧ orderOf x' = 2 ∧ orderOf y' = 3 ∧
        x' ≠ x := by
    rintro g x y x' y' rfl rfl rfl rfl rfl
    exact ⟨by decide, orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
      by decide, orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
      by decide⟩
  refine ⟨?_, fun H => ?_, ex⟩
  · rintro G _ g x y rfl h hx hy
    have hc : Commute x y := h
    obtain ⟨p3, p4⟩ := pieces_of_six h hx hy
    have x2 : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
    have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← sq, x2])
    refine ⟨⟨⟨3, ?_⟩, by rw [hc.mul_pow, x2, one_mul], fun e => ?_, ?_⟩,
      ⟨hc.mul_pow 3, p3, hc.mul_pow 4, p4, by rw [xi]⟩, fun x' y' e h' hx' hy' => ?_⟩
    · exact_mod_cast p3.symm
    · rw [p3] at e
      rw [e, orderOf_one] at hx
      omega
    · rw [h, mul_inv_rev, xi]
    · obtain ⟨q3, q4⟩ := pieces_of_six h' hx' hy'
      rw [← e] at q3 q4
      exact ⟨q3.symm.trans p3, q4.symm.trans p4⟩
  · obtain ⟨h, hx, hy, e, hx', hy', ne⟩ := ex _ _ _ _ _ rfl rfl rfl rfl rfl
    exact ne (H _ _ _ _ _ _ rfl h hx hy e hx' hy')

end Arche.Drills.Items.OnePrimeEach
