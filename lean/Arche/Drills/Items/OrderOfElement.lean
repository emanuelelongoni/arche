import Mathlib

/-!
Drills about the order of an element.

Certificates for the drills of `library/drills/grp.foundations.order-of-element.yaml`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.OrderOfElement

/-! ## How long until it is back? -/

/-- The least number of steps of length `a` whose total is a multiple of the round `n`. -/
theorem least_steps (n a : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | 1 ≤ k ∧ n ∣ k * a} (n / Nat.gcd n a) := by
  have hg : 0 < Nat.gcd n a := Nat.gcd_pos_of_pos_left a hn
  have key : ∀ k : ℕ, n ∣ k * a ↔ n / Nat.gcd n a ∣ k := by
    intro k
    obtain ⟨g, n', a', hg', hc, h1, h2⟩ := Nat.exists_coprime' hg
    have hgn : Nat.gcd n a = g := by
      rw [h1, h2, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
    rw [hgn, h1, h2, Nat.mul_div_cancel _ hg', ← mul_assoc,
      Nat.mul_dvd_mul_iff_right hg']
    exact hc.dvd_mul_right
  refine ⟨⟨Nat.div_pos (Nat.gcd_le_left a hn) hg, (key _).2 dvd_rfl⟩, ?_⟩
  rintro k ⟨h1, h2⟩
  exact Nat.le_of_dvd h1 ((key k).1 h2)

/-- The turn of the plane about the origin by `a` degrees. -/
noncomputable def turn (a : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (((a : ℝ) * (Real.pi / 180) : ℝ) * Complex.I) * z

/-- After `k` turns by `a` degrees every point of the disc lies where it was exactly when `360`
divides `k * a`. -/
theorem turn_back (a k : ℕ) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → (turn a)^[k] z = z) ↔ 360 ∣ k * a := by
  have it : ∀ z : ℂ, (turn a)^[k] z
      = Complex.exp (((a : ℝ) * (Real.pi / 180) : ℝ) * Complex.I) ^ k * z := by
    intro z
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, turn, pow_succ]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (∀ z : ℂ, ‖z‖ ≤ 1 → (turn a)^[k] z = z) ↔
      Complex.exp (((a : ℝ) * (Real.pi / 180) : ℝ) * Complex.I) ^ k = 1 := by
    constructor
    · intro h
      have := h 1 (by simp)
      rwa [it, mul_one] at this
    · intro h z _
      rw [it, h, one_mul]
  rw [h1, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h2 : ((k * a : ℕ) : ℂ) = ((n * 360 : ℤ) : ℂ) := by
      have h3 : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi Complex.I_ne_zero
      apply mul_right_cancel₀ h3
      push_cast at hn ⊢
      linear_combination 180 * hn
    have h4 : ((k * a : ℕ) : ℤ) = n * 360 := by exact_mod_cast h2
    have : (360 : ℤ) ∣ ((k * a : ℕ) : ℤ) := ⟨n, by rw [h4, mul_comm]⟩
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    have h2 : (k : ℂ) * a = 360 * n := by exact_mod_cast hn
    refine ⟨n, ?_⟩
    push_cast
    linear_combination (Real.pi : ℂ) / 180 * Complex.I * h2

/-- For a turn by any whole number `a` of degrees, the points of the disc are all back for the first
time after `360 / gcd (360, a)` turns. For `90`, `100` and `84` degrees this is `4`, `18` and `30`,
and the greatest common divisors are those of the explanation. -/
theorem turns_in_degrees :
    (∀ a : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (turn a)^[k] z = z}
      (360 / Nat.gcd 360 a)) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (turn 90)^[k] z = z} 4 ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (turn 100)^[k] z = z} 18 ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (turn 84)^[k] z = z} 30 ∧
    Nat.gcd 360 90 = 90 ∧ Nat.gcd 360 100 = 20 ∧ Nat.gcd 360 84 = 12 := by
  have gen : ∀ a : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (turn a)^[k] z = z}
      (360 / Nat.gcd 360 a) := by
    intro a
    simp only [turn_back]
    exact least_steps 360 a (by norm_num)
  exact ⟨gen, gen 90, gen 100, gen 84, by norm_num, by norm_num, by norm_num⟩

/-- The first time that the chain of `112` links has moved by a multiple of `112` links, in steps of
`42`, is after `8` turns, and so not after `3`, `14` or `112`. This is the order of `42` in `ℤ/112`.
The greatest common divisor is `14`, and the chain has then gone round three times. -/
theorem another_bicycle :
    IsLeast {k : ℕ | 1 ≤ k ∧ 112 ∣ k * 42} 8 ∧
    (∀ m ∈ ({3, 14, 112} : Set ℕ), ¬ IsLeast {k : ℕ | 1 ≤ k ∧ 112 ∣ k * 42} m) ∧
    addOrderOf (42 : ZMod 112) = 8 ∧
    Nat.gcd 112 42 = 14 ∧ 112 / 14 = 8 ∧ 8 * 42 = 336 ∧ 336 = 3 * 112 := by
  have h : IsLeast {k : ℕ | 1 ≤ k ∧ 112 ∣ k * 42} 8 := least_steps 112 42 (by norm_num)
  refine ⟨h, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro m hm h'
    have := h'.unique h
    subst this
    simp at hm
  · have := ZMod.addOrderOf_coe 42 (n := 112) (by norm_num)
    norm_num at this
    exact this

/-- The digit number `i + 1` after the point in the decimal expansion of `1/13`. -/
def digit (i : ℕ) : ℕ := 10 ^ (i + 1) / 13 % 10

theorem ten_pow_mod (k : ℕ) : 10 ^ k % 13 = 10 ^ (k % 6) % 13 := by
  conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The digits come from the remainders: the next digit is the whole part of ten times the last
remainder divided by `13`. -/
theorem digit_eq (i : ℕ) : digit i = 10 * (10 ^ i % 13) / 13 := by
  unfold digit
  rw [pow_succ]
  generalize 10 ^ i = m
  have h : m * 10 = 10 * (m % 13) + 13 * (10 * (m / 13)) := by omega
  rw [h, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem digit_mod (i : ℕ) : digit i = digit (i % 6) := by
  rw [digit_eq, digit_eq, ten_pow_mod]

/-- The least `k ≥ 1` for which `10 ^ k` leaves the remainder `1` on division by `13` is `6`, and so
it is not `3`, `12` or `13`. The digits of `1/13`, read from the first one on, repeat in blocks of
`k` exactly when `6` divides `k`, and the first six are `0, 7, 6, 9, 2, 3`. With the remainders
that the explanation names. -/
theorem one_thirteenth :
    IsLeast {k : ℕ | 1 ≤ k ∧ 10 ^ k % 13 = 1} 6 ∧
    (∀ m ∈ ({3, 12, 13} : Set ℕ), ¬ IsLeast {k : ℕ | 1 ≤ k ∧ 10 ^ k % 13 = 1} m) ∧
    (∀ k : ℕ, (∀ i, digit (i + k) = digit i) ↔ 6 ∣ k) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ i, digit (i + k) = digit i} 6 ∧
    (List.range 6).map digit = [0, 7, 6, 9, 2, 3] ∧
    HasSum (fun i : ℕ => (digit i : ℝ) / 10 ^ (i + 1)) (1 / 13) ∧
    ((12 : ZMod 13) = -1 ∧ (10 : ZMod 13) ^ 6 = (-1) ^ 2) ∧
    10 ^ 1 % 13 = 10 ∧ 10 ^ 2 % 13 = 9 ∧ 10 ^ 3 % 13 = 12 ∧ 10 ^ 6 % 13 = 1 := by
  have h : IsLeast {k : ℕ | 1 ≤ k ∧ 10 ^ k % 13 = 1} 6 := by
    refine ⟨by norm_num, ?_⟩
    rintro k ⟨h1, h2⟩
    by_contra hk
    push Not at hk
    interval_cases k <;> norm_num at h2
  have per : ∀ k : ℕ, (∀ i, digit (i + k) = digit i) ↔ 6 ∣ k := by
    intro k
    constructor
    · intro hk
      have h0 := hk 0
      have h1 := hk 1
      rw [digit_mod] at h0 h1
      have hlt := Nat.mod_lt k (show 6 > 0 by norm_num)
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.zero_add] at h0
      generalize k % 6 = r at *
      interval_cases r <;> first | rfl | (exact absurd h0 (by decide))
    · rintro ⟨m, rfl⟩ i
      rw [digit_mod, Nat.add_mul_mod_self_left, ← digit_mod]
  refine ⟨h, ?_, per, ?_, by decide, ?_, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · intro m hm h'
    have := h'.unique h
    subst this
    simp at hm
  · simp only [per]
    exact ⟨⟨by norm_num, dvd_rfl⟩, fun k hk => Nat.le_of_dvd hk.1 hk.2⟩
  · have part : ∀ n : ℕ, ∑ i ∈ Finset.range n, (digit i : ℝ) / 10 ^ (i + 1)
        = 1 / 13 - ((10 ^ n % 13 : ℕ) : ℝ) / 13 * (1 / 10) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have e : 10 * (10 ^ n % 13) = 13 * digit n + 10 ^ (n + 1) % 13 := by
          rw [digit_eq, pow_succ]; omega
        have e' : (10 : ℝ) * ((10 ^ n % 13 : ℕ) : ℝ)
            = 13 * (digit n : ℝ) + ((10 ^ (n + 1) % 13 : ℕ) : ℝ) := by exact_mod_cast e
        rw [Finset.sum_range_succ, ih, one_div_pow, one_div_pow]
        have : (10 : ℝ) ^ n ≠ 0 := by positivity
        rw [pow_succ (10 : ℝ) n]
        field_simp
        linear_combination -e'
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
    simp only [part]
    have z : Filter.Tendsto (fun n : ℕ => ((10 ^ n % 13 : ℕ) : ℝ) / 13 * (1 / 10) ^ n)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num))
      have : ((10 ^ n % 13 : ℕ) : ℝ) ≤ 13 := by
        exact_mod_cast (Nat.mod_lt (10 ^ n) (show 13 > 0 by norm_num)).le
      calc _ ≤ (1 : ℝ) * (1 / 10) ^ n := by gcongr; linarith
        _ = _ := one_mul _
    simpa using z.const_sub (1 / 13 : ℝ)

/-! ## What does one power tell? -/

/-- From `g ^ 12 = 1` it does not follow that the order is `12`. In every group the order then
divides `12`, and the orders that occur are exactly `1, 2, 3, 4, 6, 12`. The identity satisfies the
equation, and has order `1`. -/
theorem twelfth_power :
    (¬ ∀ (G : Type) [Group G] (g : G), g ^ 12 = 1 → orderOf g = 12) ∧
    (∀ (G : Type*) [Group G] (g : G), g ^ 12 = 1 →
      orderOf g ∣ 12 ∧ orderOf g ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ)) ∧
    (∀ n ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ),
      ∃ (G : Type) (_ : Group G) (g : G), g ^ 12 = 1 ∧ orderOf g = n) ∧
    ∀ (G : Type*) [Group G], (1 : G) ^ 12 = 1 ∧ orderOf (1 : G) = 1 := by
  refine ⟨fun h => ?_, fun G _ g hg => ?_, fun n hn => ?_, fun G _ => ⟨one_pow _, orderOf_one⟩⟩
  · have := h (Multiplicative (ZMod 1)) 1 (one_pow _)
    rw [orderOf_one] at this
    norm_num at this
  · have hd := orderOf_dvd_of_pow_eq_one hg
    refine ⟨hd, ?_⟩
    have : orderOf g ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at this
    simpa using this
  · have hd : n ∣ 12 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have ho : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact ⟨Multiplicative (ZMod n), inferInstance, Multiplicative.ofAdd 1,
      orderOf_dvd_iff_pow_eq_one.1 (ho.symm ▸ hd), ho⟩

/-- If `g ^ 4 ≠ 1`, the order is not `1`, `2` or `4`. If `g ^ 6 ≠ 1`, it is not `3` or `6`. -/
theorem excluded (G : Type*) [Group G] (g : G) :
    (g ^ 4 ≠ 1 → orderOf g ∉ ({1, 2, 4} : Set ℕ)) ∧
    (g ^ 6 ≠ 1 → orderOf g ∉ ({3, 6} : Set ℕ)) := by
  constructor <;> intro h hm <;> apply h <;> apply orderOf_dvd_iff_pow_eq_one.1 <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  · rcases hm with h | h | h <;> simp [h]
  · rcases hm with h | h <;> simp [h]

/-- In every group, `g ^ 12 = 1`, `g ^ 4 ≠ 1` and `g ^ 6 ≠ 1` force the order `12`. So it is
determined, it is never `3` and never `24`. Such elements exist. The two inequalities exclude the
divisors that the explanation names. -/
theorem two_exclusions :
    (∀ (G : Type*) [Group G] (g : G), g ^ 12 = 1 → g ^ 4 ≠ 1 → g ^ 6 ≠ 1 →
      orderOf g = 12 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 24) ∧
    (∃ (G : Type) (_ : Group G) (g : G), g ^ 12 = 1 ∧ g ^ 4 ≠ 1 ∧ g ^ 6 ≠ 1) ∧
    (∀ (G : Type*) [Group G] (g : G),
      (g ^ 4 ≠ 1 → orderOf g ∉ ({1, 2, 4} : Set ℕ)) ∧
      (g ^ 6 ≠ 1 → orderOf g ∉ ({3, 6} : Set ℕ))) ∧
    4 = 12 / 3 ∧ 6 = 12 / 2 ∧ Nat.primeFactors 12 = {2, 3} := by
  refine ⟨fun G _ g h h4 h6 => ?_, ?_, excluded, by norm_num, by norm_num, by decide +kernel⟩
  · have hm := (twelfth_power.{_, 0}.2.1 G g h).2
    have a := (excluded G g).1 h4
    have b := (excluded G g).2 h6
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm a b
    omega
  · exact ⟨Multiplicative (ZMod 12), inferInstance, Multiplicative.ofAdd 1, by decide, by decide,
      by decide⟩

/-- In every group, `g ^ 10 = 1` and `g ^ 21 = 1` force `g = 1`: the order divides `10` and `21`,
which are coprime, and `g = g ^ 21 * (g ^ 10) ^ (-2)` holds for every `g`. -/
theorem two_equations (G : Type*) [Group G] (g : G) :
    (g ^ 10 = 1 → g ^ 21 = 1 → g = 1) ∧
    (g ^ 10 = 1 → g ^ 21 = 1 → orderOf g ∣ 10 ∧ orderOf g ∣ 21) ∧
    Nat.gcd 10 21 = 1 ∧
    g = g ^ 21 * (g ^ 10) ^ (-2 : ℤ) := by
  have id : g = g ^ 21 * (g ^ 10) ^ (-2 : ℤ) := by group
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ⟨orderOf_dvd_of_pow_eq_one h1,
    orderOf_dvd_of_pow_eq_one h2⟩, by norm_num, id⟩
  rw [id, h1, h2]
  simp

/-- For every element of order `15` in every group, `g ^ 100` equals `g ^ 10` and `g ^ (-5)`, and it
equals neither `g ^ 5` nor the identity. Such elements exist. -/
theorem hundredth_power :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 15 →
      g ^ 100 = g ^ 10 ∧ g ^ 100 ≠ g ^ 5 ∧ g ^ 100 ≠ 1 ∧ g ^ 100 = g ^ (-5 : ℤ)) ∧
    (∃ (G : Type) (_ : Group G) (g : G), orderOf g = 15) ∧
    100 = 6 * 15 + 10 ∧ (-5 : ℤ) = -15 + 10 := by
  refine ⟨fun G _ g h => ⟨?_, ?_, ?_, ?_⟩, ⟨Multiplicative (ZMod 15), inferInstance,
    Multiplicative.ofAdd 1, by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩,
    by norm_num, by norm_num⟩
  · rw [pow_eq_pow_iff_modEq, h]; decide
  · rw [Ne, pow_eq_pow_iff_modEq, h]; decide
  · rw [Ne, ← orderOf_dvd_iff_pow_eq_one, h]; decide
  · have h105 : g ^ 105 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [h]; norm_num)
    calc g ^ 100 = g ^ 105 * g ^ (-5 : ℤ) := by group
      _ = g ^ (-5 : ℤ) := by rw [h105, one_mul]

/-! ## And the product? -/

/-- The product of two elements of finite order need not have finite order. For any two different
points `p` and `q` of the plane, the half turns about them (the point reflections, which are turns
by the angle `π`) have order `2`. One after the other, first about `q` and then about `p`, they are
the shift by `2 (p - q)`, which moves every point by twice the distance of the two points, and no
power of it with positive exponent is the identity. -/
theorem finite_times_finite :
    (¬ ∀ (G : Type) [Group G] (a b : G), IsOfFinOrder a → IsOfFinOrder b → IsOfFinOrder (a * b)) ∧
    (∀ p z : ℂ, Equiv.pointReflection p z = p + Complex.exp (Real.pi * Complex.I) * (z - p)) ∧
    ∀ p q : ℂ, p ≠ q →
      orderOf (Equiv.pointReflection p) = 2 ∧ orderOf (Equiv.pointReflection q) = 2 ∧
      (∀ z, (Equiv.pointReflection p * Equiv.pointReflection q) z = z + 2 * (p - q)) ∧
      (∀ z, dist ((Equiv.pointReflection p * Equiv.pointReflection q) z) z = 2 * dist p q) ∧
      ∀ k : ℕ, 1 ≤ k → (Equiv.pointReflection p * Equiv.pointReflection q) ^ k ≠ 1 := by
  have val : ∀ p z : ℂ, Equiv.pointReflection p z = 2 * p - z := by
    intro p z
    rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; ring
  have two : ∀ p : ℂ, orderOf (Equiv.pointReflection p) = 2 := by
    intro p
    refine orderOf_eq_prime ?_ ?_
    · ext z
      rw [pow_two, Equiv.Perm.mul_apply, val, val, Equiv.Perm.one_apply]; ring
    · intro h
      have := congrArg (fun f : Equiv.Perm ℂ => f (p + 1)) h
      simp only [val, Equiv.Perm.one_apply] at this
      have h2 : (2 : ℂ) = 0 := by linear_combination -this
      norm_num at h2
  have mul : ∀ p q z : ℂ,
      (Equiv.pointReflection p * Equiv.pointReflection q) z = z + 2 * (p - q) := by
    intro p q z
    rw [Equiv.Perm.mul_apply, val, val]; ring
  have inf : ∀ p q : ℂ, p ≠ q → ∀ k : ℕ, 1 ≤ k →
      (Equiv.pointReflection p * Equiv.pointReflection q) ^ k ≠ 1 := by
    intro p q hpq k hk h
    have pw : ∀ (k : ℕ) (z : ℂ),
        ((Equiv.pointReflection p * Equiv.pointReflection q) ^ k) z = z + k * (2 * (p - q)) := by
      intro k z
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, mul]; push_cast; ring
    have h0 := pw k 0
    rw [h, Equiv.Perm.one_apply, zero_add] at h0
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact mul_ne_zero hk' (mul_ne_zero two_ne_zero (sub_ne_zero.2 hpq)) h0.symm
  refine ⟨fun h => ?_, fun p z => ?_, fun p q hpq => ⟨two p, two q, mul p q, fun z => ?_,
    inf p q hpq⟩⟩
  · have fin : ∀ p : ℂ, IsOfFinOrder (Equiv.pointReflection p) := fun p =>
      orderOf_pos_iff.1 (by rw [two p]; norm_num)
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.1 (h _ _ _ (fin 0) (fin 1))
    exact inf 0 1 zero_ne_one k hk he
  · rw [val, Complex.exp_pi_mul_I]; ring
  · rw [mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul]; norm_num

/-- The steps of the explanation for two commuting elements of orders `6` and `10`. -/
theorem six_ten_steps (G : Type*) [Group G] (a b : G) (hc : Commute a b) (ha : orderOf a = 6)
    (hb : orderOf b = 10) :
    (orderOf (a * b) = 15 ∨ orderOf (a * b) = 30) ∧ (a * b) ^ 30 = 1 ∧
      ∀ k : ℕ, (a * b) ^ k = 1 →
        a ^ k = (b ^ k)⁻¹ ∧ (orderOf (a ^ k) = 1 ∨ orderOf (a ^ k) = 2) ∧
        a ^ (2 * k) = 1 ∧ b ^ (2 * k) = 1 ∧ 3 ∣ k ∧ 5 ∣ k := by
  have h30 : (a * b) ^ 30 = 1 := by
    rw [hc.mul_pow, orderOf_dvd_iff_pow_eq_one.1 (by rw [ha]; norm_num : orderOf a ∣ 30),
      orderOf_dvd_iff_pow_eq_one.1 (by rw [hb]; norm_num : orderOf b ∣ 30), one_mul]
  have step : ∀ k : ℕ, (a * b) ^ k = 1 →
      a ^ k = (b ^ k)⁻¹ ∧ (orderOf (a ^ k) = 1 ∨ orderOf (a ^ k) = 2) ∧
      a ^ (2 * k) = 1 ∧ b ^ (2 * k) = 1 ∧ 3 ∣ k ∧ 5 ∣ k := by
    intro k hk
    rw [hc.mul_pow] at hk
    have e : a ^ k = (b ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hk
    have d1 : orderOf (a ^ k) ∣ 6 := ha ▸ orderOf_pow_dvd k
    have d2 : orderOf (a ^ k) ∣ 10 := by rw [e, orderOf_inv, ← hb]; exact orderOf_pow_dvd k
    have d : orderOf (a ^ k) ∣ 2 := Nat.dvd_gcd d1 d2
    have a2 : a ^ (2 * k) = 1 := by
      rw [mul_comm, pow_mul]; exact orderOf_dvd_iff_pow_eq_one.1 d
    have b2 : b ^ (2 * k) = 1 := by
      rw [mul_comm, pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [← orderOf_inv, ← e]; exact d
    have a3 := orderOf_dvd_of_pow_eq_one a2
    have b3 := orderOf_dvd_of_pow_eq_one b2
    rw [ha] at a3
    rw [hb] at b3
    exact ⟨e, (Nat.dvd_prime Nat.prime_two).1 d, a2, b2, by omega, by omega⟩
  refine ⟨?_, h30, step⟩
  have hd := orderOf_dvd_of_pow_eq_one h30
  obtain ⟨-, -, -, -, h3, h5⟩ := step _ (pow_orderOf_eq_one (a * b))
  have hle := Nat.le_of_dvd (by norm_num) hd
  have hpos := Nat.pos_of_dvd_of_pos hd (by norm_num)
  omega

/-- If `a` and `b` commute and have orders `6` and `10`, then `a * b` has order `15` or `30`, and
both occur, in the examples of the explanation. So the possible orders are neither only `30`, nor
all divisors of `30`, nor only `60`. The steps of the explanation are proved as well. -/
theorem six_and_ten :
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → orderOf a = 6 → orderOf b = 10 →
      (orderOf (a * b) = 15 ∨ orderOf (a * b) = 30) ∧ (a * b) ^ 30 = 1 ∧
      ∀ k : ℕ, (a * b) ^ k = 1 →
        a ^ k = (b ^ k)⁻¹ ∧ (orderOf (a ^ k) = 1 ∨ orderOf (a ^ k) = 2) ∧
        a ^ (2 * k) = 1 ∧ b ^ (2 * k) = 1 ∧ 3 ∣ k ∧ 5 ∣ k) ∧
    (addOrderOf (5 : ZMod 30) = 6 ∧ addOrderOf (3 : ZMod 30) = 10 ∧ (5 : ZMod 30) + 3 = 8 ∧
      addOrderOf (8 : ZMod 30) = 15) ∧
    (addOrderOf ((1, 0) : ZMod 6 × ZMod 10) = 6 ∧ addOrderOf ((0, 1) : ZMod 6 × ZMod 10) = 10 ∧
      addOrderOf ((1, 0) + (0, 1) : ZMod 6 × ZMod 10) = 30) ∧
    {n : ℕ | ∃ (G : Type) (_ : Group G) (a b : G), Commute a b ∧ orderOf a = 6 ∧ orderOf b = 10 ∧
      orderOf (a * b) = n} = {15, 30} ∧
    ({15, 30} : Set ℕ) ≠ {30} ∧ ({15, 30} : Set ℕ) ≠ {n | n ∣ 30} ∧ ({15, 30} : Set ℕ) ≠ {60} := by
  have z : ∀ a n : ℕ, n = 30 / Nat.gcd 30 a → addOrderOf (a : ZMod 30) = n := by
    rintro a n rfl
    exact ZMod.addOrderOf_coe a (by norm_num)
  have z5 : addOrderOf (5 : ZMod 30) = 6 := z 5 6 (by norm_num)
  have z3 : addOrderOf (3 : ZMod 30) = 10 := z 3 10 (by norm_num)
  have z8 : addOrderOf (8 : ZMod 30) = 15 := z 8 15 (by norm_num)
  have s : (5 : ZMod 30) + 3 = 8 := by decide
  have p1 : addOrderOf ((1, 0) : ZMod 6 × ZMod 10) = 6 := by
    simp [Prod.addOrderOf, ZMod.addOrderOf_one]
  have p2 : addOrderOf ((0, 1) : ZMod 6 × ZMod 10) = 10 := by
    simp [Prod.addOrderOf, ZMod.addOrderOf_one]
  have p3 : addOrderOf ((1, 0) + (0, 1) : ZMod 6 × ZMod 10) = 30 := by
    simp [Prod.addOrderOf, ZMod.addOrderOf_one]
    decide
  refine ⟨six_ten_steps, ⟨z5, z3, s, z8⟩, ⟨p1, p2, p3⟩, ?_, ?_, ?_, ?_⟩
  · ext n
    constructor
    · rintro ⟨G, _, a, b, hc, ha, hb, rfl⟩
      exact (six_ten_steps G a b hc ha hb).1
    · rintro (rfl | rfl)
      · refine ⟨Multiplicative (ZMod 30), inferInstance, .ofAdd 5, .ofAdd 3, Commute.all _ _, ?_, ?_,
          ?_⟩
        · rw [orderOf_ofAdd_eq_addOrderOf, z5]
        · rw [orderOf_ofAdd_eq_addOrderOf, z3]
        · rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, s, z8]
      · refine ⟨Multiplicative (ZMod 6 × ZMod 10), inferInstance, .ofAdd (1, 0), .ofAdd (0, 1),
          Commute.all _ _, ?_, ?_, ?_⟩
        · rw [orderOf_ofAdd_eq_addOrderOf, p1]
        · rw [orderOf_ofAdd_eq_addOrderOf, p2]
        · rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, p3]
  · intro h
    have : 15 ∈ ({30} : Set ℕ) := h ▸ Or.inl rfl
    norm_num at this
  · intro h
    have : 1 ∈ ({15, 30} : Set ℕ) := h ▸ one_dvd 30
    norm_num at this
  · intro h
    have : 15 ∈ ({60} : Set ℕ) := h ▸ Or.inl rfl
    norm_num at this

/-- In every group, finite or infinite, `g * a * g⁻¹` has the same order as `a`, and one is of finite
order exactly when the other is. The powers are `g * a ^ k * g⁻¹`, and such a power is the identity
exactly when `a ^ k` is. -/
theorem seen_from_elsewhere (G : Type*) [Group G] (a g : G) :
    orderOf (g * a * g⁻¹) = orderOf a ∧
    (IsOfFinOrder (g * a * g⁻¹) ↔ IsOfFinOrder a) ∧
    ∀ k : ℕ, (g * a * g⁻¹) ^ k = g * a ^ k * g⁻¹ ∧ ((g * a * g⁻¹) ^ k = 1 ↔ a ^ k = 1) := by
  have h : ∀ k : ℕ, (g * a * g⁻¹) ^ k = 1 ↔ a ^ k = 1 := by
    intro k
    rw [conj_pow, conj_eq_one_iff]
  refine ⟨orderOf_eq_orderOf_iff.2 h, ?_, fun k => ⟨conj_pow, h k⟩⟩
  simp only [isOfFinOrder_iff_pow_eq_one, h]

end Arche.Drills.Items.OrderOfElement
