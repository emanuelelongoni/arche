import Mathlib

/-! Certificates for the claims on the page of `grp.foundations.order-of-element`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.OrderOfElement

/-- `grp.foundations.order-of-element#chain`: `110` divides `44k` exactly when `5` divides `k`, and
the least such `k ≥ 1` is `5`. With `43` in place of `44` the least such `k` is `110`. -/
theorem chain :
    IsLeast {k : ℕ | 1 ≤ k ∧ 110 ∣ 44 * k} 5 ∧ (∀ k : ℕ, 110 ∣ 44 * k ↔ 5 ∣ k) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ 110 ∣ 43 * k} 110 := by
  refine ⟨⟨by norm_num, ?_⟩, fun k => by omega, ⟨by norm_num, ?_⟩⟩
  · rintro k ⟨h1, h2⟩
    omega
  · rintro k ⟨h1, h2⟩
    omega

/-- The rotation of the plane `ℂ` about `0` by the angle `t`, in radians. -/
noncomputable def turn (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp t)

/-- `turn t` multiplies by `cos t + i sin t`. -/
theorem turn_apply (t : ℝ) (z : ℂ) :
    turn t z = ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) * z := by
  simp [turn, rotation_apply, Circle.coe_exp, Complex.exp_mul_I]

/-- The `k`-th power of the turn by `t` is the identity exactly when `kt` is a whole number of full
turns. -/
theorem turn_pow (t : ℝ) (k : ℕ) :
    turn t ^ k = 1 ↔ ∃ m : ℤ, k * t = m * (2 * Real.pi) := by
  rw [turn, ← map_pow, ← Circle.exp_nsmul, ← map_one rotation, rotation_injective.eq_iff,
    Circle.exp_eq_one, nsmul_eq_mul]

/-- `grp.foundations.order-of-element#table`: the six orders of the first table. The angle of 80
degrees is `80 * π / 180`; the five permuted things are `0, …, 4`, so `(1 2 3)(4 5)` is written
`(0 1 2)(3 4)`; the groups in the last two lines are the units of `ℤ/7` and of `ℝ`. -/
theorem table :
    addOrderOf (44 : ZMod 110) = 5 ∧
    orderOf (turn (80 * Real.pi / 180)) = 9 ∧
    ¬ IsOfFinOrder (turn 1) ∧
    orderOf (c[0, 1, 2] * c[3, 4] : Equiv.Perm (Fin 5)) = 6 ∧
    (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 10 → orderOf u = 6) ∧
    (∀ u : ℝˣ, (u : ℝ) = 2 → ¬ IsOfFinOrder u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ZMod.addOrderOf_coe 44 (n := 110) (by norm_num)
    norm_num at this
    exact this
  · have key : ∀ k : ℕ, turn (80 * Real.pi / 180) ^ k = 1 ↔ 9 ∣ k := by
      intro k
      rw [turn_pow]
      have hp := Real.pi_pos
      constructor
      · rintro ⟨m, hm⟩
        have h : (2 * k : ℝ) = 9 * m := by
          have : (2 * k : ℝ) * Real.pi = 9 * m * Real.pi := by linarith
          exact mul_right_cancel₀ hp.ne' this
        have h' : (2 * k : ℤ) = 9 * m := by exact_mod_cast h
        omega
      · rintro ⟨q, rfl⟩
        exact ⟨2 * q, by push_cast; ring⟩
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key 9).2 dvd_rfl))
      ((key _).1 (pow_orderOf_eq_one _))
  · rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, h⟩
    obtain ⟨m, hm⟩ := (turn_pow 1 k).1 h
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hm0 : (m : ℝ) ≠ 0 := by
      rintro h0
      rw [h0] at hm
      linarith
    refine irrational_pi ⟨(k : ℚ) / (2 * m), ?_⟩
    push_cast
    field_simp
    linarith
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hd => ?_
    have : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | exact absurd rfl hp.ne_one | decide
  · intro u hu
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hd => ?_
    · rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu]
      decide
    · have : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
      rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, hu]
      interval_cases p <;> first | omega | exact absurd rfl hp.ne_one | decide
  · intro u hu h
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hu, Units.val_one] at h
    exact (one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) hk.ne').ne' h

/-- `grp.foundations.order-of-element#powers`: if `g` has order `n ≥ 1`, two powers of `g` are equal
exactly when `n` divides the difference of the exponents; `10¹⁰⁰` leaves the remainder `4` modulo
`7`; `g⁶ = g¹⁵ = e` forces the order of `g` to be `1` or `3`; and if `g` has infinite order, two powers
of `g` are equal only if the exponents are. -/
theorem powers {G : Type*} [Group G] (g : G) :
    (∀ n : ℕ, 1 ≤ n → orderOf g = n → ∀ k l : ℤ, g ^ k = g ^ l ↔ (n : ℤ) ∣ k - l) ∧
    10 ^ 100 % 7 = 4 ∧
    (g ^ 6 = 1 → g ^ 15 = 1 → orderOf g = 1 ∨ orderOf g = 3) ∧
    (¬ IsOfFinOrder g → ∀ k l : ℤ, g ^ k = g ^ l → k = l) := by
  refine ⟨?_, by norm_num, fun h1 h2 => ?_, fun h k l e => injective_zpow_iff_not_isOfFinOrder.2 h e⟩
  · rintro n - rfl k l
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]
  · have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact (Nat.dvd_prime Nat.prime_three).1 (by simpa using this)

/-- `grp.foundations.order-of-element#prime-test`: if `gⁿ = e` with `n ≥ 1` and `g^(n/p) ≠ e` for
every prime `p` that divides `n`, then `n` is the order of `g`, that is, the least `k ≥ 1` with
`gᵏ = e`. Modulo `7` the powers `10⁶`, `10³`, `10²` leave `1`, `6`, `2`. -/
theorem prime_test {G : Type*} [Group G] (g : G) (n : ℕ) (hn : 1 ≤ n) (hg : g ^ n = 1)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → g ^ (n / p) ≠ 1) :
    (orderOf g = n ∧ IsLeast {k : ℕ | 1 ≤ k ∧ g ^ k = 1} n) ∧
    10 ^ 6 % 7 = 1 ∧ 10 ^ 3 % 7 = 6 ∧ 10 ^ 2 % 7 = 2 := by
  have h := orderOf_eq_of_pow_and_pow_div_prime hg hp
  refine ⟨⟨h, ⟨hn, hg⟩, ?_⟩, by norm_num, by norm_num, by norm_num⟩
  rintro k ⟨h1, h2⟩
  exact h ▸ orderOf_le_of_pow_eq_one h1 h2

/-- `grp.foundations.order-of-element#exponents`: exactly one `n ≥ 0` has the exponents `k` with
`gᵏ = e` as its multiples. If some `k ≥ 1` gives `e`, this `n` is the least one; if none does, it
is `0`. -/
theorem exponents {G : Type*} [Group G] (g : G) :
    (∃! n : ℕ, ∀ k : ℤ, g ^ k = 1 ↔ (n : ℤ) ∣ k) ∧
    ∀ n : ℕ, (∀ k : ℤ, g ^ k = 1 ↔ (n : ℤ) ∣ k) →
      ((∃ k : ℕ, 1 ≤ k ∧ g ^ k = 1) → IsLeast {k : ℕ | 1 ≤ k ∧ g ^ k = 1} n) ∧
      ((¬ ∃ k : ℕ, 1 ≤ k ∧ g ^ k = 1) → n = 0) := by
  refine ⟨⟨orderOf g, fun k => orderOf_dvd_iff_zpow_eq_one.symm, fun m hm => ?_⟩, fun n hn => ?_⟩
  · refine Nat.dvd_antisymm ?_ ?_
    · exact Int.natCast_dvd_natCast.1 ((hm _).1 (by rw [zpow_natCast, pow_orderOf_eq_one]))
    · exact Int.natCast_dvd_natCast.1 (orderOf_dvd_iff_zpow_eq_one.2 ((hm _).2 dvd_rfl))
  · have hn' : ∀ k : ℕ, g ^ k = 1 ↔ n ∣ k := fun k => by
      rw [← zpow_natCast, hn, Int.natCast_dvd_natCast]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos ((hn' k).1 h) hk, (hn' n).2 dvd_rfl⟩, ?_⟩
      rintro l ⟨hl, h'⟩
      exact Nat.le_of_dvd hl ((hn' l).1 h')
    · by_contra h0
      exact h ⟨n, Nat.pos_of_ne_zero h0, (hn' n).2 dvd_rfl⟩

/-- The map of `{1, 2, 3}` to itself with `3 ↦ 2`, `2 ↦ 1`, `1 ↦ 1`; the points `1, 2, 3` are
written `0, 1, 2`. -/
def slide : Fin 3 → Fin 3 := ![0, 0, 1]

/-- `grp.foundations.order-of-element#rivals`: a `g` of finite order has as many powers as its order,
and its order is the least `k ≥ 1` for which `gᵏ` is one of `g⁰, …, gᵏ⁻¹`; a `g` of infinite order
has infinitely many powers, and there is no such `k`. The map `slide` has `f³ = f²`, and none of its
powers `fᵏ` with `k ≥ 1` is the identity. -/
theorem rivals {G : Type*} [Group G] (g : G) :
    (IsOfFinOrder g → (Set.range fun k : ℤ => g ^ k).Finite ∧
      (Set.range fun k : ℤ => g ^ k).ncard = orderOf g ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ∃ j < k, g ^ k = g ^ j} (orderOf g)) ∧
    (¬ IsOfFinOrder g → (Set.range fun k : ℤ => g ^ k).Infinite ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ j < k, g ^ k = g ^ j) ∧
    (slide 2 = 1 ∧ slide 1 = 0 ∧ slide 0 = 0 ∧ slide^[3] = slide^[2] ∧
      ∀ k : ℕ, 1 ≤ k → slide^[k] ≠ id) := by
  have cancel : ∀ k j : ℕ, j < k → g ^ k = g ^ j → g ^ (k - j) = 1 := fun k j hj h => by
    rw [pow_sub g hj.le, h, mul_inv_cancel]
  have hr : (Set.range fun k : ℤ => g ^ k) = (Subgroup.zpowers g : Set G) := by
    ext x
    simp [Subgroup.mem_zpowers_iff]
  refine ⟨fun h => ⟨?_, ?_, ⟨h.orderOf_pos, 0, h.orderOf_pos, ?_⟩, ?_⟩, fun h => ⟨?_, ?_⟩,
    rfl, rfl, rfl, by decide, fun k hk h => ?_⟩
  · rw [hr]
    exact Set.finite_coe_iff.1 (finite_zpowers.2 h)
  · rw [hr]
    exact Nat.card_zpowers g
  · rw [pow_orderOf_eq_one, pow_zero]
  · rintro k ⟨-, j, hj, e⟩
    exact (orderOf_le_of_pow_eq_one (Nat.sub_pos_of_lt hj) (cancel k j hj e)).trans (Nat.sub_le k j)
  · exact Set.infinite_range_of_injective (injective_zpow_iff_not_isOfFinOrder.2 h)
  · rintro ⟨k, -, j, hj, e⟩
    exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨k - j, Nat.sub_pos_of_lt hj, cancel k j hj e⟩)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [Function.iterate_succ_apply] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)

/-- The half turn of the plane `ℂ` about the point `p`. -/
noncomputable def halfTurn (p : ℂ) : ℂ ≃ᵃⁱ[ℝ] ℂ := AffineIsometryEquiv.pointReflection ℝ p

/-- `halfTurn p` turns by the angle `π` about `p`. -/
theorem halfTurn_apply (p z : ℂ) : halfTurn p z = p + turn Real.pi (z - p) := by
  simp [halfTurn, turn_apply, AffineIsometryEquiv.pointReflection_apply]
  ring

/-- `grp.foundations.order-of-element#together`: for commuting `a`, `b` of finite orders `m`, `n` the
order of `ab` divides `lcm(m, n)`, and it is `mn` if `m` and `n` are coprime; that of `aa⁻¹` is `1`.
Half turns of the plane have order `2`; the product of those about `p` and `q ≠ p` moves every
point by `2(q - p)`, and has infinite order. -/
theorem together :
    (∀ {G : Type*} [Group G] (a b : G), a * b = b * a → IsOfFinOrder a → IsOfFinOrder b →
      IsOfFinOrder (a * b) ∧ orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b) ∧
      (b = a⁻¹ → orderOf (a * b) = 1) ∧
      ((orderOf a).Coprime (orderOf b) → orderOf (a * b) = orderOf a * orderOf b)) ∧
    (∀ p : ℂ, orderOf (halfTurn p) = 2) ∧
    (∀ p q : ℂ, p ≠ q → (∀ z, (halfTurn q * halfTurn p) z = z + 2 * (q - p)) ∧
      ¬ IsOfFinOrder (halfTurn q * halfTurn p)) := by
  have ht : ∀ p z : ℂ, halfTurn p z = 2 * p - z := fun p z => by
    simp [halfTurn, AffineIsometryEquiv.pointReflection_apply]
    ring
  refine ⟨fun a b h ha hb => ⟨Commute.isOfFinOrder_mul h ha hb, Commute.orderOf_mul_dvd_lcm h,
    fun e => by simp [e], Commute.orderOf_mul_eq_mul_orderOf_of_coprime h⟩, fun p => ?_,
    fun p q hpq => ?_⟩
  · refine orderOf_eq_prime (AffineIsometryEquiv.ext fun z => ?_) fun h => ?_
    · rw [pow_two, AffineIsometryEquiv.coe_mul, Function.comp_apply, ht, ht]
      simp
    · have := congrArg (fun f : ℂ ≃ᵃⁱ[ℝ] ℂ => f (p + 1)) h
      simp only [ht, AffineIsometryEquiv.coe_one, id] at this
      have h2 : (2 : ℂ) = 0 := by linear_combination -this
      exact two_ne_zero h2
  · have hs : ∀ z, (halfTurn q * halfTurn p) z = z + 2 * (q - p) := fun z => by
      rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, ht, ht]
      ring
    refine ⟨hs, fun h => ?_⟩
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hpow : ∀ (k : ℕ) (z : ℂ), ((halfTurn q * halfTurn p) ^ k) z = z + k * (2 * (q - p)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro z
        rw [pow_succ, AffineIsometryEquiv.coe_mul, Function.comp_apply, ih, hs]
        push_cast
        ring
    have h0 := hpow k 0
    rw [h] at h0
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hq : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
    have : (k : ℂ) * (2 * (q - p)) = 0 := by simpa using h0.symm
    exact mul_ne_zero hk' (mul_ne_zero two_ne_zero hq) this

/-- `grp.foundations.order-of-element#both-ways`: `ab` and `ba` give `e` for the same exponents;
so both have finite order or neither has, and the orders are equal. -/
theorem both_ways {G : Type*} [Group G] (a b : G) :
    (∀ k : ℤ, (a * b) ^ k = 1 ↔ (b * a) ^ k = 1) ∧
    (IsOfFinOrder (a * b) ↔ IsOfFinOrder (b * a)) ∧ orderOf (a * b) = orderOf (b * a) := by
  have key : ∀ k : ℤ, (a * b) ^ k = 1 ↔ (b * a) ^ k = 1 := fun k => by
    have : b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ := by group
    rw [this, conj_zpow, conj_eq_one_iff]
  have key' : ∀ k : ℕ, (a * b) ^ k = 1 ↔ (b * a) ^ k = 1 := fun k => by
    simpa using key k
  exact ⟨key, by simp only [isOfFinOrder_iff_pow_eq_one, key'], orderOf_eq_orderOf_iff.2 key'⟩

/-- The digit number `i` after the point (`i = 1, 2, …`) of the decimal expansion of `1/n`. -/
noncomputable def digit (n i : ℕ) : ℕ := Real.digits (1 / (n : ℝ)) 10 (i - 1)

/-- `digit n i` is the last digit of the whole part of `10ⁱ/n`. -/
theorem digit_eq (n i : ℕ) (hi : 1 ≤ i) : digit n i = 10 ^ i / n % 10 := by
  have h : (1 / (n : ℝ)) * ((10 : ℕ) : ℝ) ^ (i - 1 + 1) = ((10 ^ i : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.sub_add_cancel hi]
    push_cast
    ring
  rw [digit, Real.digits, h, Nat.floor_div_eq_div, Fin.val_ofNat]

/-- `grp.foundations.order-of-element#digits`: let `n > 1` be prime to `10`. The digits `dᵢ` of `1/n`
sum up to it, `1/n = ∑ dᵢ/10ⁱ`. For `k ≥ 1` they satisfy `d₍ᵢ₊ₖ₎ = dᵢ` for all `i ≥ 1` exactly when
the order of `10` modulo `n` divides `k`; that order is finite, and it is the least such `k`. -/
theorem digits (n : ℕ) (hn : 1 < n) (hc : Nat.Coprime 10 n) :
    HasSum (fun i : ℕ => (digit n (i + 1) : ℝ) / 10 ^ (i + 1)) (1 / (n : ℝ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((∀ i : ℕ, 1 ≤ i → digit n (i + k) = digit n i) ↔ orderOf (10 : ZMod n) ∣ k)) ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ i : ℕ, 1 ≤ i → digit n (i + k) = digit n i}
      (orderOf (10 : ZMod n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : 1 / (n : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn0]
    exact_mod_cast hn
  have hpos : 0 < orderOf (10 : ZMod n) := by
    have : NeZero n := ⟨by omega⟩
    have hu : ((ZMod.unitOfCoprime 10 hc : (ZMod n)ˣ) : ZMod n) = 10 := by simp
    rw [← hu, orderOf_units]
    exact orderOf_pos _
  have main : ∀ k : ℕ, 1 ≤ k →
      ((∀ i : ℕ, 1 ≤ i → digit n (i + k) = digit n i) ↔ orderOf (10 : ZMod n) ∣ k) := by
    intro k _
    have hmod : orderOf (10 : ZMod n) ∣ k ↔ n ∣ 10 ^ k - 1 := by
      rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
        Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), sub_eq_zero]
      push_cast
      rfl
    rw [hmod]
    constructor
    · intro h
      have hshift : (fun i => Real.digits (1 / (n : ℝ)) 10 (i + k)) =
          Real.digits (1 / (n : ℝ)) 10 := by
        funext i
        have := h (i + 1) (by omega)
        simp only [digit, show i + 1 + k - 1 = i + k by omega, Nat.add_sub_cancel] at this
        exact Fin.ext this
      have e := Real.ofDigits_eq_sum_add_ofDigits (Real.digits (1 / (n : ℝ)) 10) k
      rw [hshift, Real.ofDigits_digits (by norm_num) hx] at e
      have s := Real.ofDigits_digits_sum_eq (b := 10) hx k
      set S := ∑ i ∈ Finset.range k, Real.ofDigitsTerm (Real.digits (1 / (n : ℝ)) 10) i
      set q := ⌊((10 : ℕ) : ℝ) ^ k * (1 / (n : ℝ))⌋₊
      have hT : ((10 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
      have e2 : ((10 : ℕ) : ℝ) ^ k * (1 / (n : ℝ)) = q + 1 / (n : ℝ) := by
        rw [← s]
        nth_rewrite 1 [e]
        rw [mul_add, mul_inv_cancel_left₀ hT]
      have e3 : ((10 : ℕ) : ℝ) ^ k = q * n + 1 := by
        field_simp at e2
        linarith
      have e4 : 10 ^ k = q * n + 1 := by exact_mod_cast e3
      exact ⟨q, by rw [e4, Nat.add_sub_cancel, mul_comm]⟩
    · rintro ⟨q, hq⟩ i hi
      have h10 : 10 ^ k = 1 + n * q := by
        have := Nat.one_le_pow k 10 (by norm_num)
        omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [digit_eq n _ (by omega), digit_eq n _ hi, pow_add, h10,
        show 10 ^ (j + 1) * (1 + n * q) = 10 ^ (j + 1) + n * (10 * (10 ^ j * q)) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left]
  refine ⟨?_, main, ⟨hpos, (main _ hpos).2 dvd_rfl⟩, ?_⟩
  · have := Real.hasSum_ofDigitsTerm_digits (1 / (n : ℝ)) (b := 10) (by norm_num) hx
    convert this using 2 with i
    simp [Real.ofDigitsTerm, digit, div_eq_mul_inv]
  · rintro k ⟨h1, h2⟩
    exact Nat.le_of_dvd h1 ((main k h1).1 h2)

/-- `grp.foundations.order-of-element#neighbours`: for `g` of finite order the orbit of a point under
the powers of `g` is finite, its length is the least number of steps `≥ 1` that lead back to the
point, and it divides the order of `g`. The characteristic of a ring is the additive order of `1`, or `0`
if that is infinite. The polynomials over a field with `p(A) = 0` are the multiples of one of them,
which is not `0` and has least degree among those that are not `0`. -/
theorem neighbours :
    (∀ {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X), IsOfFinOrder g →
      (MulAction.orbit (Subgroup.zpowers g) x).Finite ∧
      IsLeast {j : ℕ | 1 ≤ j ∧ g ^ j • x = x} (MulAction.orbit (Subgroup.zpowers g) x).ncard ∧
      (MulAction.orbit (Subgroup.zpowers g) x).ncard ∣ orderOf g) ∧
    (∀ {R : Type*} [Ring R], (IsOfFinAddOrder (1 : R) → ringChar R = addOrderOf (1 : R)) ∧
      (¬ IsOfFinAddOrder (1 : R) → ringChar R = 0)) ∧
    (∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K),
      ∃ m : Polynomial K, m ≠ 0 ∧ (∀ p : Polynomial K, Polynomial.aeval A p = 0 ↔ m ∣ p) ∧
        ∀ p : Polynomial K, p ≠ 0 → Polynomial.aeval A p = 0 → m.natDegree ≤ p.natDegree) := by
  refine ⟨fun {G X} _ _ g x hg => ?_, fun {R} _ => ?_, fun {K ι} _ _ _ A => ?_⟩
  · have : Finite (Subgroup.zpowers g) := finite_zpowers.2 hg
    have hf : (MulAction.orbit (Subgroup.zpowers g) x).Finite := Set.finite_range _
    have := hf.fintype
    have hc : (MulAction.orbit (Subgroup.zpowers g) x).ncard = MulAction.period g x := by
      rw [MulAction.period_eq_minimalPeriod, MulAction.minimalPeriod_eq_card,
        ← Nat.card_eq_fintype_card]
      rfl
    have hp := MulAction.period_pos_of_orderOf_pos hg.orderOf_pos x
    rw [hc]
    refine ⟨hf, ⟨⟨hp, MulAction.pow_period_smul g x⟩, ?_⟩, MulAction.period_dvd_orderOf g x⟩
    rintro j ⟨h1, h2⟩
    exact MulAction.period_le_of_fixed h1 h2
  · have h : ringChar R = addOrderOf (1 : R) :=
      have := CharP.addOrderOf_one R
      ringChar.eq R _
    exact ⟨fun _ => h, fun h0 => h.trans (addOrderOf_eq_zero h0)⟩
  · have h0 := minpoly.ne_zero (Matrix.isIntegral (R := K) A)
    exact ⟨minpoly K A, h0, fun p => (minpoly.dvd_iff).symm, fun p hp h =>
      Polynomial.natDegree_le_of_dvd (minpoly.dvd K A h) hp⟩

end Arche.Drills.Claims.OrderOfElement
