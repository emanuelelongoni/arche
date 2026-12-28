import Arche.Lessons.Padic.Expansion
import Arche.Lessons.Padic.ProductFormula

set_option autoImplicit false

namespace Arche.Drills.Items.WhoPays

/-!
Certificates for the drills of
`library/drills/dev.nt.places.approximation.who-pays.yaml`.

Mathlib writes `padicNorm p x` for the size `|x|_p` of the fraction `x : ℚ` at `p`, and `|x|` for the
usual absolute value `|x|_∞`. The theorem `size_spec` says that `padicNorm p` is the size of the
drills: every fraction `x ≠ 0` has the form `p ^ v * (a / b)` with `p` dividing neither `a` nor `b`,
and then the size is `p ^ (-v)`, whichever such form is taken.
-/

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ### The size at a prime -/

/-- The size of `p ^ v * (a / b)` is `p ^ (-v)` if the prime `p` divides neither `a` nor `b`. -/
theorem size_eq (p : ℕ) [hp : Fact p.Prime] (x : ℚ) (v a b : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) (hx : x = (p : ℚ) ^ v * (a / b)) : padicNorm p x = (p : ℚ) ^ (-v) := by
  have h : ∀ n : ℕ, padicNorm p ((p : ℚ) ^ n) = (p : ℚ) ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast, pow_succ, mul_inv]
  have hv : padicNorm p ((p : ℚ) ^ v) = (p : ℚ) ^ (-v) := by
    obtain ⟨n, rfl | rfl⟩ := v.eq_nat_or_neg
    · rw [zpow_natCast, h]
    · rw [zpow_neg, zpow_natCast, ← one_div, padicNorm.div, h, padicNorm.one, neg_neg, zpow_neg,
        one_div, inv_inv]
  rw [hx, padicNorm.mul, padicNorm.div, hv, (padicNorm.int_eq_one_iff a).2 ha,
    (padicNorm.int_eq_one_iff b).2 hb, div_one, mul_one]

/-- `padicNorm p` is the size at the prime `p` as the drills define it: every fraction `x ≠ 0` can be
written as `p ^ v * (a / b)` with `p` dividing neither `a` nor `b`; for each way to write it so, the
size is `p ^ (-v)`; and the size of `0` is `0`. -/
theorem size_spec (p : ℕ) [hp : Fact p.Prime] :
    (∀ x : ℚ, x ≠ 0 → ∃ v a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ x = (p : ℚ) ^ v * (a / b)) ∧
    (∀ (x : ℚ) (v a b : ℤ), ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b → x = (p : ℚ) ^ v * (a / b) →
      padicNorm p x = (p : ℚ) ^ (-v)) ∧
    padicNorm p 0 = 0 := by
  refine ⟨fun x hx => ?_, size_eq p, padicNorm.zero⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have split : ∀ z : ℤ, z ≠ 0 → ∃ (m : ℕ) (a : ℤ), ¬ (p : ℤ) ∣ a ∧ z = (p : ℤ) ^ m * a := by
    intro z hz
    have fin : FiniteMultiplicity (p : ℤ) z :=
      Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.out.ne_one, hz⟩
    obtain ⟨c, h1, h2⟩ := fin.exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, h2, h1⟩
  obtain ⟨m, a, ha, hm⟩ := split x.num (Rat.num_ne_zero.2 hx)
  obtain ⟨n, b, hb, hn⟩ := split x.den (Int.natCast_ne_zero.2 x.den_ne_zero)
  refine ⟨(m : ℤ) - n, a, b, ha, hb, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h
    exact hb (by rw [Int.cast_eq_zero.1 h]; exact dvd_zero _)
  have hm' : (x.num : ℚ) = (p : ℚ) ^ m * a := by exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hm
  have hn' : (x.den : ℚ) = (p : ℚ) ^ n * b := by exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hn
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← Rat.num_div_den x, hm', hn']
  field_simp

/-- In lowest terms the size at `p` is larger than `1` exactly if `p` divides the denominator, and less
than `1` exactly if `p` divides the numerator. -/
theorem size_lowest_terms (p : ℕ) [hp : Fact p.Prime] (x : ℚ) :
    (1 < padicNorm p x ↔ p ∣ x.den) ∧ (padicNorm p x < 1 ↔ (p : ℤ) ∣ x.num) := by
  have e : padicNorm p x = padicNorm p x.num / padicNorm p x.den := by
    conv_lhs => rw [← Rat.num_div_den x, padicNorm.div]
  have hd : padicNorm p x.den ≠ 0 := padicNorm.ne_zero (Nat.cast_ne_zero.2 x.den_ne_zero)
  have hd0 : 0 < padicNorm p x.den := lt_of_le_of_ne (padicNorm.nonneg _) hd.symm
  have hn1 := padicNorm.of_int (p := p) x.num
  have hd1 := padicNorm.of_nat (p := p) x.den
  have co : ¬ ((p : ℤ) ∣ x.num ∧ p ∣ x.den) := fun ⟨h1, h2⟩ =>
    hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced (Int.natCast_dvd.1 h1) h2)
  rw [e, one_lt_div hd0, div_lt_one hd0, ← padicNorm.int_lt_one_iff, ← padicNorm.nat_lt_one_iff]
  rw [← padicNorm.int_lt_one_iff, ← padicNorm.nat_lt_one_iff] at co
  refine ⟨⟨fun h => h.trans_le hn1, fun h => ?_⟩, ⟨fun h => h.trans_le hd1, fun h => ?_⟩⟩
  · exact h.trans_le (not_lt.1 fun h' => co ⟨h', h⟩)
  · exact h.trans_le (not_lt.1 fun h' => co ⟨h, h'⟩)

/-- Drill `dev.nt.places.approximation.who-pays/seven-over-360`. The sizes of `7/360` at `2`, `3`, `5`
and `11` are `8`, `9`, `5` and `1`. The denominator is `2 ^ 3 * 3 ^ 2 * 5`, and the size at `7` is
`1/7`. -/
theorem seven_over_360 :
    (padicNorm 2 (7 / 360) = 8 ∧ padicNorm 3 (7 / 360) = 9 ∧ padicNorm 5 (7 / 360) = 5 ∧
      padicNorm 11 (7 / 360) = 1) ∧
    360 = 2 ^ 3 * 3 ^ 2 * 5 ∧ padicNorm 7 (7 / 360) = 1 / 7 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by norm_num, ?_⟩
  · rw [size_eq 2 _ (-3) 7 45 (by decide) (by decide) (by norm_num)]; norm_num
  · rw [size_eq 3 _ (-2) 7 40 (by decide) (by decide) (by norm_num)]; norm_num
  · rw [size_eq 5 _ (-1) 7 72 (by decide) (by decide) (by norm_num)]; norm_num
  · rw [size_eq 11 _ 0 7 360 (by decide) (by decide) (by norm_num)]; norm_num
  · rw [size_eq 7 _ 1 1 360 (by decide) (by decide) (by norm_num)]; norm_num

/-! ### Which number does it? -/

/-- The four conditions of the drill: large at `3`, small at `2`, at `5` and in the usual sense. -/
def LargeOnlyAtThree (c : ℚ) : Prop :=
  1 < padicNorm 3 c ∧ padicNorm 2 c < 1 ∧ padicNorm 5 c < 1 ∧ |c| < 1

/-- Drill `dev.nt.places.approximation.who-pays/large-only-at-three`. `10/27` and `20/81` satisfy the
four conditions; `10/3`, `1/3` and `10/9` do not. In general a fraction in lowest terms satisfies them
exactly if `3` divides the denominator, `2` and `5` divide the numerator, and its usual size is less
than `1`. `10/3` and `10/9` satisfy the first three conditions, but are greater than `1`; and the sizes
of `1/3` at `2` and `5` are exactly `1`. The last part is what the note says: if the size of `c` at a
prime is `1`, then so is that of each power, and `x = c ^ n / (1 + c ^ n)` is close neither to `0` nor
to `1` at this prime, since the sizes of `x` and of `1 - x` are at least `1`. -/
theorem large_only_at_three :
    (¬ LargeOnlyAtThree (10 / 3) ∧ LargeOnlyAtThree (10 / 27) ∧ ¬ LargeOnlyAtThree (1 / 3) ∧
      LargeOnlyAtThree (20 / 81) ∧ ¬ LargeOnlyAtThree (10 / 9)) ∧
    (∀ c : ℚ, LargeOnlyAtThree c ↔ 3 ∣ c.den ∧ 2 ∣ c.num ∧ 5 ∣ c.num ∧ |c| < 1) ∧
    (∀ c ∈ ({10 / 3, 10 / 9} : Set ℚ),
      1 < padicNorm 3 c ∧ padicNorm 2 c < 1 ∧ padicNorm 5 c < 1 ∧ 1 < c) ∧
    (padicNorm 2 (1 / 3) = 1 ∧ padicNorm 5 (1 / 3) = 1) ∧
    (∀ (p : ℕ) (_ : p.Prime) (c : ℚ) (n : ℕ), padicNorm p c = 1 →
      padicNorm p (c ^ n) = 1 ∧ (1 + c ^ n ≠ 0 →
        1 ≤ padicNorm p (c ^ n / (1 + c ^ n)) ∧ 1 ≤ padicNorm p (1 - c ^ n / (1 + c ^ n)))) := by
  have key : ∀ c : ℚ, LargeOnlyAtThree c ↔ 3 ∣ c.den ∧ 2 ∣ c.num ∧ 5 ∣ c.num ∧ |c| < 1 := by
    intro c
    unfold LargeOnlyAtThree
    rw [(size_lowest_terms 3 c).1, (size_lowest_terms 2 c).2, (size_lowest_terms 5 c).2]
    rfl
  have h2 : padicNorm 2 (1 / 3) = 1 := by
    rw [size_eq 2 _ 0 1 3 (by decide) (by decide) (by norm_num)]; norm_num
  have h5 : padicNorm 5 (1 / 3) = 1 := by
    rw [size_eq 5 _ 0 1 3 (by decide) (by decide) (by norm_num)]; norm_num
  refine ⟨⟨fun h => ?_, ?_, fun h => ?_, ?_, fun h => ?_⟩, key, ?_, ⟨h2, h5⟩, ?_⟩
  · have := h.2.2.2
    norm_num [abs_of_pos] at this
  · rw [key]; norm_num [abs_of_pos]
  · exact h.2.1.ne h2
  · rw [key]; norm_num [abs_of_pos]
  · have := h.2.2.2
    norm_num [abs_of_pos] at this
  · intro c hc
    rw [(size_lowest_terms 3 c).1, (size_lowest_terms 2 c).2, (size_lowest_terms 5 c).2]
    rcases hc with rfl | rfl <;> norm_num
  · intro p hp c n hc
    have : Fact p.Prime := ⟨hp⟩
    have hn : padicNorm p (c ^ n) = 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, padicNorm.mul, ih, hc, one_mul]
    refine ⟨hn, fun h0 => ?_⟩
    have hs : padicNorm p (1 + c ^ n) ≤ 1 := by
      simpa [hn] using padicNorm.nonarchimedean (p := p) (q := 1) (r := c ^ n)
    have hpos : 0 < padicNorm p (1 + c ^ n) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero h0).symm
    have e : 1 - c ^ n / (1 + c ^ n) = 1 / (1 + c ^ n) := by field_simp; ring
    rw [e, padicNorm.div, padicNorm.div, hn, padicNorm.one]
    exact ⟨(one_le_div hpos).2 hs, (one_le_div hpos).2 hs⟩

/-! ### What is left to pay -/

/-- If no size of a fraction `x ≠ 0` is larger than `1`, the usual one included, then all are `1`. -/
theorem all_one {x : ℚ} (hx : x ≠ 0) (h0 : |x| ≤ 1) (h : ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) :
    |x| = 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x = 1 := by
  obtain ⟨S, hS, -, hprod⟩ := Arche.Lessons.Padic.ProductFormula.formula x hx
  have h1 : ∏ p ∈ S, padicNorm p x ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => padicNorm.nonneg _) fun p hp => h p (hS p hp)
  have hx1 : |x| = 1 := by
    refine le_antisymm h0 ?_
    rw [← hprod]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  refine ⟨hx1, fun p hp => ?_⟩
  rcases (abs_eq zero_le_one).1 hx1 with rfl | rfl <;> simp

/-- A positive fraction is determined by its sizes at all primes. -/
theorem eq_of_sizes {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → padicNorm p x = padicNorm p y) : x = y := by
  have hz : 0 < x / y := div_pos hx hy
  obtain ⟨S, hS, -, hprod⟩ := Arche.Lessons.Padic.ProductFormula.formula (x / y) hz.ne'
  have h1 : ∏ p ∈ S, padicNorm p (x / y) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have : Fact p.Prime := ⟨hS p hp⟩
    rw [padicNorm.div, h p (hS p hp), div_self (padicNorm.ne_zero hy.ne')]
  rw [h1, mul_one, abs_of_pos hz, div_eq_one_iff_eq hy.ne'] at hprod
  exact hprod

/-- Drill `dev.nt.places.approximation.who-pays/last-size`. A fraction is positive with the sizes
`1/8`, `9`, `1/25` at `2`, `3`, `5` and the size `1` at all other primes exactly if it is `200/9`, whose
numerator and denominator in lowest terms are `200` and `9`. It is `2 ^ 3 * 3 ^ (-2) * 5 ^ 2`; the
product of the three sizes is `9/200`, and the usual size is one divided by it. In general the sizes at
all primes determine a positive fraction. -/
theorem last_size :
    (∀ x : ℚ, (0 < x ∧ padicNorm 2 x = 1 / 8 ∧ padicNorm 3 x = 9 ∧ padicNorm 5 x = 1 / 25 ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → padicNorm p x = 1) ↔ x = 200 / 9) ∧
    ((200 / 9 : ℚ).num = 200 ∧ (200 / 9 : ℚ).den = 9) ∧
    ((1 / 8 : ℚ) = 2 ^ (-3 : ℤ) ∧ (9 : ℚ) = 3 ^ (2 : ℤ) ∧ (1 / 25 : ℚ) = 5 ^ (-2 : ℤ) ∧
      (2 : ℚ) ^ (3 : ℤ) * 3 ^ (-2 : ℤ) * 5 ^ (2 : ℤ) = 200 / 9) ∧
    ((1 / 8 : ℚ) * 9 * (1 / 25) = 9 / 200 ∧ |(200 / 9 : ℚ)| = 1 / (9 / 200)) ∧
    (∀ x y : ℚ, 0 < x → 0 < y → (∀ p : ℕ, p.Prime → padicNorm p x = padicNorm p y) → x = y) := by
  have h2 : padicNorm 2 (200 / 9) = 1 / 8 := by
    rw [size_eq 2 _ 3 25 9 (by decide) (by decide) (by norm_num)]; norm_num
  have h3 : padicNorm 3 (200 / 9) = 9 := by
    rw [size_eq 3 _ (-2) 200 1 (by decide) (by decide) (by norm_num)]; norm_num
  have h5 : padicNorm 5 (200 / 9) = 1 / 25 := by
    rw [size_eq 5 _ 2 8 9 (by decide) (by decide) (by norm_num)]; norm_num
  have ho : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → padicNorm p (200 / 9) = 1 := by
    intro p hp n2 n3 n5
    have : Fact p.Prime := ⟨hp⟩
    have a : ¬ p ∣ 200 := by
      rw [show 200 = 2 ^ 3 * 5 ^ 2 by norm_num, hp.dvd_mul]
      rintro (h | h)
      · exact n2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
      · exact n5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h))
    have b : ¬ p ∣ 9 := by
      rw [show 9 = 3 ^ 2 by norm_num]
      exact fun h => n3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
    rw [size_eq p _ 0 200 9 (by exact_mod_cast a) (by exact_mod_cast b) (by norm_num)]
    simp
  refine ⟨fun x => ⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_,
    fun x y hx hy h => eq_of_sizes hx hy h⟩
  · rintro ⟨hx, a2, a3, a5, ao⟩
    refine eq_of_sizes hx (by norm_num) fun p hp => ?_
    by_cases n2 : p = 2
    · subst n2; rw [a2, h2]
    by_cases n3 : p = 3
    · subst n3; rw [a3, h3]
    by_cases n5 : p = 5
    · subst n5; rw [a5, h5]
    rw [ao p hp n2 n3 n5, ho p hp n2 n3 n5]
  · rintro rfl
    exact ⟨by norm_num, h2, h3, h5, ho⟩
  · norm_num [abs_of_pos]

/-- The product of all primes less than `100`. -/
def P : ℕ := ∏ p ∈ Nat.primesBelow 100, p

/-- Drill `dev.nt.places.approximation.who-pays/which-wishes`. The first, the fourth and the fifth wish
are fulfilled by no fraction `x ≠ 0`; the second and the third are fulfilled by some. The rest is the
explanation: the sizes different from `1` are finitely many, and the product of all sizes is `1`; if no
size is larger than `1`, then all of them are `1`; the second wish is fulfilled by the product of all
primes less than `100`, divided by any power of `101` that is larger, and there is such a power; the third is
fulfilled by `1`; and beyond every bound there is a prime at which the size of `x` is `1`. -/
theorem which_wishes :
    ((¬ ∃ x : ℚ, x ≠ 0 ∧ |x| < 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x < 1) ∧
      (∃ x : ℚ, x ≠ 0 ∧ |x| < 1 ∧ ∀ p : ℕ, p.Prime → p < 100 → padicNorm p x < 1) ∧
      (∃ x : ℚ, x ≠ 0 ∧ |x| ≤ 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) ∧
      (¬ ∃ x : ℚ, x ≠ 0 ∧ |x| < 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) ∧
      (¬ ∃ x : ℚ, x ≠ 0 ∧ 1 < |x| ∧ ∀ p : ℕ, p.Prime → 1 < padicNorm p x)) ∧
    (∀ x : ℚ, x ≠ 0 → ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p : ℕ, p.Prime → p ∉ S → padicNorm p x = 1) ∧ |x| * ∏ p ∈ S, padicNorm p x = 1) ∧
    (∀ x : ℚ, x ≠ 0 → |x| ≤ 1 → (∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) →
      |x| = 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p x = 1) ∧
    ((∃ k : ℕ, P < 101 ^ k) ∧ ∀ k : ℕ, P < 101 ^ k →
      (P / 101 ^ k : ℚ) ≠ 0 ∧ |(P / 101 ^ k : ℚ)| < 1 ∧
        ∀ p : ℕ, p.Prime → p < 100 → padicNorm p (P / 101 ^ k) < 1) ∧
    (|(1 : ℚ)| ≤ 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p 1 ≤ 1) ∧
    (∀ x : ℚ, x ≠ 0 → ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ padicNorm p x = 1) := by
  have hP : 0 < P := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos
  have big : ∃ k : ℕ, P < 101 ^ k := pow_unbounded_of_one_lt P (by norm_num)
  have second : ∀ k : ℕ, P < 101 ^ k →
      (P / 101 ^ k : ℚ) ≠ 0 ∧ |(P / 101 ^ k : ℚ)| < 1 ∧
        ∀ p : ℕ, p.Prime → p < 100 → padicNorm p (P / 101 ^ k) < 1 := by
    intro k hk
    have hP' : (0 : ℚ) < P := by exact_mod_cast hP
    have hk' : (P : ℚ) < 101 ^ k := by exact_mod_cast hk
    have hpos : (0 : ℚ) < P / 101 ^ k := by positivity
    refine ⟨hpos.ne', ?_, fun p hp h100 => ?_⟩
    · rw [abs_of_pos hpos, div_lt_one (by positivity)]
      exact hk'
    · have : Fact p.Prime := ⟨hp⟩
      have hd : padicNorm p ((101 : ℚ) ^ k) = 1 := by
        have : ¬ p ∣ 101 ^ k := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 101)).1
            (hp.dvd_of_dvd_pow h)
          omega
        exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) (101 ^ k)).2 this
      rw [padicNorm.div, hd, div_one, padicNorm.nat_lt_one_iff]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primesBelow.2 ⟨h100, hp⟩)
  have one : |(1 : ℚ)| ≤ 1 ∧ ∀ p : ℕ, p.Prime → padicNorm p 1 ≤ 1 := by simp
  have far : ∀ x : ℚ, x ≠ 0 → ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ padicNorm p x = 1 := by
    intro x hx n
    obtain ⟨S, -, hS, -⟩ := Arche.Lessons.Padic.ProductFormula.formula x hx
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + S.sup id + 1)
    refine ⟨p, by omega, hpp, hS p hpp fun h => ?_⟩
    have : p ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  refine ⟨⟨?_, ?_, ⟨1, one_ne_zero, one⟩, ?_, ?_⟩,
    Arche.Lessons.Padic.ProductFormula.formula, fun x hx h0 h => all_one hx h0 h,
    ⟨big, second⟩, one, far⟩
  · rintro ⟨x, hx, h0, h⟩
    exact h0.ne (all_one hx h0.le fun p hp => (h p hp).le).1
  · obtain ⟨k, hk⟩ := big
    exact ⟨_, second k hk⟩
  · rintro ⟨x, hx, h0, h⟩
    exact h0.ne (all_one hx h0.le h).1
  · rintro ⟨x, hx, -, h⟩
    obtain ⟨p, -, hp, h1⟩ := far x hx 0
    exact (h p hp).ne' h1

/-! ### Is it a size? -/

/-- An absolute value on the fractions: never negative, `0` exactly at `0`, with the rule for products
and the rule for sums. -/
structure IsSize (f : ℚ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  zero_iff : ∀ x, f x = 0 ↔ x = 0
  mul : ∀ x y, f (x * y) = f x * f y
  add : ∀ x y, f (x + y) ≤ f x + f y

/-- Drill `dev.nt.places.approximation.who-pays/which-are-sizes`. The root of the usual size and the
square of the size at `2` are absolute values; the square of the usual size, the product of the sizes
at `2` and `3`, and the larger of these two are not. The rest is the explanation: the values that break
a rule, `√(a + b) ≤ √a + √b`, and the strong inequality for the size at `2` and for its square. The
usual size and the size at each prime are absolute values. -/
theorem which_are_sizes :
    (¬ IsSize (fun x => ((|x| : ℚ) : ℝ) ^ 2) ∧
      IsSize (fun x => √((|x| : ℚ) : ℝ)) ∧
      IsSize (fun x => (padicNorm 2 x : ℝ) ^ 2) ∧
      ¬ IsSize (fun x => (padicNorm 2 x : ℝ) * (padicNorm 3 x : ℝ)) ∧
      ¬ IsSize (fun x => max (padicNorm 2 x : ℝ) (padicNorm 3 x : ℝ))) ∧
    (|(1 + 1 : ℚ)| ^ 2 = 4 ∧ (4 : ℚ) > |1| ^ 2 + |1| ^ 2) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b) ∧
    ((∀ x y : ℚ, padicNorm 2 (x + y) ≤ max (padicNorm 2 x) (padicNorm 2 y)) ∧
      ∀ x y : ℚ, padicNorm 2 (x + y) ^ 2 ≤ max (padicNorm 2 x ^ 2) (padicNorm 2 y ^ 2)) ∧
    (padicNorm 2 2 * padicNorm 3 2 = 1 / 2 ∧ padicNorm 2 3 * padicNorm 3 3 = 1 / 3 ∧
      padicNorm 2 (2 + 3) * padicNorm 3 (2 + 3) = 1) ∧
    (max (padicNorm 2 2) (padicNorm 3 2) = 1 ∧ max (padicNorm 2 3) (padicNorm 3 3) = 1 ∧
      max (padicNorm 2 (2 * 3)) (padicNorm 3 (2 * 3)) = 1 / 2) ∧
    (IsSize (fun x => ((|x| : ℚ) : ℝ)) ∧
      ∀ p : ℕ, p.Prime → IsSize (fun x => (padicNorm p x : ℝ))) := by
  have a22 : padicNorm 2 2 = 1 / 2 := by
    rw [size_eq 2 _ 1 1 1 (by decide) (by decide) (by norm_num)]; norm_num
  have a32 : padicNorm 3 2 = 1 := by
    rw [size_eq 3 _ 0 2 1 (by decide) (by decide) (by norm_num)]; norm_num
  have a23 : padicNorm 2 3 = 1 := by
    rw [size_eq 2 _ 0 3 1 (by decide) (by decide) (by norm_num)]; norm_num
  have a33 : padicNorm 3 3 = 1 / 3 := by
    rw [size_eq 3 _ 1 1 1 (by decide) (by decide) (by norm_num)]; norm_num
  have a25 : padicNorm 2 (2 + 3) = 1 := by
    rw [size_eq 2 _ 0 5 1 (by decide) (by decide) (by norm_num)]; norm_num
  have a35 : padicNorm 3 (2 + 3) = 1 := by
    rw [size_eq 3 _ 0 5 1 (by decide) (by decide) (by norm_num)]; norm_num
  have root : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := by
    intro a b ha hb
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have strong2 : ∀ x y : ℚ,
      padicNorm 2 (x + y) ^ 2 ≤ max (padicNorm 2 x ^ 2) (padicNorm 2 y ^ 2) := by
    intro x y
    have h0 := padicNorm.nonneg (p := 2) (x + y)
    rcases le_max_iff.1 (padicNorm.nonarchimedean (p := 2) (q := x) (r := y)) with h | h
    · exact le_max_of_le_left (pow_le_pow_left₀ h0 h 2)
    · exact le_max_of_le_right (pow_le_pow_left₀ h0 h 2)
  have usual : IsSize (fun x => ((|x| : ℚ) : ℝ)) := by
    refine ⟨fun x => by positivity, fun x => by simp, fun x y => ?_, fun x y => ?_⟩
    · rw [abs_mul]; push_cast; rfl
    · exact_mod_cast abs_add_le x y
  have atPrime : ∀ p : ℕ, p.Prime → IsSize (fun x => (padicNorm p x : ℝ)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun x => by exact_mod_cast padicNorm.nonneg x, fun x => ?_, fun x y => ?_,
      fun x y => by exact_mod_cast padicNorm.triangle_ineq x y⟩
    · rw [Rat.cast_eq_zero]
      exact ⟨padicNorm.zero_of_padicNorm_eq_zero, fun h => by rw [h, padicNorm.zero]⟩
    · rw [padicNorm.mul]; push_cast; rfl
  refine ⟨⟨fun h => ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩, by norm_num, root,
    ⟨fun x y => padicNorm.nonarchimedean, strong2⟩, ?_, ?_, usual, atPrime⟩
  · have := h.add 1 1
    norm_num at this
  · refine ⟨fun x => Real.sqrt_nonneg _, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
    · rw [Real.sqrt_eq_zero (usual.nonneg x)]; exact usual.zero_iff x
    · rw [usual.mul x y, Real.sqrt_mul (usual.nonneg x)]
    · exact (Real.sqrt_le_sqrt (usual.add x y)).trans (root _ _ (usual.nonneg x) (usual.nonneg y))
  · have s := atPrime 2 Nat.prime_two
    refine ⟨fun x => sq_nonneg _, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
    · rw [sq_eq_zero_iff]; exact s.zero_iff x
    · rw [s.mul x y, mul_pow]
    · have := (strong2 x y).trans (max_le_add_of_nonneg (sq_nonneg _) (sq_nonneg _))
      exact_mod_cast this
  · have := h.add 2 3
    simp only [a22, a32, a23, a33, a25, a35] at this
    norm_num at this
  · have := h.mul 2 3
    simp only [padicNorm.mul, a22, a32, a23, a33] at this
    norm_num at this
  · rw [a22, a32, a23, a33, a25, a35]; norm_num
  · rw [padicNorm.mul, padicNorm.mul, a22, a32, a23, a33]; norm_num

/-! ### Which fraction is it? -/

open Arche.Lessons.Padic.Expansion in
/-- If the digits `d` to the left of the last `k` are again `d`, and the last `k` digits are worth `a`,
then the number `s` satisfies `s = a + p ^ k * s`. -/
theorem period {p : ℕ} [Fact p.Prime] (d : ℕ → Fin p) (k : ℕ) (h : ∀ i, d (i + k) = d i) :
    Summable (fun i => ((d i).val : ℚ_[p]) * (p : ℚ_[p]) ^ i) ∧
    ∑' i, ((d i).val : ℚ_[p]) * (p : ℚ_[p]) ^ i =
      (∑ i ∈ Finset.range k, (d i).val * p ^ i : ℕ) +
        (p : ℚ_[p]) ^ k * ∑' i, ((d i).val : ℚ_[p]) * (p : ℚ_[p]) ^ i := by
  constructor
  · apply Summable.of_norm_bounded (summable_geometric_of_lt_one
      (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity)
      (by simpa using Padic.norm_int_le_one (p := p) (d n).val)
  · have hs : shift d k = d := funext h
    have := splitAtN d k
    rw [hs] at this
    exact this

/-- The digits of `… 121212` in base `3`, from the right: `2, 1, 2, 1, …`. -/
def twoOne (i : ℕ) : Fin 3 := if i % 2 = 0 then 2 else 1

/-- The digits of `… 010101` in base `2`, from the right: `1, 0, 1, 0, …`. -/
def oneZero (i : ℕ) : Fin 2 := if i % 2 = 0 then 1 else 0

/-- Drill `dev.nt.places.approximation.who-pays/repeat-to-fraction`. The three sums converge in the
`5`-adic, `3`-adic and `2`-adic numbers. For their values `s` we have `2s = -1`, `8s = -5` and
`3s = -1`. The equations of the explanation hold: `s = 2 + 5s`, `s = 5 + 9s` and `s = 1 + 4s`. -/
theorem repeat_to_fraction :
    let s₅ : ℚ_[5] := ∑' i : ℕ, ((2 : Fin 5).val : ℚ_[5]) * (5 : ℕ) ^ i
    let s₃ : ℚ_[3] := ∑' i : ℕ, ((twoOne i).val : ℚ_[3]) * (3 : ℕ) ^ i
    let s₂ : ℚ_[2] := ∑' i : ℕ, ((oneZero i).val : ℚ_[2]) * (2 : ℕ) ^ i
    (2 * s₅ = -1 ∧ 8 * s₃ = -5 ∧ 3 * s₂ = -1) ∧
    (Summable (fun i : ℕ => ((2 : Fin 5).val : ℚ_[5]) * (5 : ℕ) ^ i) ∧
      Summable (fun i : ℕ => ((twoOne i).val : ℚ_[3]) * (3 : ℕ) ^ i) ∧
      Summable (fun i : ℕ => ((oneZero i).val : ℚ_[2]) * (2 : ℕ) ^ i)) ∧
    (s₅ = 2 + 5 * s₅ ∧ s₃ = 5 + 9 * s₃ ∧ s₂ = 1 + 4 * s₂) := by
  intro s₅ s₃ s₂
  obtain ⟨c5, e5⟩ := period (p := 5) (fun _ => 2) 1 (fun _ => rfl)
  obtain ⟨c3, e3⟩ := period (p := 3) twoOne 2 (fun i => by simp [twoOne])
  obtain ⟨c2, e2⟩ := period (p := 2) oneZero 2 (fun i => by simp [oneZero])
  have f5 : s₅ = 2 + 5 * s₅ := by
    refine e5.trans ?_
    norm_num [s₅]
  have f3 : s₃ = 5 + 9 * s₃ := by
    refine e3.trans ?_
    norm_num [s₃, Finset.sum_range_succ, twoOne]
  have f2 : s₂ = 1 + 4 * s₂ := by
    refine e2.trans ?_
    norm_num [s₂, Finset.sum_range_succ, oneZero]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨c5, c3, c2⟩, f5, f3, f2⟩
  · linear_combination (-1 / 2 : ℚ_[5]) * f5
  · linear_combination -f3
  · linear_combination -f2

end Arche.Drills.Items.WhoPays
