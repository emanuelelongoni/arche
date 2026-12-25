import Arche.Lessons.First.W8Division.Coins

/-! Certificates for the fixed drills of `dev.nt.division.linear-equation.reached-from-two`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ReachedFromTwo

open Arche.Lessons.First.W8Division.Euclid Arche.Lessons.First.W8Division.Coins

/-- The numbers that are reached from `a` and `b`: all `a x + b y` with integers `x` and `y`. -/
def reached (a b : ℤ) : Set ℤ := {n | ∃ x y : ℤ, a * x + b * y = n}

/-- `reached-from-two/smaller-pair`: the pairs `a + b, b` and `b - 3a, a` reach the same numbers as
`a, b`, for all integers `a` and `b`. The pairs `a + b, a - b` and `2a, b` do not: for `a = b = 1` and
for `a = 1`, `b = 2` they are `2, 0` and `2, 2` and reach the even numbers only, while the old pairs
reach everything. -/
theorem smaller_pair :
    (∀ a b : ℤ, reached (a + b) b = reached a b) ∧
    (¬ ∀ a b : ℤ, reached (a + b) (a - b) = reached a b) ∧
    (∀ a b : ℤ, reached (b - 3 * a) a = reached a b) ∧
    (¬ ∀ a b : ℤ, reached (2 * a) b = reached a b) ∧
    (reached (1 + 1) (1 - 1) = {n | Even n} ∧ reached 1 1 = Set.univ) ∧
    (reached (2 * 1) 2 = {n | Even n} ∧ reached 1 2 = Set.univ) := by
  have e1 : reached (1 + 1) (1 - 1) = {n | Even n} := by
    ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨x, by omega⟩, fun ⟨k, h⟩ => ⟨k, 0, by omega⟩⟩
  have e2 : reached 1 1 = Set.univ := Set.eq_univ_of_forall fun n => ⟨n, 0, by ring⟩
  have e3 : reached (2 * 1) 2 = {n | Even n} := by
    ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨x + y, by omega⟩, fun ⟨k, h⟩ => ⟨k, 0, by omega⟩⟩
  have e4 : reached 1 2 = Set.univ := Set.eq_univ_of_forall fun n => ⟨n, 0, by ring⟩
  have odd : ({n : ℤ | Even n} : Set ℤ) ≠ Set.univ := fun h => by
    obtain ⟨k, hk⟩ : Even (1 : ℤ) := h.symm.subset (Set.mem_univ 1)
    omega
  refine ⟨fun a b => ?_, fun H => ?_, fun a b => ?_, fun H => ?_, ⟨e1, e2⟩, e3, e4⟩
  · ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨x, x + y, by linear_combination h⟩,
      fun ⟨x, y, h⟩ => ⟨x, y - x, by linear_combination h⟩⟩
  · exact odd (e1.symm.trans ((H 1 1).trans e2))
  · ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨y - 3 * x, x, by linear_combination h⟩,
      fun ⟨x, y, h⟩ => ⟨y, x + 3 * y, by linear_combination h⟩⟩
  · exact odd (e3.symm.trans ((H 1 2).trans e4))

/-- `reached-from-two/ledger`: the divisions for `99` and `78`, to the end; the ledger that begins with
`(1, 0)` and `(0, 1)` and follows the quotients `1, 3, 1` has the lines `(1, -1)`, `(-3, 4)` and
`(4, -5)`; these are the coefficients of `21`, `15` and `6`; and the greatest common divisor is `3`. -/
theorem ledger :
    ((99 : ℤ) = 1 * 78 + 21 ∧ (78 : ℤ) = 3 * 21 + 15 ∧ (21 : ℤ) = 1 * 15 + 6 ∧
      (15 : ℤ) = 2 * 6 + 3 ∧ (6 : ℤ) = 2 * 3 + 0) ∧
    (∀ c : ℕ → ℤ × ℤ, c 0 = (1, 0) → c 1 = (0, 1) → c 2 = c 0 - (1 : ℤ) • c 1 →
      c 3 = c 1 - (3 : ℤ) • c 2 → c 4 = c 2 - (1 : ℤ) • c 3 →
      c 2 = (1, -1) ∧ c 3 = (-3, 4) ∧ c 4 = (4, -5)) ∧
    ((21 : ℤ) = 99 * 1 + 78 * -1 ∧ (15 : ℤ) = 99 * -3 + 78 * 4 ∧ (6 : ℤ) = 99 * 4 + 78 * -5) ∧
    IsGcd 99 78 3 := by
  refine ⟨by norm_num, fun c h0 h1 h2 h3 h4 => ?_, by norm_num, isGcd_iff.mpr (by decide)⟩
  have e2 : c 2 = (1, -1) := by rw [h2, h0, h1]; decide
  have e3 : c 3 = (-3, 4) := by rw [h3, h1, e2]; decide
  exact ⟨e2, e3, by rw [h4, e2, e3]; decide⟩

/-- `reached-from-two/two-checks`: both facts hold for `2021` and `1763`. For any two integers in their
place, both facts together prove that the greatest common divisor is `43`, and none of the other three
answers does: `86, 86` has the first and the fourth property, and `13, 6` the second. -/
theorem two_checks :
    -- the facts, and the claim
    ((43 : ℤ) ∣ 2021 ∧ (43 : ℤ) ∣ 1763 ∧ (7 : ℤ) * 2021 - 8 * 1763 = 43 ∧ Nat.Prime 43 ∧
      IsGcd 2021 1763 43) ∧
    -- the first alone
    (¬ ∀ a b : ℤ, 43 ∣ a → 43 ∣ b → IsGcd a b 43) ∧
    -- the second alone; the greatest common divisor may be `1`
    ((¬ ∀ a b : ℤ, 7 * a - 8 * b = 43 → IsGcd a b 43) ∧
      ((7 : ℤ) * 13 - 8 * 6 = 43 ∧ IsGcd 13 6 1)) ∧
    -- both together, and the reason
    ((∀ a b : ℤ, 43 ∣ a → 43 ∣ b → 7 * a - 8 * b = 43 → IsGcd a b 43) ∧
      ∀ a b t : ℤ, 7 * a - 8 * b = 43 → t ∣ a → t ∣ b → t ∣ 43) ∧
    -- a prime that divides both
    (¬ ∀ a b : ℤ, Nat.Prime 43 → 43 ∣ a → 43 ∣ b → IsGcd a b 43) ∧
    -- the notes: `86` may divide both, and `2` divides `4` and `8`
    (IsGcd 86 86 86 ∧ Nat.Prime 2 ∧ (2 : ℤ) ∣ 4 ∧ (2 : ℤ) ∣ 8 ∧ IsGcd 4 8 4) := by
  have reason : ∀ a b t : ℤ, 7 * a - 8 * b = 43 → t ∣ a → t ∣ b → t ∣ 43 :=
    fun a b t h ha hb => h ▸ dvd_sub (ha.mul_left 7) (hb.mul_left 8)
  have both : ∀ a b : ℤ, 43 ∣ a → 43 ∣ b → 7 * a - 8 * b = 43 → IsGcd a b 43 :=
    fun a b ha hb h => .inr ⟨fun h0 => by omega, ⟨ha, hb⟩,
      fun t ht => Int.le_of_dvd (by norm_num) (reason a b t h ht.1 ht.2)⟩
  have g86 : IsGcd 86 86 86 := isGcd_iff.mpr (by decide)
  have g1 : IsGcd 13 6 1 := isGcd_iff.mpr (by decide)
  have no : ¬ IsGcd 86 86 43 := fun h => absurd (h.unique g86) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
    both _ _ (by norm_num) (by norm_num) (by norm_num)⟩,
    fun H => no (H 86 86 (by norm_num) (by norm_num)),
    ⟨fun H => absurd ((H 13 6 (by norm_num)).unique g1) (by norm_num), by norm_num, g1⟩,
    ⟨both, reason⟩, fun H => no (H 86 86 (by norm_num) (by norm_num) (by norm_num)),
    g86, by norm_num, by norm_num, by norm_num, isGcd_iff.mpr (by decide)⟩

/-- `reached-from-two/next-solution`: `(1, 1)` solves `12x + 18y = 30`. All solutions are
`(1 + 3k, 1 - 2k)`, the next one is `(4, -1)`, and seven have an `x` from `-10` to `10`. The way back
`(18, -12)` is not the shortest: `3` is the smallest positive `u` in a way back `(u, v)`. -/
theorem next_solution :
    (12 : ℤ) * 1 + 18 * 1 = 30 ∧
    -- the next solution: `4` is the smallest `x > 1`, and only `y = -1` goes with it
    IsLeast {x : ℤ | 1 < x ∧ ∃ y : ℤ, 12 * x + 18 * y = 30} 4 ∧
    (∀ y : ℤ, 12 * 4 + 18 * y = 30 ↔ y = -1) ∧
    -- the solutions with `-10 ≤ x ≤ 10`
    {p : ℤ × ℤ | 12 * p.1 + 18 * p.2 = 30 ∧ -10 ≤ p.1 ∧ p.1 ≤ 10}.ncard = 7 ∧
    {x : ℤ | (∃ y : ℤ, 12 * x + 18 * y = 30) ∧ -10 ≤ x ∧ x ≤ 10} = {-8, -5, -2, 1, 4, 7, 10} ∧
    -- the explanation: the greatest common divisor, the ways back to `0`, all solutions
    IsGcd 12 18 6 ∧
    (∀ u v : ℤ, 12 * u + 18 * v = 0 ↔ ∃ k : ℤ, u = 3 * k ∧ v = -2 * k) ∧
    ((12 : ℤ) * 18 + 18 * -12 = 0 ∧ IsLeast {u : ℤ | 0 < u ∧ ∃ v : ℤ, 12 * u + 18 * v = 0} 3) ∧
    (∀ x y : ℤ, 12 * x + 18 * y = 30 ↔ ∃ k : ℤ, x = 1 + 3 * k ∧ y = 1 - 2 * k) := by
  have all : ∀ x y : ℤ, 12 * x + 18 * y = 30 ↔ ∃ k : ℤ, x = 1 + 3 * k ∧ y = 1 - 2 * k :=
    fun x y => ⟨fun h => ⟨(1 - y) / 2, by omega, by omega⟩, fun ⟨k, h1, h2⟩ => by omega⟩
  refine ⟨by norm_num, ⟨⟨by norm_num, -1, by norm_num⟩, ?_⟩, fun y => by omega, ?_, ?_,
    isGcd_iff.mpr (by decide), fun u v => ⟨fun h => ⟨-v / 2, by omega, by omega⟩, ?_⟩,
    ⟨by norm_num, ⟨by norm_num, -2, by norm_num⟩, fun u ⟨hu, v, h⟩ => by omega⟩, all⟩
  · rintro x ⟨hx, y, h⟩
    omega
  · have : {p : ℤ × ℤ | 12 * p.1 + 18 * p.2 = 30 ∧ -10 ≤ p.1 ∧ p.1 ≤ 10} =
        (fun k : ℤ => (1 + 3 * k, 1 - 2 * k)) '' (Finset.Icc (-3 : ℤ) 3 : Finset ℤ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Finset.coe_Icc, Set.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨h, h1, h2⟩
        simp only at h h1 h2
        obtain ⟨k, hk, hk'⟩ := (all x y).mp h
        exact ⟨k, by omega, by omega, by omega⟩
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨(all x y).mpr ⟨k, by omega, by omega⟩, ?_, ?_⟩ <;> simp only <;> omega
    rw [this, Set.ncard_image_of_injective _ fun k l h => by
      simp only [Prod.mk.injEq] at h; omega, Set.ncard_coe_finset]
    decide
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, h⟩, h1, h2⟩
      omega
    · intro h
      exact ⟨⟨(30 - 12 * x) / 18, by omega⟩, by omega, by omega⟩
  · rintro ⟨k, h1, h2⟩
    omega

/-- `reached-from-two/divides-a-product`: the claim is false, by `4 ∣ 2 * 6`. The second line does not
follow from the first. Each later line follows from the lines before it. If `d` is a prime number,
the second line is right, and so is the claim. -/
theorem divides_a_product :
    -- the claim is false
    (¬ ∀ d a b : ℤ, 1 < d → d ∣ a * b → ¬ d ∣ a → d ∣ b) ∧
    -- the second line does not follow
    (¬ ∀ d a b : ℤ, 1 < d → d ∣ a * b → ¬ d ∣ a → Int.gcd d a = 1) ∧
    -- the example
    ((4 : ℤ) ∣ 2 * 6 ∧ ¬ (4 : ℤ) ∣ 2 ∧ ¬ (4 : ℤ) ∣ 6 ∧ IsGcd 4 2 2) ∧
    -- the third, fourth and fifth line follow
    (∀ d a : ℤ, Int.gcd d a = 1 → ∃ x y : ℤ, d * x + a * y = 1) ∧
    (∀ d a b x y : ℤ, d * x + a * y = 1 → b = d * (x * b) + (a * b) * y) ∧
    (∀ d a b x y : ℤ, d ∣ a * b → b = d * (x * b) + (a * b) * y →
      d ∣ d * (x * b) ∧ d ∣ (a * b) * y ∧ d ∣ b) ∧
    -- a prime number
    (∀ p : ℕ, p.Prime → (∀ t : ℕ, t ∣ p → t = 1 ∨ t = p) ∧
      ∀ a b : ℤ, (p : ℤ) ∣ a * b → ¬ (p : ℤ) ∣ a → Int.gcd p a = 1 ∧ (p : ℤ) ∣ b) := by
  refine ⟨fun H => ?_, fun H => ?_, ⟨by norm_num, by norm_num, by norm_num,
    isGcd_iff.mpr (by decide)⟩, fun d a h => bezout_one h,
    fun d a b x y h => by linear_combination (-b) * h, fun d a b x y h hb => ?_, fun p hp => ?_⟩
  · exact absurd (H 4 2 6 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (H 4 2 6 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · have h1 : d ∣ d * (x * b) := dvd_mul_right _ _
    have h2 : d ∣ (a * b) * y := h.mul_right y
    exact ⟨h1, h2, hb ▸ dvd_add h1 h2⟩
  · refine ⟨fun t ht => (Nat.dvd_prime hp).mp ht, fun a b h ha => ?_⟩
    have hc : Int.gcd p a = 1 := by
      rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) a)) with
        h1 | h1
      · exact h1
      · exact absurd (h1 ▸ Int.gcd_dvd_right (p : ℤ) a) ha
    exact ⟨hc, dvd_of_coprime hc h⟩

/-- `reached-from-two/two-coins`: with coins of `7` and `10` the largest amount that cannot be paid is
`53`, there are `27` such amounts from `0` on, and `7` can be paid and `46` cannot. Of `n` and `53 - n`
exactly one can be paid. -/
theorem two_coins :
    IsGreatest {n : ℤ | ¬ Payable 7 10 n} 53 ∧
    {n : ℤ | 0 ≤ n ∧ ¬ Payable 7 10 n}.ncard = 27 ∧
    (Payable 7 10 7 ∧ ¬ Payable 7 10 46) ∧
    -- the explanation
    ((7 : ℤ) * 10 - 7 - 10 = 53 ∧ (53 : ℤ) - 7 = 46) ∧
    (∀ n : ℤ, Payable 7 10 (53 - n) ↔ ¬ Payable 7 10 n) ∧
    Payable 7 10 0 ∧
    (∀ n : ℤ, n < 0 → ¬ Payable 7 10 n) ∧
    ((Finset.Icc (0 : ℤ) 53).card = 54 ∧ ∀ n : ℤ, n ≠ 53 - n) := by
  have hc : Int.gcd 7 10 = 1 := by decide
  have sym : ∀ n : ℤ, Payable 7 10 (53 - n) ↔ ¬ Payable 7 10 n := fun n => by
    simpa using symmetry (a := 7) (b := 10) (by norm_num) (by norm_num) hc n
  have neg : ∀ n : ℤ, n < 0 → ¬ Payable 7 10 n :=
    fun n => not_payable_neg (by norm_num) (by norm_num)
  have h0 : Payable 7 10 0 := ⟨0, 0, le_rfl, le_rfl, by norm_num⟩
  have h7 : Payable 7 10 7 := ⟨1, 0, by norm_num, le_rfl, by norm_num⟩
  refine ⟨⟨?_, fun n hn => ?_⟩, ?_, ⟨h7, ?_⟩, by norm_num, sym, h0, neg, by decide,
    fun n => by omega⟩
  · have := sym 0
    rw [sub_zero] at this
    exact fun h => this.mp h h0
  · by_contra hlt
    exact neg (53 - n) (by omega) ((sym n).mpr hn)
  · have := (count (a := 7) (b := 10) (by norm_num) (by norm_num) hc).2
    omega
  · have := sym 7
    norm_num at this
    exact fun h => this.mp h h7

/-- `reached-from-two/common-divisor`: with stamps of `6` and `10` no odd amount is possible, and the
even amounts from `0` on that cannot be reached are `2, 4, 8, 14`. They are the doubles of `1, 2, 4, 7`,
the amounts that cannot be paid with `3` and `5`. -/
theorem common_divisor :
    (∀ n : ℤ, Odd n → ¬ Payable 6 10 n) ∧
    IsGreatest {n : ℤ | 0 ≤ n ∧ Even n ∧ ¬ Payable 6 10 n} 14 ∧
    {n : ℤ | 0 ≤ n ∧ Even n ∧ ¬ Payable 6 10 n}.ncard = 4 ∧
    -- the explanation
    {n : ℤ | 0 ≤ n ∧ Even n ∧ ¬ Payable 6 10 n} = {2, 4, 8, 14} ∧
    (∀ n : ℤ, Payable 6 10 (2 * n) ↔ Payable 3 5 n) ∧
    Int.gcd 3 5 = 1 ∧
    {n : ℤ | 0 ≤ n ∧ ¬ Payable 3 5 n} = {1, 2, 4, 7} := by
  have half : ∀ n : ℤ, Payable 6 10 (2 * n) ↔ Payable 3 5 n := fun n =>
    ⟨fun ⟨x, y, hx, hy, h⟩ => ⟨x, y, hx, hy, by omega⟩,
      fun ⟨x, y, hx, hy, h⟩ => ⟨x, y, hx, hy, by omega⟩⟩
  have set : {n : ℤ | 0 ≤ n ∧ Even n ∧ ¬ Payable 6 10 n} = {2, 4, 8, 14} := by
    ext n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, ⟨k, rfl⟩, h⟩
      rw [← two_mul, half] at h
      have : k ∈ ({1, 2, 4, 7} : Set ℤ) := three_five ▸ ⟨by omega, h⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      omega
    · intro h
      refine ⟨by omega, ⟨n / 2, by omega⟩, ?_⟩
      rintro ⟨x, y, hx, hy, h'⟩
      omega
  refine ⟨?_, ?_, ?_, set, half, by decide, three_five⟩
  · rintro n ⟨k, hk⟩ ⟨x, y, -, -, h⟩
    omega
  · rw [set]
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega
  · rw [set]
    have : ({2, 4, 8, 14} : Set ℤ) = (({2, 4, 8, 14} : Finset ℤ) : Set ℤ) := by simp
    rw [this, Set.ncard_coe_finset]
    decide

/-- `n` can be paid with coins of the values `a`, `b` and `c`. -/
def Payable₃ (a b c n : ℤ) : Prop :=
  ∃ x y z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ n = a * x + b * y + c * z

/-- `reached-from-two/third-coin`: it is not so for all coins of three different positive values without
a common divisor except `1` and `-1` that half of the amounts from `0` to the largest one that cannot
be paid are impossible. With `3`, `4` and `5` only `1` and `2` cannot be paid, two of the three amounts
`0, 1, 2`. With `4`, `5` and `6` exactly `1, 2, 3, 7` cannot be paid, half of the eight amounts from `0`
to `7`. And for any two coprime values larger than `1` there is a largest amount `m` that cannot be
paid, it is not negative, and exactly half of the amounts from `0` to `m` cannot be paid. -/
theorem third_coin :
    (¬ ∀ a b c : ℤ, 1 ≤ a → a < b → b < c →
      (∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t = 1 ∨ t = -1) →
      ∀ m : ℤ, IsGreatest {n : ℤ | 0 ≤ n ∧ ¬ Payable₃ a b c n} m →
        2 * {n : ℤ | (0 ≤ n ∧ n ≤ m) ∧ ¬ Payable₃ a b c n}.ncard = (Finset.Icc 0 m).card) ∧
    (∀ t : ℤ, t ∣ 3 → t ∣ 4 → t ∣ 5 → t = 1 ∨ t = -1) ∧
    {n : ℤ | 0 ≤ n ∧ ¬ Payable₃ 3 4 5 n} = {1, 2} ∧
    {n : ℤ | (0 ≤ n ∧ n ≤ 2) ∧ ¬ Payable₃ 3 4 5 n}.ncard = 2 ∧
    (Finset.Icc (0 : ℤ) 2).card = 3 ∧
    -- the remark on `4, 5, 6`
    ((∀ t : ℤ, t ∣ 4 → t ∣ 5 → t ∣ 6 → t = 1 ∨ t = -1) ∧
      {n : ℤ | 0 ≤ n ∧ ¬ Payable₃ 4 5 6 n} = {1, 2, 3, 7} ∧
      {n : ℤ | (0 ≤ n ∧ n ≤ 7) ∧ ¬ Payable₃ 4 5 6 n}.ncard = 4 ∧
      (Finset.Icc (0 : ℤ) 7).card = 2 * 4) ∧
    -- two kinds of coins with coprime values larger than `1`
    (∀ a b : ℤ, 1 < a → 1 < b → Int.gcd a b = 1 →
      ∃ m : ℤ, 0 ≤ m ∧ IsGreatest {n : ℤ | ¬ Payable a b n} m ∧
        2 * {n : ℤ | (0 ≤ n ∧ n ≤ m) ∧ ¬ Payable a b n}.ncard = (Finset.Icc 0 m).card) := by
  have unit : ∀ t : ℤ, t ∣ 3 → t ∣ 4 → t ∣ 5 → t = 1 ∨ t = -1 := fun t h3 h4 _ =>
    Int.isUnit_iff.mp (isUnit_of_dvd_one (by simpa using dvd_sub h4 h3))
  have set : {n : ℤ | 0 ≤ n ∧ ¬ Payable₃ 3 4 5 n} = {1, 2} := by
    ext n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h⟩
      by_contra hn
      have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · exact h ⟨n / 3, 0, 0, by omega, by omega, by omega, by omega⟩
      · exact h ⟨(n - 4) / 3, 1, 0, by omega, by omega, by omega, by omega⟩
      · exact h ⟨(n - 5) / 3, 0, 1, by omega, by omega, by omega, by omega⟩
    · intro hn
      refine ⟨by omega, ?_⟩
      rintro ⟨x, y, z, hx, hy, hz, h⟩
      omega
  have two : {n : ℤ | (0 ≤ n ∧ n ≤ 2) ∧ ¬ Payable₃ 3 4 5 n}.ncard = 2 := by
    have : {n : ℤ | (0 ≤ n ∧ n ≤ 2) ∧ ¬ Payable₃ 3 4 5 n} = {1, 2} := by
      rw [← set]
      ext n
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have : n ∈ ({1, 2} : Set ℤ) := set ▸ h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      omega
    rw [this, Set.ncard_pair (by norm_num)]
  have unit' : ∀ t : ℤ, t ∣ 4 → t ∣ 5 → t ∣ 6 → t = 1 ∨ t = -1 := fun t h4 h5 _ =>
    Int.isUnit_iff.mp (isUnit_of_dvd_one (by simpa using dvd_sub h5 h4))
  have set' : {n : ℤ | 0 ≤ n ∧ ¬ Payable₃ 4 5 6 n} = {1, 2, 3, 7} := by
    ext n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h⟩
      by_contra hn
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · exact h ⟨n / 4, 0, 0, by omega, by omega, by omega, by omega⟩
      · exact h ⟨(n - 5) / 4, 1, 0, by omega, by omega, by omega, by omega⟩
      · exact h ⟨(n - 6) / 4, 0, 1, by omega, by omega, by omega, by omega⟩
      · exact h ⟨(n - 11) / 4, 1, 1, by omega, by omega, by omega, by omega⟩
    · intro hn
      refine ⟨by omega, ?_⟩
      rintro ⟨x, y, z, hx, hy, hz, h⟩
      omega
  have four : {n : ℤ | (0 ≤ n ∧ n ≤ 7) ∧ ¬ Payable₃ 4 5 6 n}.ncard = 4 := by
    have : {n : ℤ | (0 ≤ n ∧ n ≤ 7) ∧ ¬ Payable₃ 4 5 6 n} = (({1, 2, 3, 7} : Finset ℤ) : Set ℤ) := by
      push_cast
      rw [← set']
      ext n
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have : n ∈ ({1, 2, 3, 7} : Set ℤ) := set' ▸ h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      omega
    rw [this, Set.ncard_coe_finset]
    decide
  refine ⟨fun H => ?_, unit, set, two, by decide, ⟨unit', set', four, by decide⟩,
    fun a b ha hb hc => ?_⟩
  rotate_left
  · have ha' : 1 ≤ a := ha.le
    have hb' : 1 ≤ b := hb.le
    have e : (a - 1) * (b - 1) = a * b - a - b + 1 := by ring
    have pos : 0 < (a - 1) * (b - 1) := mul_pos (by omega) (by omega)
    have top : ∀ n : ℤ, ¬ Payable a b n → n ≤ a * b - a - b := fun n hn => by
      by_contra hlt
      exact hn (large_payable ha' hb' hc (by omega))
    refine ⟨a * b - a - b, by omega, ⟨partner_not_payable ha' hb' hc, top⟩, ?_⟩
    have same : {n : ℤ | (0 ≤ n ∧ n ≤ a * b - a - b) ∧ ¬ Payable a b n} =
        {n : ℤ | 0 ≤ n ∧ ¬ Payable a b n} :=
      Set.ext fun n => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, top n h.2⟩, h.2⟩⟩
    have half := (count ha' hb' hc).2
    rw [same, Int.card_Icc]
    omega
  have := H 3 4 5 (by norm_num) (by norm_num) (by norm_num) unit 2 (by
    rw [set]
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega)
  rw [two] at this
  exact absurd this (by decide)

end Arche.Drills.Items.ReachedFromTwo
