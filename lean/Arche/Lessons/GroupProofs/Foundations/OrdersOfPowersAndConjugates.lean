import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The exponent criterion, orders of powers, orders of conjugates

`orderOf g` is the least positive exponent of `g`, and is `0` when `g` has infinite order. From
Mathlib we take only this definition (that `orderOf g` is an exponent, that no smaller positive number
is one, and that `orderOf g = 0` means that there is none), and the laws of exponents.
-/

namespace Arche.Lessons.GroupProofs.Foundations.OrdersOfPowersAndConjugates

variable {G : Type*} [Group G]

/-- An exponent that is least among the positive ones is the order. -/
theorem order_eq_of_least {x : G} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1)
    (least : ∀ m : ℕ, 0 < m → x ^ m = 1 → n ≤ m) : orderOf x = n :=
  le_antisymm (orderOf_le_of_pow_eq_one hn h)
    (least _ (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h⟩))
      (pow_orderOf_eq_one x))

/-! ### The criterion -/

/-- `grp.foundations.order-of-element.proof-divide-by-the-least-exponent`: divide `k` by the least
positive exponent; the remainder is an exponent, so it is `0`. In infinite order one of `k`, `-k`
would be a positive exponent. -/
theorem exponent_criterion (g : G) :
    (∀ n : ℕ, 0 < n → orderOf g = n → ∀ k : ℤ, g ^ k = 1 ↔ (n : ℤ) ∣ k) ∧
      (orderOf g = 0 → ∀ k : ℤ, g ^ k = 1 ↔ k = 0) := by
  constructor
  · intro n hn ho k
    have hgn : g ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← ho, pow_orderOf_eq_one]
    constructor
    · intro hk
      have hnz : (0 : ℤ) < n := by exact_mod_cast hn
      have hr0 : 0 ≤ k % n := Int.emod_nonneg _ hnz.ne'
      have hrn : k % n < n := Int.emod_lt_of_pos _ hnz
      have split : k % n = k + n * -(k / n) := by
        have := Int.mul_ediv_add_emod k n
        linarith
      have hr : g ^ (k % n) = 1 := by
        rw [split, zpow_add, zpow_mul, hk, hgn, one_zpow, mul_one]
      obtain ⟨r, hrr⟩ := Int.eq_ofNat_of_zero_le hr0
      rw [hrr, zpow_natCast] at hr
      have hz : r = 0 := by
        by_contra hne
        have := orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero hne) hr
        omega
      exact Int.dvd_of_emod_eq_zero (by rw [hrr, hz]; rfl)
    · rintro ⟨q, rfl⟩
      rw [zpow_mul, hgn, one_zpow]
  · intro ho k
    have none := orderOf_eq_zero_iff'.mp ho
    constructor
    · intro hk
      have hneg : g ^ (-k) = 1 := by rw [zpow_neg, hk, inv_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        rw [hm, zpow_natCast] at hneg
        exact none m (by omega) hneg
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h.le
        rw [hm, zpow_natCast] at hk
        exact none m (by omega) hk
    · rintro rfl
      exact zpow_zero g

/-- Two powers agree exactly when the difference of the exponents is an exponent. -/
theorem powers_eq_iff (g : G) (i j : ℤ) : g ^ i = g ^ j ↔ g ^ (i - j) = 1 := by
  rw [zpow_sub, mul_inv_eq_one]

/-- In infinite order an equation between powers is an equation between exponents. -/
theorem exponents_eq {g : G} (hg : orderOf g = 0) {i j : ℤ} (h : g ^ i = g ^ j) : i = j := by
  have := ((exponent_criterion g).2 hg _).mp ((powers_eq_iff g i j).mp h)
  omega

/-! ### The order of a power -/

/-- `grp.foundations.order-of-power.proof-solve-the-divisibility`: with `n = d n'` and `k = d k'`
the exponents of `g ^ k` are exactly the multiples of `n'`; the consequences are read off, and the
infinite case is the infinite criterion. -/
theorem order_of_power (g : G) (k : ℤ) :
    (∀ n : ℕ, 0 < n → orderOf g = n →
      orderOf (g ^ k) = n / Int.gcd n k ∧ orderOf (g ^ k) ∣ n ∧
      (orderOf (g ^ k) = n ↔ Int.gcd n k = 1) ∧
      ∀ d : ℕ, 0 < d → d ∣ n → orderOf (g ^ d) = n / d) ∧
    (orderOf g = 0 → k ≠ 0 → orderOf (g ^ k) = 0) := by
  constructor
  · intro n hn ho
    have main : ∀ k : ℤ, orderOf (g ^ k) = n / Int.gcd n k := by
      intro k
      have hd : 0 < Int.gcd n k := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hn.ne')
      have hdz : (Int.gcd n k : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
      obtain ⟨n', hn'⟩ : Int.gcd n k ∣ n := by exact_mod_cast Int.gcd_dvd_left (n : ℤ) k
      obtain ⟨k', hk'⟩ := Int.gcd_dvd_right (n : ℤ) k
      have hnz : (n : ℤ) = Int.gcd n k * n' := by exact_mod_cast hn'
      have bez := Int.gcd_eq_gcd_ab (n : ℤ) k
      generalize Int.gcdA (n : ℤ) k = u at bez
      generalize Int.gcdB (n : ℤ) k = v at bez
      have hquot : n / Int.gcd n k = n' := Nat.div_eq_of_eq_mul_right hd hn'
      rw [hquot]
      generalize Int.gcd (n : ℤ) k = d at *
      have dagger : 1 = u * n' + v * k' := by
        apply mul_left_cancel₀ hdz
        rw [mul_one]
        nth_rewrite 1 [bez]
        rw [hnz, hk']
        ring
      have exps : ∀ m : ℤ, (g ^ k) ^ m = 1 ↔ (n' : ℤ) ∣ m := by
        intro m
        rw [← zpow_mul, (exponent_criterion g).1 n hn ho, hnz, hk', mul_assoc,
          mul_dvd_mul_iff_left hdz]
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨u * m + v * x, ?_⟩
          calc m = (u * n' + v * k') * m := by rw [← dagger, one_mul]
            _ = u * n' * m + v * (k' * m) := by ring
            _ = n' * (u * m + v * x) := by rw [hx]; ring
        · intro h
          exact Dvd.dvd.mul_left h k'
      have hpos : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with h | h
        · rw [h, Nat.mul_zero] at hn'
          omega
        · exact h
      apply order_eq_of_least hpos
      · rw [← zpow_natCast]
        exact (exps _).mpr dvd_rfl
      · intro m hm h
        rw [← zpow_natCast] at h
        exact Nat.le_of_dvd hm (by exact_mod_cast (exps _).mp h)
    have hdn : Int.gcd n k ∣ n := by exact_mod_cast Int.gcd_dvd_left (n : ℤ) k
    refine ⟨main k, ?_, ?_, ?_⟩
    · rw [main k]
      exact Nat.div_dvd_of_dvd hdn
    · rw [main k]
      constructor
      · intro h
        have e := Nat.div_mul_cancel hdn
        rw [h] at e
        exact Nat.eq_of_mul_eq_mul_left hn (by rw [e, Nat.mul_one])
      · intro h
        rw [h, Nat.div_one]
    · intro d _ hd
      rw [← zpow_natCast, main d, Int.gcd_natCast_natCast, Nat.gcd_eq_right hd]
  · intro ho hk
    rw [orderOf_eq_zero_iff']
    intro m hm h
    rw [← zpow_natCast, ← zpow_mul] at h
    rcases mul_eq_zero.mp (((exponent_criterion g).2 ho _).mp h) with h | h
    · exact hk h
    · omega

/-- Step 1 of Proof B: a positive divisor of the order. -/
theorem order_of_divisor_power {g : G} {n d : ℕ} (hn : 0 < n) (ho : orderOf g = n)
    (hd : d ∣ n) : orderOf (g ^ d) = n / d := by
  obtain ⟨s, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hn
  have hs : 0 < s := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left s hd0]
  apply order_eq_of_least hs
  · rw [← pow_mul, ← ho, pow_orderOf_eq_one]
  · intro m hm h
    by_contra hlt
    rw [← pow_mul] at h
    have := orderOf_le_of_pow_eq_one (Nat.mul_pos hd0 hm) h
    rw [ho] at this
    exact hlt (Nat.le_of_mul_le_mul_left this hd0)

/-- Step 2 of Proof B: a power of an element of finite order has finite order, and not a larger
one. -/
theorem order_le_of_power {x y : G} (hx : 0 < orderOf x) {u : ℤ} (h : y = x ^ u) :
    0 < orderOf y ∧ orderOf y ≤ orderOf x := by
  have e : y ^ orderOf x = 1 := by
    rw [h, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hx, e⟩),
    orderOf_le_of_pow_eq_one hx e⟩

/-- `grp.foundations.order-of-power.proof-divisor-case-then-bezout`: first a divisor, then Bézout
makes `g ^ k` and `g ^ gcd n k` powers of each other. The exponent criterion is not used. -/
theorem order_of_power_by_mutual_powers (g : G) (n : ℕ) (hn : 0 < n) (ho : orderOf g = n)
    (k : ℤ) : orderOf (g ^ k) = n / Int.gcd n k := by
  have hdn : Int.gcd n k ∣ n := by exact_mod_cast Int.gcd_dvd_left (n : ℤ) k
  have step₁ := order_of_divisor_power hn ho hdn
  have hpos : 0 < orderOf (g ^ Int.gcd n k) := by
    rw [step₁]
    exact Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
  obtain ⟨k', hk'⟩ := Int.gcd_dvd_right (n : ℤ) k
  have there : g ^ k = (g ^ Int.gcd n k) ^ k' := by
    rw [← zpow_natCast, ← zpow_mul, ← hk']
  have back : g ^ Int.gcd n k = (g ^ k) ^ Int.gcdB n k := by
    rw [← zpow_natCast, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, ← ho,
      pow_orderOf_eq_one, one_zpow, one_mul]
  obtain ⟨hpos', le₁⟩ := order_le_of_power hpos there
  exact (le_antisymm le₁ (order_le_of_power hpos' back).2).trans step₁

/-! ### Powers of an element of infinite order -/

/-- The set of integer powers of an element. -/
def powers (g : G) : Set G := {x | ∃ k : ℤ, g ^ k = x}

theorem powers_subset {g x : G} (hx : x ∈ powers g) : powers x ⊆ powers g := by
  obtain ⟨k, rfl⟩ := hx
  rintro _ ⟨m, rfl⟩
  exact ⟨k * m, zpow_mul g k m⟩

/-- Part 2 of the theorem on powers in infinite order. -/
theorem same_powers_iff {g : G} (hg : orderOf g = 0) (j k : ℤ) :
    powers (g ^ j) = powers (g ^ k) ↔ j = k ∨ j = -k := by
  have zero : ∀ i l : ℤ, powers (g ^ i) = powers (g ^ l) → l = 0 → i = 0 := by
    rintro i l h rfl
    obtain ⟨m, hm⟩ : g ^ i ∈ powers (g ^ (0 : ℤ)) := h ▸ ⟨1, zpow_one _⟩
    rw [zpow_zero, one_zpow, ← zpow_zero g] at hm
    exact (exponents_eq hg hm).symm
  constructor
  · intro h
    by_cases hk : k = 0
    · exact .inl ((zero j k h hk).trans hk.symm)
    by_cases hj : j = 0
    · exact absurd (zero k j h.symm hj) hk
    obtain ⟨a, ha⟩ : g ^ j ∈ powers (g ^ k) := h ▸ ⟨1, zpow_one _⟩
    obtain ⟨b, hb⟩ : g ^ k ∈ powers (g ^ j) := h.symm ▸ ⟨1, zpow_one _⟩
    rw [← zpow_mul] at ha hb
    have ha := exponents_eq hg ha
    have hb := exponents_eq hg hb
    have hab : a * b = 1 := by
      apply mul_left_cancel₀ hj
      calc j * (a * b) = (j * b) * a := by ring
        _ = j * 1 := by rw [hb, ha, mul_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; rw [← ha, h1, mul_one]
    · right; rw [← ha, h1]; ring
  · rintro (rfl | rfl)
    · rfl
    · ext x
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨-m, by rw [← zpow_mul, ← zpow_mul]; congr 1; ring⟩
      · rintro ⟨m, rfl⟩
        exact ⟨-m, by rw [← zpow_mul, ← zpow_mul]; congr 1; ring⟩

/-- `grp.foundations.order-of-power-infinite.proof-distinct-powers`: every equation between powers
of `g` is replaced by an equation between integers; `j = ka` and `k = jb` give `ab = 1`. -/
theorem powers_of_infinite_order (g : G) (hg : orderOf g = 0) :
    (∀ k : ℤ, k ≠ 0 → orderOf (g ^ k) = 0) ∧
    (∀ j k : ℤ, powers (g ^ j) = powers (g ^ k) ↔ j = k ∨ j = -k) ∧
    (∀ k : ℤ, g ∈ powers (g ^ k) ↔ k = 1 ∨ k = -1) ∧
    (∀ x ∈ powers g, powers x = powers g ↔ x = g ∨ x = g⁻¹) := by
  have full : ∀ k : ℤ, powers (g ^ k) = powers g ↔ k = 1 ∨ k = -1 := by
    intro k
    have := same_powers_iff hg k 1
    rwa [zpow_one] at this
  refine ⟨?_, same_powers_iff hg, ?_, ?_⟩
  · intro k hk
    rw [orderOf_eq_zero_iff']
    intro m hm h
    rw [← zpow_natCast, ← zpow_mul, ← zpow_zero g] at h
    rcases mul_eq_zero.mp (exponents_eq hg h) with h | h
    · exact hk h
    · omega
  · intro k
    rw [← full k]
    constructor
    · intro h
      exact Set.Subset.antisymm (powers_subset ⟨k, rfl⟩) (powers_subset h)
    · intro h
      rw [h]
      exact ⟨1, zpow_one g⟩
  · rintro x ⟨k, rfl⟩
    rw [full k]
    constructor
    · rintro (rfl | rfl)
      · exact .inl (zpow_one g)
      · exact .inr (zpow_neg_one g)
    · rintro (h | h)
      · exact .inl (exponents_eq hg (h.trans (zpow_one g).symm))
      · exact .inr (exponents_eq hg (h.trans (zpow_neg_one g).symm))

/-! ### Conjugates -/

/-- Elements, possibly of different groups, with the same positive exponents have the same order:
the same finite order, or both infinite order. -/
theorem order_eq_of_same_exponents {H : Type*} [Group H] {x : G} {y : H}
    (h : ∀ k : ℕ, 0 < k → (x ^ k = 1 ↔ y ^ k = 1)) : orderOf x = orderOf y := by
  rcases Nat.eq_zero_or_pos (orderOf y) with hy | hy
  · rw [hy, orderOf_eq_zero_iff']
    intro k hk hx
    exact orderOf_eq_zero_iff'.mp hy k hk ((h k hk).mp hx)
  · exact order_eq_of_least hy ((h _ hy).mpr (pow_orderOf_eq_one y))
      fun m hm hx => orderOf_le_of_pow_eq_one hm ((h m hm).mp hx)

theorem conjugate_pow (x g : G) (k : ℕ) : (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_inv_cancel]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem conjugate_zpow (x g : G) (k : ℤ) : (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, conjugate_pow]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, conjugate_pow, mul_inv_rev, mul_inv_rev,
      inv_inv, mul_assoc]

theorem order_conjugate (x g : G) : orderOf (x * g * x⁻¹) = orderOf g := by
  apply order_eq_of_same_exponents
  intro k _
  rw [conjugate_pow]
  constructor
  · intro h
    calc g ^ k = x⁻¹ * (x * g ^ k * x⁻¹) * x := by
          simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = 1 := by rw [h, mul_one, inv_mul_cancel]
  · intro h
    rw [h, mul_one, mul_inv_cancel]

/-- `grp.foundations.order-of-conjugate.proof-conjugate-the-powers`: the power formula by induction
and then for negative exponents, the comparison of positive exponents, and `ba = a⁻¹(ab)a`. -/
theorem conjugates_and_inverses :
    (∀ (g x : G) (k : ℤ), (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹) ∧
    (∀ g x : G, orderOf g⁻¹ = orderOf g ∧ orderOf (x * g * x⁻¹) = orderOf g) ∧
    (∀ a b : G, orderOf (a * b) = orderOf (b * a)) := by
  refine ⟨fun g x k => conjugate_zpow x g k, fun g x => ⟨?_, order_conjugate x g⟩, fun a b => ?_⟩
  · apply order_eq_of_same_exponents
    intro k _
    rw [inv_pow, inv_eq_one]
  · have h : b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ := by rw [inv_inv, inv_mul_cancel_left]
    rw [h, order_conjugate]

/-- The general lemma of Proof B: a bijection that respects products keeps orders. -/
theorem order_of_image {H : Type*} [Group H] (f : G → H) (hf : Function.Bijective f)
    (mul : ∀ y z, f (y * z) = f y * f z) (y : G) : orderOf (f y) = orderOf y := by
  have one : f 1 = 1 := by
    have h : f 1 * f 1 = f 1 * 1 := by rw [← mul, mul_one, mul_one]
    exact mul_left_cancel h
  have pow : ∀ k : ℕ, 1 ≤ k → f (y ^ k) = f y ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one, pow_one]
    | succ k _ ih => rw [pow_succ, mul, ih, pow_succ]
  apply order_eq_of_same_exponents
  intro k hk
  rw [← pow k hk, ← one]
  exact hf.injective.eq_iff

/-- `grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism`: conjugation respects
products and is undone by conjugation with `x⁻¹`, so the general lemma applies. -/
theorem conjugation_preserves_order (x g : G) :
    (0 < orderOf (x * g * x⁻¹) ∧ 0 < orderOf g ∧ orderOf (x * g * x⁻¹) = orderOf g) ∨
      (orderOf (x * g * x⁻¹) = 0 ∧ orderOf g = 0) := by
  have key : orderOf (x * g * x⁻¹) = orderOf g := by
    refine order_of_image (fun y => x * y * x⁻¹) ?_ ?_ g
    · refine Function.bijective_iff_has_inverse.mpr ⟨fun y => x⁻¹ * y * x, fun y => ?_, fun y => ?_⟩
      · simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      · simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    · intro y z
      simp only [mul_assoc, inv_mul_cancel_left]
  rcases Nat.eq_zero_or_pos (orderOf g) with h | h
  · exact .inr ⟨key.trans h, h⟩
  · exact .inl ⟨key ▸ h, h, key⟩

end Arche.Lessons.GroupProofs.Foundations.OrdersOfPowersAndConjugates
