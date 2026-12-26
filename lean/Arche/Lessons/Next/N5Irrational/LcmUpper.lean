import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! An upper bound for the least common multiple of the first integers (`nt.irrational.lcm-upper`). -/

namespace Arche.Lessons.Next.N5Irrational.LcmUpper
open Finset Filter
open scoped Nat

/-- The least common multiple `d_n` of `1, …, n`; the empty one is `d_0 = 1`. -/
def d (n : ℕ) : ℕ := (Icc 1 n).lcm id

/-- The denominator of `M_n`. -/
def den (n : ℕ) : ℕ := (n / 2)! * (n / 3)! * (n / 7)! * (n / 42)!

/-- The quotient of factorials `M_n`. That the division leaves no rest is part of the theorem. -/
def M (n : ℕ) : ℕ := n ! / den n

lemma d_zero : d 0 = 1 := by simp [d]

lemma d_pos (n : ℕ) : 0 < d n := Nat.lcmUpto_pos n

lemma den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

/-! ### Step 1 -/

/-- `E(x) = ⌊x⌋ - ⌊x/2⌋ - ⌊x/3⌋ - ⌊x/7⌋ - ⌊x/42⌋`. -/
noncomputable def E (x : ℝ) : ℤ := ⌊x⌋ - ⌊x / 2⌋ - ⌊x / 3⌋ - ⌊x / 7⌋ - ⌊x / 42⌋

/-- Only the whole part `m` of `x` matters. -/
lemma E_eq {x : ℝ} (hx : 0 ≤ x) :
    E x = (⌊x⌋₊ : ℤ) - (⌊x⌋₊ / 2 : ℕ) - (⌊x⌋₊ / 3 : ℕ) - (⌊x⌋₊ / 7 : ℕ) - (⌊x⌋₊ / 42 : ℕ) := by
  have h (k : ℕ) : ⌊x / k⌋ = ((⌊x⌋₊ / k : ℕ) : ℤ) := by
    rw [← Nat.floor_div_natCast, Int.natCast_floor_eq_floor (by positivity)]
  have h2 := h 2
  have h3 := h 3
  have h7 := h 7
  have h42 := h 42
  push_cast at h2 h3 h7 h42
  rw [E, h2, h3, h7, h42, ← Int.natCast_floor_eq_floor hx]
  push_cast
  rfl

/-- Step 1. -/
lemma first {x : ℝ} (hx : 0 ≤ x) : 0 ≤ E x ∧ E x ≤ 3 ∧ (1 ≤ x → x < 42 → 1 ≤ E x) := by
  rw [E_eq hx]
  refine ⟨by omega, by omega, fun h1 h2 => ?_⟩
  have a : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using h1)
  have b : ⌊x⌋₊ < 42 := (Nat.floor_lt hx).mpr (by simpa using h2)
  omega

/-- Step 1 for a quotient `n/q` of natural numbers, in the form in which it is used. -/
lemma first_nat (n q : ℕ) :
    n / 2 / q + n / 3 / q + n / 7 / q + n / 42 / q + (if q ≤ n then 1 else 0) ≤
      n / q + (if q ≤ n / 42 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hf : ⌊(n : ℝ) / q⌋₊ = n / q := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have c (k : ℕ) : n / k / q = n / q / k := by rw [Nat.div_div_eq_div_mul, mul_comm, Nat.div_div_eq_div_mul]
  have hx : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
  obtain ⟨e0, -, e1⟩ := first hx
  rw [E_eq hx, hf] at e0 e1
  rw [c, c, c, c]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  split_ifs with h1 h2 h2
  · omega
  · have := e1 (by rw [le_div_iff₀ hq', one_mul]; exact_mod_cast h1) (by
      rw [Nat.le_div_iff_mul_le (by norm_num), not_le] at h2
      rw [div_lt_iff₀ hq', mul_comm]; exact_mod_cast h2)
    omega
  · omega
  · omega

/-! ### Step 2 -/

/-- The exponent of `p` in `d_m` is the number of the `i ≥ 1` with `p^i ≤ m`. -/
lemma exponent {p m b : ℕ} (hp : p.Prime) (hb : Nat.log p m < b) :
    (d m).factorization p = ∑ i ∈ Ico 1 b, if p ^ i ≤ m then 1 else 0 := by
  change (Nat.lcmUpto m).factorization p = _
  rw [Nat.factorization_lcmUpto m hp, ← Finset.card_filter]
  have : {i ∈ Ico 1 b | p ^ i ≤ m} = Ico 1 (Nat.log p m + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, h⟩
      exact ⟨h1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h)⟩
    · rintro ⟨h1, h⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      have m0 : m ≠ 0 := by
        rintro rfl
        simp at h; omega
      exact Nat.pow_le_of_le_log m0 (by omega)
  rw [this]; simp

/-- Step 2, on exponents, by Legendre's formula. -/
lemma exponents (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (den n).factorization p + (d n).factorization p ≤
      (n !).factorization p + (d (n / 42)).factorization p := by
  have lt (k : ℕ) : Nat.log p (n / k) < Nat.log p n + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
  rw [den, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [add_apply]
  rw [Nat.factorization_factorial hp (lt 2), Nat.factorization_factorial hp (lt 3),
    Nat.factorization_factorial hp (lt 7), Nat.factorization_factorial hp (lt 42),
    Nat.factorization_factorial hp (Nat.lt_succ_self _), exponent hp (Nat.lt_succ_self _),
    exponent hp (lt 42)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => first_nat n (p ^ i)

/-- Step 2, `M_n` is an integer. -/
lemma integer (n : ℕ) : den n ∣ n ! := by
  have key (p : ℕ) (hp : p.Prime) : (den n).factorization p ≤ (n !).factorization p := by
    have lt (k : ℕ) : Nat.log p (n / k) < Nat.log p n + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
    rw [den, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [add_apply]
    rw [Nat.factorization_factorial hp (lt 2), Nat.factorization_factorial hp (lt 3),
      Nat.factorization_factorial hp (lt 7), Nat.factorization_factorial hp (lt 42),
      Nat.factorization_factorial hp (Nat.lt_succ_self _)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := first_nat n (p ^ i)
    have : p ^ i ≤ n / 42 → p ^ i ≤ n := fun h => h.trans (Nat.div_le_self _ _)
    split_ifs at * <;> omega
  rw [← Nat.factorization_le_iff_dvd (den_pos n).ne' n.factorial_ne_zero]
  intro p
  by_cases hp : p.Prime
  · exact key p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Step 2, `d_n` divides `M_n d_{⌊n/42⌋}`. -/
lemma divides (n : ℕ) : d n ∣ M n * d (n / 42) := by
  refine (Nat.mul_dvd_mul_iff_left (den_pos n)).mp ?_
  rw [← mul_assoc, M, Nat.mul_div_cancel' (integer n)]
  have a := (den_pos n).ne'
  have b := (d_pos n).ne'
  have c := (d_pos (n / 42)).ne'
  have f := n.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero a b) (mul_ne_zero f c),
    Nat.factorization_mul a b, Nat.factorization_mul f c]
  intro p
  by_cases hp : p.Prime
  · exact exponents n hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Step 3 -/

/-- One member of the binomial expansion is at most the whole. -/
lemma member (a b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((a + b)! : ℝ) * (x ^ a * y ^ b) ≤ a ! * b ! * (x + y) ^ (a + b) := by
  have h : x ^ a * y ^ b * ((a + b).choose a : ℝ) ≤ (x + y) ^ (a + b) := by
    rw [add_pow]
    have := Finset.single_le_sum (f := fun m => x ^ m * y ^ (a + b - m) * ((a + b).choose m : ℝ))
      (s := range (a + b + 1)) (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : a < a + b + 1))
    simpa using this
  have e : ((a + b)! : ℝ) = (a + b).choose a * a ! * b ! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial a b).symm
  rw [e]
  calc _ = a ! * b ! * (x ^ a * y ^ b * ((a + b).choose a : ℝ)) := by ring
    _ ≤ _ := by gcongr

/-- One member of the expansion of `1 = (1/2 + 1/3 + 1/7 + 1/42)^s`, by three binomial expansions. -/
lemma multinomial (a b c e : ℕ) : ((a + b + c + e)! : ℝ) *
    ((1 / 2) ^ a * (1 / 3) ^ b * (1 / 7) ^ c * (1 / 42) ^ e) ≤ a ! * b ! * c ! * e ! := by
  have h1 := member a b (x := 1 / 2) (y := 1 / 3) (by norm_num) (by norm_num)
  have h2 := member (a + b) c (x := 1 / 2 + 1 / 3) (y := 1 / 7) (by norm_num) (by norm_num)
  have h3 := member (a + b + c) e (x := 1 / 2 + 1 / 3 + 1 / 7) (y := 1 / 42) (by norm_num) (by norm_num)
  rw [show (1 / 2 + 1 / 3 + 1 / 7 + 1 / 42 : ℝ) = 1 by norm_num, one_pow, mul_one] at h3
  set u : ℝ := (1 / 2 + 1 / 3) ^ (a + b) with hu
  set v : ℝ := (1 / 2 + 1 / 3 + 1 / 7) ^ (a + b + c) with hv
  have u0 : 0 < u := by positivity
  have v0 : 0 < v := by positivity
  have k := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
    (by positivity)
  have w : 0 < ((a + b)! : ℝ) * (a + b + c)! * (u * v) := by positivity
  refine le_of_mul_le_mul_left ?_ w
  calc _ = _ := by ring
    _ ≤ _ := k
    _ = _ := by ring

/-- `n!/s! ≤ n^3` when `s ≤ n ≤ s + 3`. -/
lemma quotient {n s : ℕ} (hn : 1 ≤ n) (h1 : s ≤ n) (h2 : n ≤ s + 3) : n ! ≤ s ! * n ^ 3 := by
  have h := Nat.factorial_mul_descFactorial (n := n) (k := n - s) (by omega)
  rw [show n - (n - s) = s by omega] at h
  rw [← h]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_right hn (by omega)))

/-- Step 3. -/
lemma third (n : ℕ) (hn : 1 ≤ n) : (M n : ℝ) ≤ (n : ℝ) ^ 3 *
    ((2 : ℝ) ^ ((n : ℝ) / 2) * 3 ^ ((n : ℝ) / 3) * 7 ^ ((n : ℝ) / 7) * 42 ^ ((n : ℝ) / 42)) := by
  have r (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ)) ^ (n / k) ≤ (k : ℝ) ^ ((n : ℝ) / k) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) Nat.cast_div_le
  have r2 := r 2 (by norm_num)
  have r3 := r 3 (by norm_num)
  have r7 := r 7 (by norm_num)
  have r42 := r 42 (by norm_num)
  push_cast at r2 r3 r7 r42
  have m := multinomial (n / 2) (n / 3) (n / 7) (n / 42)
  have q := quotient (s := n / 2 + n / 3 + n / 7 + n / 42) hn (by omega) (by omega)
  have q' : (n ! : ℝ) ≤ (n / 2 + n / 3 + n / 7 + n / 42)! * (n : ℝ) ^ 3 := by exact_mod_cast q
  have D : (0 : ℝ) < den n := by exact_mod_cast den_pos n
  have e : (M n : ℝ) = n ! / den n := by
    rw [M, Nat.cast_div (integer n) D.ne']
  rw [e, div_le_iff₀ D]
  have m' : ((n / 2 + n / 3 + n / 7 + n / 42)! : ℝ) ≤
      den n * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ (n / 42)) := by
    rw [den]; push_cast
    simp only [one_div, inv_pow] at m
    rw [← mul_inv, ← mul_inv, ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at m
    exact m
  calc (n ! : ℝ) ≤ _ := q'
    _ ≤ den n * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 42 ^ (n / 42)) * (n : ℝ) ^ 3 := by gcongr
    _ ≤ den n * (2 ^ ((n : ℝ) / 2) * 3 ^ ((n : ℝ) / 3) * 7 ^ ((n : ℝ) / 7) * 42 ^ ((n : ℝ) / 42)) *
        (n : ℝ) ^ 3 := by gcongr
    _ = _ := by ring

/-! ### Step 4 -/

/-- The constant `C = 2^{1/2} 3^{1/3} 7^{1/7} 42^{1/42}`. -/
noncomputable def C : ℝ := 2 ^ (1 / 2 : ℝ) * 3 ^ (1 / 3 : ℝ) * 7 ^ (1 / 7 : ℝ) * 42 ^ (1 / 42 : ℝ)

lemma one_le_C : 1 ≤ C := by
  have h (x y : ℝ) (hx : 1 ≤ x) (hy : 0 ≤ y) : 1 ≤ x ^ y := Real.one_le_rpow hx hy
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (h _ _ (by norm_num) (by norm_num)) (h _ _ (by norm_num) (by norm_num)))
    (h _ _ (by norm_num) (by norm_num))) (h _ _ (by norm_num) (by norm_num))

lemma C_pos : 0 < C := one_pos.trans_le one_le_C

/-- `C^42 = 2^22 3^15 7^7 < 3.03^41`. -/
lemma C_pow : C ^ 42 = 2 ^ 22 * 3 ^ 15 * 7 ^ 7 ∧ C ^ 42 < 3.03 ^ 41 := by
  have h : C ^ 42 = 2 ^ 22 * 3 ^ 15 * 7 ^ 7 := by
    have p (x y : ℝ) (k : ℕ) (hx : 0 ≤ x) (hy : y * 42 = k) : (x ^ y) ^ 42 = x ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
      congr 1
    rw [C, mul_pow, mul_pow, mul_pow, p 2 _ 21 (by norm_num) (by norm_num),
      p 3 _ 14 (by norm_num) (by norm_num), p 7 _ 6 (by norm_num) (by norm_num),
      p 42 _ 1 (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]; norm_num

/-- One round. -/
lemma round (n : ℕ) (hn : 1 ≤ n) : (d n : ℝ) ≤ (n : ℝ) ^ 3 * C ^ (n : ℝ) * d (n / 42) := by
  have a : d n ≤ M n * d (n / 42) := Nat.le_of_dvd
    (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd n.factorial_pos (integer n)) (den_pos n)) (d_pos _))
    (divides n)
  have b : (d n : ℝ) ≤ M n * d (n / 42) := by exact_mod_cast a
  have e : C ^ (n : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * 3 ^ ((n : ℝ) / 3) * 7 ^ ((n : ℝ) / 7) * 42 ^ ((n : ℝ) / 42) := by
    rw [C, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    simp only [one_div_mul_eq_div]
  rw [e]
  exact b.trans (mul_le_mul_of_nonneg_right (third n hn) (by positivity))

/-- All rounds together: `d_n ≤ n^{3(1+ln n)} (C^{42/41})^n`. -/
lemma rounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log (d n) ≤ 3 * (1 + Real.log n) * Real.log n + 42 / 41 * n * Real.log C := by
  have c0 : 0 ≤ Real.log C := Real.log_nonneg one_le_C
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have dp (m : ℕ) : (0 : ℝ) < d m := by exact_mod_cast d_pos m
    have h : Real.log (d n) ≤ 3 * Real.log n + n * Real.log C + Real.log (d (n / 42)) := by
      have := Real.log_le_log (dp n) (round n hn)
      rwa [Real.log_mul (mul_pos (pow_pos n0 3) (Real.rpow_pos_of_pos C_pos _)).ne' (dp _).ne',
        Real.log_mul (pow_pos n0 3).ne' (Real.rpow_pos_of_pos C_pos _).ne', Real.log_pow,
        Real.log_rpow C_pos, Nat.cast_ofNat] at this
    rcases Nat.lt_or_ge n 42 with lt | ge
    · rw [Nat.div_eq_of_lt lt, d_zero, Nat.cast_one, Real.log_one] at h
      nlinarith [mul_nonneg l0 l0, mul_nonneg n0.le c0]
    · have m1 : 1 ≤ n / 42 := (Nat.one_le_div_iff (by norm_num)).mpr ge
      have i := ih (n / 42) (by omega) m1
      have m0 : (0 : ℝ) < (n / 42 : ℕ) := by exact_mod_cast m1
      have mle : ((n / 42 : ℕ) : ℝ) ≤ n / 42 := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n) (n := 42))
      have k0 : 0 ≤ Real.log (n / 42 : ℕ) := Real.log_nonneg (by exact_mod_cast m1)
      -- each round lowers the logarithm by at least one
      have k1 : 1 + Real.log (n / 42 : ℕ) ≤ Real.log n := by
        have a : Real.log (n / 42 : ℕ) ≤ Real.log n - Real.log 42 := by
          rw [← Real.log_div n0.ne' (by norm_num)]
          exact Real.log_le_log m0 mle
        have b : (1 : ℝ) ≤ Real.log 42 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        linarith
      have p : (1 + Real.log (n / 42 : ℕ)) * Real.log (n / 42 : ℕ) ≤ Real.log n * Real.log n :=
        mul_le_mul k1 (by linarith) k0 l0
      have q := mul_le_mul_of_nonneg_right mle c0
      nlinarith

/-- Step 4: `d_n ≤ 3.1^n` for all sufficiently large `n`. -/
lemma fourth : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ 3.1 ^ n := by
  have c1 : 42 * Real.log C < 41 * Real.log 3.03 := by
    have := Real.log_lt_log (pow_pos C_pos 42) C_pow.2
    rwa [Real.log_pow, Real.log_pow] at this
  set δ := Real.log 3.1 - Real.log 3.03 with hδ
  have δ0 : 0 < δ := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have o1 := (Real.isLittleO_pow_log_id_atTop (n := 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ)) |>.bound (show 0 < δ / 6 by positivity)
  have o2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ)) |>.bound (show 0 < δ / 6 by positivity)
  filter_upwards [o1, o2, eventually_ge_atTop 1] with n h1 h2 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, id, pow_one, Real.norm_eq_abs, abs_of_pos n0] at h1 h2
  have h1' := (le_abs_self _).trans h1
  have h2' := (le_abs_self _).trans h2
  have dp : (0 : ℝ) < d n := by exact_mod_cast d_pos n
  rw [← Real.log_le_log_iff dp (by positivity), Real.log_pow]
  have r := rounds n hn
  have s : n * (42 * Real.log C) ≤ n * (41 * Real.log 3.03) := by gcongr
  have t : n * Real.log 3.1 = n * δ + n * Real.log 3.03 := by rw [hδ]; ring
  rw [t]
  nlinarith

/-- `nt.irrational.lcm-upper`, by the proof `nt.irrational.lcm-upper.proof`. -/
theorem lcmUpper :
    (∀ n : ℕ, 1 ≤ n → (n / 2)! * (n / 3)! * (n / 7)! * (n / 42)! ∣ n ! ∧
      d n ∣ n ! / ((n / 2)! * (n / 3)! * (n / 7)! * (n / 42)!) * d (n / 42)) ∧
    ∃ N : ℕ, ∀ n ≥ N, (d n : ℝ) ≤ 3.1 ^ n :=
  ⟨fun n _ => ⟨integer n, divides n⟩, eventually_atTop.mp fourth⟩

end Arche.Lessons.Next.N5Irrational.LcmUpper
