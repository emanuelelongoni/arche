import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

namespace Arche.Lessons.ConvexBodies.Khinchin
open Finset Nat

variable {n : ℕ}

/-- A choice of `n` signs. All `2 ^ n` choices are equally likely. -/
abbrev Signs (n : ℕ) := Fin n → ℤˣ

/-- The sign as a real number. -/
def sgn (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

/-- The expectation over independent random signs: the mean over all choices. -/
noncomputable def mean (f : Signs n → ℝ) : ℝ := (∑ e, f e) / 2 ^ n

/-- The sum with random signs. -/
noncomputable def S (a : Fin n → ℝ) (e : Signs n) : ℝ := ∑ i, sgn (e i) * a i

/-- The length `|a|`. -/
noncomputable def len (a : Fin n → ℝ) : ℝ := √(∑ i, a i ^ 2)

lemma card_signs : (univ : Finset (Signs n)).card = 2 ^ n := by
  simp [Signs, Fintype.card_units_int]

lemma sgn_neg (e : ℤˣ) : sgn (-e) = -sgn e := by simp [sgn]

lemma sgn_sq (e : ℤˣ) : sgn e ^ 2 = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [sgn]

lemma len_sq (a : Fin n → ℝ) : len a ^ 2 = ∑ i, a i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma len_nonneg (a : Fin n → ℝ) : 0 ≤ len a := Real.sqrt_nonneg _

lemma mean_const (c : ℝ) : mean (fun _ : Signs n => c) = c := by
  rw [mean, sum_const, card_signs, nsmul_eq_mul]
  push_cast
  field_simp

lemma mean_mul (c : ℝ) (f : Signs n → ℝ) : mean (fun e => c * f e) = c * mean f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Signs n → ℝ) :
    mean (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, mean (f i) := by
  simp only [mean]
  rw [sum_comm, sum_div]

lemma mean_mono {f g : Signs n → ℝ} (h : ∀ e, f e ≤ g e) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun e _ => h e) (by positivity)

/-- Step 1. An odd exponent makes the mean of the product of signs vanish:
change the sign `ε_i`. -/
lemma mean_odd (j : Fin n → ℕ) (i : Fin n) (h : ¬ 2 ∣ j i) :
    mean (fun e : Signs n => ∏ l, sgn (e l) ^ j l) = 0 := by
  let flip : Signs n ≃ Signs n := Equiv.mulLeft (Pi.mulSingle i (-1))
  have e1 (e : Signs n) : ∏ l, sgn (flip e l) ^ j l = - ∏ l, sgn (e l) ^ j l := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun l => sgn (e l) ^ j l)
      (mem_univ i), ← neg_mul]
    congr 1
    · have : flip e i = - e i := by simp [flip]
      rw [this, sgn_neg, Odd.neg_pow (Nat.not_even_iff_odd.mp fun q => h q.two_dvd)]
    · apply prod_congr rfl
      intro l hl
      have : flip e l = e l := by simp [flip, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hl)]
      rw [this]
  have e2 := Equiv.sum_comp flip (fun e : Signs n => ∏ l, sgn (e l) ^ j l)
  simp only [e1, sum_neg_distrib] at e2
  rw [mean, show (∑ e : Signs n, ∏ l, sgn (e l) ^ j l) = 0 by linarith, zero_div]

/-- Step 1. If all exponents are even, the product of the signs is `1`. -/
lemma mean_even (k : Fin n → ℕ) :
    mean (fun e : Signs n => ∏ l, sgn (e l) ^ (2 * k l)) = 1 := by
  simp only [pow_mul, sgn_sq, one_pow, prod_const_one, mean_const]

/-- Step 1. The mean of the even power, term by term. -/
lemma mean_pow (a : Fin n → ℝ) (m : ℕ) :
    mean (fun e => S a e ^ (2 * m)) =
      ∑ k ∈ piAntidiag univ m, (multinomial univ (2 • k) : ℝ) * ∏ i, (a i ^ 2) ^ k i := by
  have expand (e : Signs n) : S a e ^ (2 * m) = ∑ j ∈ piAntidiag univ (2 * m),
      ((multinomial univ j : ℝ) * ∏ i, a i ^ j i) * ∏ i, sgn (e i) ^ j i := by
    rw [S, sum_pow_eq_sum_piAntidiag]
    apply sum_congr rfl
    intro j _
    simp only [mul_pow, prod_mul_distrib]
    ring
  simp only [expand]
  rw [mean_sum]
  simp only [mean_mul]
  rw [← sum_filter_add_sum_filter_not _ (fun j : Fin n → ℕ => ∀ i, 2 ∣ j i)]
  have odd : ∑ j ∈ piAntidiag univ (2 * m) with ¬ ∀ i, 2 ∣ j i,
      ((multinomial univ j : ℝ) * ∏ i, a i ^ j i) *
        mean (fun e : Signs n => ∏ i, sgn (e i) ^ j i) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨i, hi⟩ := not_forall.mp (mem_filter.mp hj).2
    rw [mean_odd j i hi, mul_zero]
  have evens : {j ∈ piAntidiag (univ : Finset (Fin n)) (2 * m) | ∀ i, 2 ∣ j i} =
      (piAntidiag univ m).map ⟨(2 • ·), nsmul_right_injective two_ne_zero⟩ := by
    rw [map_nsmul_piAntidiag_univ m two_ne_zero]; ext; simp only [mem_filter]
  rw [odd, add_zero, evens, sum_map]
  apply sum_congr rfl
  intro k _
  simp only [Function.Embedding.coeFn_mk, Pi.smul_apply, smul_eq_mul]
  rw [mean_even, mul_one]
  simp only [pow_mul]

/-- Step 1. Each coefficient is at most `(2m)! / (2 ^ m m!)` times the one of `|a| ^ (2m)`. -/
lemma coefficient (k : Fin n → ℕ) {m : ℕ} (hk : k ∈ piAntidiag univ m) :
    (multinomial univ (2 • k) : ℝ) ≤ (2 * m)! / (2 ^ m * m !) * multinomial univ k := by
  have sk : ∑ i, k i = m := (mem_piAntidiag.mp hk).1
  have s1 : ((∏ i, (k i)! : ℕ) : ℝ) * multinomial univ k = m ! := by
    rw [← sk]; exact_mod_cast multinomial_spec univ k
  have s2 : ((∏ i, (2 * k i)! : ℕ) : ℝ) * multinomial univ (2 • k) = (2 * m)! := by
    rw [← sk, mul_sum]; exact_mod_cast multinomial_spec univ (fun i => 2 * k i)
  have fac : 2 ^ m * ∏ i, (k i)! ≤ ∏ i, (2 * k i)! := by
    rw [← sk, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_le_prod fun i _ => two_pow_mul_factorial_le_factorial_two_mul (k i)
  have fac' : (2:ℝ) ^ m * ((∏ i, (k i)! : ℕ) : ℝ) ≤ ((∏ i, (2 * k i)! : ℕ) : ℝ) := by
    exact_mod_cast fac
  have p : (0:ℝ) < ((∏ i, (k i)! : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun i _ => factorial_pos (k i)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← s1, ← s2]
  have c : (0:ℝ) ≤ multinomial univ (2 • k) * multinomial univ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right fac' c]

/-- Step 1. The second mean: for `m = 1` both sums are equal. -/
lemma second (a : Fin n → ℝ) : mean (fun e => S a e ^ 2) = len a ^ 2 := by
  have h := mean_pow a 1
  have h2 := sum_pow_eq_sum_piAntidiag univ (fun i => a i ^ 2) 1
  rw [mul_one] at h
  rw [h, len_sq, ← pow_one (∑ i, a i ^ 2), h2]
  apply sum_congr rfl
  intro k hk
  congr 1
  have sk : ∑ i, k i = 1 := (mem_piAntidiag.mp hk).1
  have le (i) : k i ≤ 1 := sk ▸ single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have s1 := multinomial_spec univ k
  have s2 := multinomial_spec univ (fun i => 2 * k i)
  rw [sk, prod_eq_one fun i _ => factorial_eq_one.mpr (le i)] at s1
  have f (i) : (2 * k i)! = 2 ^ k i := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le i) with z | z <;> simp [z]
  rw [← mul_sum, sk, prod_congr rfl fun i _ => f i, prod_pow_eq_pow_sum, sk] at s2
  have t : multinomial univ (2 • k) = multinomial univ k := by
    change 2 ^ 1 * multinomial univ (2 • k) = 2 at s2
    change 1 * multinomial univ k = 1 at s1
    omega
  rw [t]

/-- Step 1. The even powers. -/
lemma evenPowers (a : Fin n → ℝ) (m : ℕ) :
    mean (fun e => S a e ^ (2 * m)) ≤ (2 * m)! / (2 ^ m * m !) * len a ^ (2 * m) := by
  rw [mean_pow, pow_mul, len_sq, sum_pow_eq_sum_piAntidiag, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient k hk)
    (prod_nonneg fun i _ => pow_nonneg (sq_nonneg _) _)

/-- Step 2. The upper bound, by Cauchy and Schwarz. -/
lemma upper (a : Fin n → ℝ) : mean (fun e => |S a e|) ≤ len a := by
  apply le_of_sq_le_sq _ (len_nonneg a)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Signs n))) (f := fun e => |S a e|)
  simp only [sq_abs, card_signs] at h
  push_cast at h
  rw [← second, mean, mean, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2 ^ n)]

/-- Step 2. The inequality of Hölder with the exponents `3/2` and `3`, applied to
`|S| ^ (2/3)` and `|S| ^ (4/3)`. -/
lemma holder (a : Fin n → ℝ) : mean (fun e => S a e ^ 2) ≤
    mean (fun e => |S a e|) ^ ((2:ℝ)/3) * mean (fun e => S a e ^ 4) ^ ((1:ℝ)/3) := by
  let N : ℝ := 2 ^ n
  have N0 : 0 < N := by positivity
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (p := 3/2) (q := 3) (univ : Finset (Signs n))
    (f := fun e => (|S a e| / N) ^ ((2:ℝ)/3)) (g := fun e => (|S a e| ^ 4 / N) ^ ((1:ℝ)/3))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
  have l (e : Signs n) : (|S a e| / N) ^ ((2:ℝ)/3) * (|S a e| ^ 4 / N) ^ ((1:ℝ)/3)
      = S a e ^ 2 / N := by
    rw [Real.div_rpow (abs_nonneg _) N0.le, Real.div_rpow (by positivity) N0.le,
      _root_.div_mul_div_comm, ← Real.rpow_add N0, ← Real.rpow_natCast (|S a e|) 4,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _) (by norm_num), ← sq_abs]
    norm_num
  have p1 (e : Signs n) : ((|S a e| / N) ^ ((2:ℝ)/3)) ^ ((3:ℝ)/2) = |S a e| / N := by
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have p2 (e : Signs n) : ((|S a e| ^ 4 / N) ^ ((1:ℝ)/3)) ^ (3:ℝ) = S a e ^ 4 / N := by
    rw [← Real.rpow_mul (by positivity), Even.pow_abs (by decide)]; norm_num
  simp only [l, p1, p2, ← sum_div] at h
  simpa only [mean, N, show (1:ℝ) / (3/2) = 2/3 by norm_num] using h

/-- Step 2. The lower bound. -/
lemma lower (a : Fin n → ℝ) : 1 / √3 * len a ≤ mean (fun e => |S a e|) := by
  have E0 : 0 ≤ mean (fun e => |S a e|) := by
    have := mean_mono (n := n) (f := fun _ => 0) (g := fun e => |S a e|) fun e => abs_nonneg _
    rwa [mean_const] at this
  rcases (len_nonneg a).eq_or_lt with z | L
  · rw [← z, mul_zero]; exact E0
  have four : mean (fun e => S a e ^ 4) ≤ 3 * len a ^ 4 := by
    have h := evenPowers a 2
    norm_num [factorial] at h
    exact h
  have F0 : 0 ≤ mean (fun e => S a e ^ 4) := by
    have := mean_mono (n := n) (f := fun _ => 0) (g := fun e => S a e ^ 4) fun e => by positivity
    rwa [mean_const] at this
  set E := mean (fun e => |S a e|)
  have h : len a ^ 2 ≤ E ^ ((2:ℝ)/3) * (3 ^ ((1:ℝ)/3) * len a ^ ((4:ℝ)/3)) := by
    rw [← second]
    refine (holder a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Real.rpow_le_rpow F0 four (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (len a) 4,
      ← Real.rpow_mul L.le]
    norm_num
  -- divide by `|a| ^ (4/3)`
  have d : len a ^ ((2:ℝ)/3) ≤ E ^ ((2:ℝ)/3) * 3 ^ ((1:ℝ)/3) := by
    have s : len a ^ 2 = len a ^ ((2:ℝ)/3) * len a ^ ((4:ℝ)/3) := by
      rw [← Real.rpow_add L, ← Real.rpow_natCast]; norm_num
    rw [s, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (by positivity)
  -- take the power `3/2`
  have r := Real.rpow_le_rpow (by positivity) d (show (0:ℝ) ≤ 3/2 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul L.le, ← Real.rpow_mul E0,
    ← Real.rpow_mul (by norm_num)] at r
  norm_num at r
  rw [← Real.sqrt_eq_rpow] at r
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- geo.convex-bodies.khinchin.proof. Khinchin's inequalities for sums with random signs. -/
theorem khinchin (_hn : 1 ≤ n) (a : Fin n → ℝ) :
    (mean (fun e => S a e ^ 2) = len a ^ 2 ∧
      (∀ m : ℕ, 1 ≤ m →
        mean (fun e => S a e ^ (2 * m)) ≤ (2 * m)! / (2 ^ m * m !) * len a ^ (2 * m)) ∧
      (((2 * 2)! : ℕ) : ℝ) / (2 ^ 2 * (2 ! : ℕ)) = 3) ∧
    1 / √3 * len a ≤ mean (fun e => |S a e|) ∧ mean (fun e => |S a e|) ≤ len a :=
  ⟨⟨second a, fun m _ => evenPowers a m, by norm_num [factorial]⟩, lower a, upper a⟩

end Arche.Lessons.ConvexBodies.Khinchin
