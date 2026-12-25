import Arche.Lessons.GammaFunction.EulerMaclaurin
import Arche.Lessons.Series.Wallis
import Mathlib

set_option autoImplicit false

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval Nat

noncomputable section

namespace Arche.Developments.PackOfCards

/-!
Objects and lemmas shared by the certificates of the claims `m2` to `m9` of
`dev.ana.series.stirling.pack-of-cards`: the saw `s`, the function `q` with the slope `s`, the
quotient `R n` of `n!` and `√n (n/e)^n`, and the chance `p n` of equally many heads and tails.
-/

/-- The saw: `x - k - 1/2`, where `k` is the whole number with `k ≤ x < k + 1`. -/
def s (x : ℝ) : ℝ := x - ⌊x⌋ - 1 / 2

/-- The function `(x - k)(x - k - 1)/2`, where `k` is the whole number with `k ≤ x < k + 1`. -/
def q (x : ℝ) : ℝ := (x - ⌊x⌋) * (x - ⌊x⌋ - 1) / 2

/-- The quotient of `n!` and `√n (n/e)^n`. -/
def R (n : ℕ) : ℝ := (n ! : ℝ) / (√n * ((n : ℝ) / exp 1) ^ n)

/-- The number `(2n)! / (n! n! 4^n)`. -/
def p (n : ℕ) : ℝ := ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ) * 4 ^ n)

lemma s_eq (k : ℤ) {x : ℝ} (h : x ∈ Ico (k : ℝ) (k + 1)) : s x = x - k - 1 / 2 := by
  rw [s, Int.floor_eq_iff.2 h]

lemma q_eq (k : ℤ) {x : ℝ} (h : x ∈ Icc (k : ℝ) (k + 1)) :
    q x = (x - k) * (x - k - 1) / 2 := by
  rcases h.2.lt_or_eq with h' | h'
  · rw [q, Int.floor_eq_iff.2 ⟨h.1, h'⟩]
  · have e : ⌊x⌋ = k + 1 := by rw [h']; simp
    rw [q, e, h']
    push_cast
    ring

lemma q_continuous : Continuous q := by
  have h : ContinuousOn (fun u : ℝ => u * (u - 1) / 2) (Icc 0 1) := by fun_prop
  exact h.comp_fract'' (by norm_num)

lemma q_slope {x : ℝ} (h : ∀ k : ℤ, x ≠ k) : HasDerivAt q (s x) x := by
  have l : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (h _).symm
  have d : HasDerivAt (fun y : ℝ => (y - ⌊x⌋) * (y - ⌊x⌋ - 1) / 2) (s x) x := by
    have a := (hasDerivAt_id' x).sub_const (⌊x⌋ : ℝ)
    refine ((a.mul (a.sub_const 1)).div_const 2).congr_deriv ?_
    rw [s]
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds l (Int.lt_floor_add_one x)] with y hy
  exact q_eq _ ⟨hy.1.le, hy.2.le⟩

lemma q_bounds (x : ℝ) : -(1 / 8) ≤ q x ∧ q x ≤ 0 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold q
  constructor
  · nlinarith [sq_nonneg (x - ⌊x⌋ - 1 / 2)]
  · nlinarith

/-- The integral of `q(x)/x²` from 1 to `n`. -/
def A (n : ℕ) : ℝ := ∫ x in (1 : ℝ)..n, q x / x ^ 2

lemma q_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => q x / x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply q_continuous.continuousOn.div (by fun_prop)
  intro x hx
  have : 0 < x := lt_of_lt_of_le (lt_min ha hb) hx.1
  positivity

/-- On the piece from `k` to `k + 1`: integration by parts, and the ends give nothing. -/
lemma piece (k : ℕ) (hk : 1 ≤ k) :
    IntervalIntegrable (fun x => s x / x) volume k (k + 1) ∧
    ∫ x in (k : ℝ)..k + 1, s x / x = ∫ x in (k : ℝ)..k + 1, q x / x ^ 2 := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have le : (k : ℝ) ≤ k + 1 := by linarith
  have pos : ∀ x ∈ [[(k : ℝ), k + 1]], x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le le] at hx
    linarith [hx.1]
  have e : EqOn (fun x : ℝ => x⁻¹ * (x - k - 1 / 2)) (fun x : ℝ => s x / x) (uIoo (k : ℝ) (k + 1)) := by
    intro x hx
    rw [uIoo_of_le le] at hx
    have := s_eq (k : ℤ) (x := x) (by push_cast; exact ⟨hx.1.le, hx.2⟩)
    push_cast at this
    simp only [this]
    ring
  have ci : ContinuousOn (fun x : ℝ => x⁻¹) [[(k : ℝ), k + 1]] := continuousOn_inv₀.mono pos
  have i1 : IntervalIntegrable (fun x : ℝ => x⁻¹ * (x - k - 1 / 2)) volume k (k + 1) :=
    (ci.mul (by fun_prop)).intervalIntegrable
  refine ⟨i1.congr_uIoo e, ?_⟩
  rw [← integral_congr_uIoo e]
  have parts := integral_mul_deriv_eq_deriv_mul (a := (k : ℝ)) (b := k + 1)
    (u := fun x => x⁻¹) (u' := fun x => -(x ^ 2)⁻¹)
    (v := fun x => (x - k) * (x - k - 1) / 2) (v' := fun x => x - k - 1 / 2)
    (fun x hx => hasDerivAt_inv (pos x hx))
    (fun x _ => by
      have a := (hasDerivAt_id' x).sub_const (k : ℝ)
      refine ((a.mul (a.sub_const 1)).div_const 2).congr_deriv ?_
      ring)
    (by
      apply ContinuousOn.intervalIntegrable
      exact (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (pos x hx)).neg)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [parts]
  simp only [sub_self, zero_mul, zero_div, mul_zero, add_sub_cancel_left, zero_sub,
    ← intervalIntegral.integral_neg]
  apply integral_congr
  intro x hx
  rw [uIcc_of_le le] at hx
  have := q_eq (k : ℤ) (x := x) (by push_cast; exact hx)
  push_cast at this
  simp only [this]
  ring

lemma s_int (n : ℕ) (hn : 1 ≤ n) :
    IntervalIntegrable (fun x => s x / x) volume 1 n ∧ ∫ x in (1 : ℝ)..n, s x / x = A n := by
  induction n, hn using Nat.le_induction with
  | base => simp [A]
  | succ n hn ih =>
    have h := piece n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold A at *
    push_cast
    refine ⟨ih.1.trans h.1, ?_⟩
    rw [← integral_add_adjacent_intervals ih.1 h.1,
      ← integral_add_adjacent_intervals (q_int one_pos n0) (q_int n0 (by positivity)), ih.2, h.2]

lemma A_step (n m : ℕ) (hn : 1 ≤ n) (h : n ≤ m) :
    A m - A n = ∫ x in (n : ℝ)..m, q x / x ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hn.trans h
  unfold A
  rw [← integral_add_adjacent_intervals (q_int one_pos n0) (q_int n0 m0)]
  ring

/-- What comes between `n` and `m` is at least `-(1/n - 1/m)/8`. -/
lemma A_lower (n m : ℕ) (hn : 1 ≤ n) (h : n ≤ m) :
    -(1 / (8 * n)) ≤ A m - A n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hn.trans h
  have le : (n : ℝ) ≤ m := by exact_mod_cast h
  have pos : ∀ x ∈ [[(n : ℝ), m]], x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le le] at hx
    linarith [hx.1]
  have ic : IntervalIntegrable (fun x : ℝ => 1 / 8 * -(x ^ 2)⁻¹) volume n m := by
    apply ContinuousOn.intervalIntegrable
    exact ((ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (pos x hx)).neg).const_mul _
  have e : ∫ x in (n : ℝ)..m, 1 / 8 * -(x ^ 2)⁻¹ = 1 / 8 * ((m : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    rw [intervalIntegral.integral_const_mul,
      integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_inv (pos x hx))]
    apply ContinuousOn.intervalIntegrable
    exact (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (pos x hx)).neg
  rw [A_step n m hn h]
  calc -(1 / (8 * (n : ℝ))) ≤ 1 / 8 * ((m : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
        have : 0 < (m : ℝ)⁻¹ := by positivity
        rw [one_div, mul_inv]
        linarith
    _ = _ := e.symm
    _ ≤ _ := by
        apply integral_mono_on le ic (q_int n0 m0)
        intro x hx
        have x0 : 0 < x := n0.trans_le hx.1
        have : 0 < (x ^ 2)⁻¹ := by positivity
        change 1 / 8 * -(x ^ 2)⁻¹ ≤ q x / x ^ 2
        rw [div_eq_mul_inv (q x)]
        nlinarith [(q_bounds x).1]

/-- The integral falls strictly. -/
lemma A_succ (n : ℕ) (hn : 1 ≤ n) : A (n + 1) < A n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := A_step n (n + 1) hn (Nat.le_succ n)
  have pos : 0 < ∫ x in (n : ℝ)..(n + 1 : ℕ), -(q x / x ^ 2) := by
    apply intervalIntegral_pos_of_pos_on (q_int n0 (by positivity)).neg _ (by simp)
    intro x hx
    push_cast at hx
    have x0 : 0 < x := n0.trans hx.1
    have := q_eq (n : ℤ) (x := x) (by push_cast; exact ⟨hx.1.le, hx.2.le⟩)
    push_cast at this
    have neg : q x < 0 := by rw [this]; nlinarith [hx.1, hx.2]
    have := div_neg_of_neg_of_pos neg (pow_pos x0 2)
    exact neg_pos.2 this
  rw [intervalIntegral.integral_neg] at pos
  linarith

lemma A_anti {n m : ℕ} (hn : 1 ≤ n) (h : n < m) : A m < A n := by
  induction m, h using Nat.le_induction with
  | base => exact A_succ n hn
  | succ m hm ih => exact (A_succ m (by omega)).trans ih

lemma A_one : A 1 = 0 := by simp [A]

/-- The integral has a limit `L`, and lies above it by at most `1/(8n)`. -/
lemma A_limit : ∃ L : ℝ, Tendsto A atTop (𝓝 L) ∧
    ∀ n : ℕ, 1 ≤ n → L < A n ∧ A n ≤ L + 1 / (8 * n) := by
  have anti : Antitone fun n => A (n + 1) := antitone_nat_of_succ_le fun n =>
    (A_succ (n + 1) (by omega)).le
  have bdd : BddBelow (range fun n => A (n + 1)) := by
    refine ⟨-(1 / 8), ?_⟩
    rintro _ ⟨n, rfl⟩
    have := A_lower 1 (n + 1) le_rfl (by omega)
    rw [A_one] at this
    norm_num at this ⊢
    exact this
  have lim : Tendsto A atTop (𝓝 (⨅ n, A (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf anti bdd)
  refine ⟨_, lim, fun n hn => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt (ciInf_le bdd n) (A_succ n hn)
  · have : A n - 1 / (8 * n) ≤ ⨅ n, A (n + 1) := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop n] with m hm
      linarith [A_lower n m hn hm]
    linarith

lemma R_pos {n : ℕ} (hn : 1 ≤ n) : 0 < R n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := Nat.factorial_pos n
  unfold R
  positivity

/-- The formula with the saw, for every `f` with a continuous slope. -/
lemma formula (n : ℕ) (hn : 1 ≤ n) (f f' : ℝ → ℝ)
    (hd : ∀ x ∈ Icc (1 : ℝ) n, HasDerivWithinAt f (f' x) (Icc 1 n) x)
    (hc : ContinuousOn f' (Icc 1 n)) :
    ∑ k ∈ Finset.Icc 1 n, f k =
      (∫ x in (1 : ℝ)..n, f x) + (f 1 + f n) / 2 + ∫ x in (1 : ℝ)..n, s x * f' x := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let F : ℕ → ℝ → ℝ := fun j => if j = 0 then f else f'
  have e : ((N + 1 : ℕ) : ℝ) = ((1 : ℤ) : ℝ) + N := by push_cast; ring
  have sm : Lessons.GammaFunction.EulerMaclaurin.Smooth F 1 ((1 : ℤ) : ℝ) (((1 : ℤ) : ℝ) + N) := by
    rw [← e]
    simp only [Int.cast_one]
    constructor
    · intro j hj
      interval_cases j
      · exact fun x hx => (hd x hx).continuousWithinAt
      · exact hc
    · intro j hj x hx
      obtain rfl : j = 0 := by omega
      exact (hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have h := Lessons.GammaFunction.EulerMaclaurin.summation 1 N le_rfl sm
  rw [← e] at h
  have r : Lessons.GammaFunction.EulerMaclaurin.rem F 1 = fun x => s x * f' x := by
    funext x
    change bernoulliFun 1 (Int.fract x) * f' x = _
    rw [bernoulliFun_one]
    rfl
  rw [r] at h
  simp only [Lessons.GammaFunction.EulerMaclaurin.boundary, Lessons.GammaFunction.EulerMaclaurin.coeff, F, Finset.sum_range_one, zero_add,
    bernoulli_one, Int.cast_one, ite_true] at h
  have t : ∑ k ∈ Finset.Icc 1 (N + 1), f k = f 1 + ∑ i ∈ Finset.range N, f (1 + i + 1) := by
    clear * -
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      push_cast
      rw [show (1 : ℝ) + N + 1 = N + 1 + 1 by ring]
      ring
  rw [t, h]
  norm_num
  ring

/-- The formula for the logarithm. -/
lemma log_factorial (n : ℕ) (hn : 1 ≤ n) :
    log (n ! : ℝ) = n * log n - n + 1 + log n / 2 + ∫ x in (1 : ℝ)..n, s x / x := by
  have pos : ∀ x ∈ Icc (1 : ℝ) n, x ≠ 0 := fun x hx => by linarith [hx.1]
  have h := formula n hn log (fun x => x⁻¹)
    (fun x hx => (hasDerivAt_log (pos x hx)).hasDerivWithinAt) (continuousOn_inv₀.mono pos)
  have sum : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, log (k : ℝ) = log (m ! : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
        log_mul (by positivity) this]
      ring
  rw [sum, integral_log, log_one] at h
  simp only [← div_eq_mul_inv] at h
  rw [h]
  ring

lemma R_eq (n : ℕ) (hn : 1 ≤ n) : R n = exp (1 + A n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [← exp_log (R_pos hn)]
  congr 1
  rw [R, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_div (by positivity) (by positivity), log_exp, log_sqrt n0.le,
    log_factorial n hn, (s_int n hn).2]
  ring

/-- If `R n` goes to `C > 0`, then `√n p n` goes to `√2 / C`. -/
lemma chance_limit (C : ℝ) (hC : 0 < C) (h : Tendsto R atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => √n * p n) atTop (𝓝 (√2 / C)) := by
  have two : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have l : Tendsto (fun n => √2 * (R (2 * n) / R n ^ 2)) atTop (𝓝 (√2 * (C / C ^ 2))) :=
    ((h.comp two).div (h.pow 2) (by positivity)).const_mul _
  rw [show √2 / C = √2 * (C / C ^ 2) by field_simp]
  apply l.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have e : ((2 : ℝ) * n / exp 1) ^ (2 * n) = 4 ^ n * (((n : ℝ) / exp 1) ^ n) ^ 2 := by
    rw [mul_div_assoc, mul_pow, pow_mul, ← pow_mul _ n 2, mul_comm n 2]
    norm_num
  have sq2 : √(n : ℝ) ^ 2 = n := sq_sqrt n0.le
  have t2 : √(2 : ℝ) ≠ 0 := by positivity
  have sn : √(n : ℝ) ≠ 0 := by positivity
  have pw : ((n : ℝ) / exp 1) ^ n ≠ 0 := by positivity
  unfold R p
  push_cast
  rw [e, sqrt_mul (by norm_num)]
  generalize ((n : ℝ) / exp 1) ^ n = w at *
  field_simp

lemma p_pos (n : ℕ) : 0 < p n := by
  have := n.factorial_pos
  have := (2 * n).factorial_pos
  unfold p
  positivity

lemma p_succ (n : ℕ) : p (n + 1) = (2 * n + 1) / (2 * n + 2) * p n := by
  have : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold p
  rw [Nat.mul_succ, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
    Nat.factorial_succ n, pow_succ]
  push_cast
  field_simp
  ring

open Lessons.Series.Wallis (I bases recursion positive decrease)

/-- The integrals of the even powers of the sine are the chances. -/
lemma I_even (n : ℕ) : I (2 * n) = π / 2 * p n := by
  induction n with
  | zero => simp [bases.1, p]
  | succ n ih =>
    rw [Nat.mul_succ, recursion, ih, p_succ]
    push_cast
    ring

lemma I_product (m : ℕ) : ((m : ℝ) + 1) * I m * I (m + 1) = π / 2 := by
  induction m with
  | zero => simp [bases.1, bases.2]
  | succ m ih =>
    rw [← ih, recursion]
    push_cast
    field_simp
    ring

lemma I_bounds (m : ℕ) (hm : 1 ≤ m) :
    π / (2 * (m + 1)) ≤ I m ^ 2 ∧ I m ^ 2 ≤ π / (2 * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have a := I_product (k + 1)
  have b := I_product k
  have pa := positive (k + 1)
  have da := decrease (k + 1)
  have db := decrease k
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left da pa.le
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ) + 1)
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right db pa.le
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    push_cast
    nlinarith

lemma I_limit : Tendsto (fun m : ℕ => m * I m ^ 2) atTop (𝓝 (π / 2)) := by
  have l : Tendsto (fun m : ℕ => π / 2 * ((m : ℝ) / (m + 1))) atTop (𝓝 (π / 2)) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (π / 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    calc π / 2 * ((m : ℝ) / (m + 1)) = m * (π / (2 * (m + 1))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (I_bounds m hm).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    calc (m : ℝ) * I m ^ 2 ≤ m * (π / (2 * m)) :=
          mul_le_mul_of_nonneg_left (I_bounds m hm).2 (by positivity)
      _ = _ := by field_simp

/-- The chance of equally many heads and tails, from the powers of the sine. -/
lemma chance_pi : Tendsto (fun n : ℕ => √n * p n) atTop (𝓝 (1 / √π)) := by
  have two : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have l := ((I_limit.comp two).const_mul (2 / π ^ 2)).sqrt
  have e : √(2 / π ^ 2 * (π / 2)) = 1 / √π := by
    rw [show 2 / π ^ 2 * (π / 2) = 1 / π by field_simp, sqrt_div zero_le_one, sqrt_one]
  rw [e] at l
  apply l.congr
  intro n
  simp only [Function.comp_apply]
  rw [I_even, show 2 / π ^ 2 * (((2 * n : ℕ) : ℝ) * (π / 2 * p n) ^ 2) = n * p n ^ 2 by
    push_cast; field_simp, sqrt_mul (by positivity), sqrt_sq (p_pos n).le]

/-- The number `C` is `√(2π)`. -/
lemma constant (C : ℝ) (hC : 0 < C) (h : Tendsto R atTop (𝓝 C)) : C = √(2 * π) := by
  have e := tendsto_nhds_unique (chance_limit C hC h) chance_pi
  rw [sqrt_mul (by norm_num)]
  have : 0 < √π := by positivity
  field_simp at e
  exact e.symm

lemma R_limit : Tendsto R atTop (𝓝 √(2 * π)) := by
  obtain ⟨L, hL, -⟩ := A_limit
  have h : Tendsto R atTop (𝓝 (exp (1 + L))) := by
    apply ((hL.const_add 1).rexp).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (R_eq n hn).symm
  rwa [constant _ (exp_pos _) h] at h

end Arche.Developments.PackOfCards
