import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval Nat

noncomputable section

namespace Arche.Developments.PackOfCards.Claim9

open Arche.Lessons.GammaFunction

/-!
Certificate for the claim `m9` of `dev.ana.series.stirling.pack-of-cards`, stated in the problem
"Ten terms are enough". It uses the formula of Euler and Maclaurin with `m = 4`, from the
certificate of the atom `ana.gamma.euler-maclaurin`.
-/

/-- The function `1/x²` and its first four derivatives. -/
def F : ℕ → ℝ → ℝ
  | 0, x => 1 / x ^ 2
  | 1, x => -2 / x ^ 3
  | 2, x => 6 / x ^ 4
  | 3, x => -24 / x ^ 5
  | _, x => 120 / x ^ 6

/-- The fourth function `b₄` on the piece from 0 to 1. -/
def b4 (u : ℝ) : ℝ := u ^ 2 * (1 - u) ^ 2 / 24 - 1 / 720

lemma b4_eq (u : ℝ) : bernoulliFun 4 u = 24 * b4 u := by
  simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_four, b4,
    Nat.choose, bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num)]
  ring

lemma slope (c : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => c / y ^ (k + 1)) (-(c * (k + 1)) / x ^ (k + 2)) x := by
  refine ((hasDerivAt_const x c).div (hasDerivAt_pow (k + 1) x) (by positivity)).congr_deriv ?_
  push_cast
  field_simp
  ring

lemma F_slope {j : ℕ} (hj : j < 4) {x : ℝ} (hx : 0 < x) : HasDerivAt (F j) (F (j + 1) x) x := by
  interval_cases j
  · exact (slope 1 1 hx).congr_deriv (by norm_num [F])
  · exact (slope (-2) 2 hx).congr_deriv (by norm_num [F])
  · exact (slope 6 3 hx).congr_deriv (by norm_num [F])
  · exact (slope (-24) 4 hx).congr_deriv (by norm_num [F])

lemma F_four_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn (F 4) (Icc a b) := by
  have h : ContinuousOn (fun x : ℝ => 120 / x ^ 6) (Icc a b) :=
    continuousOn_const.div (continuous_pow 6).continuousOn fun x hx =>
      pow_ne_zero 6 (ha.trans_le hx.1).ne'
  exact h

/-- The three corrections. -/
def U (t : ℝ) : ℝ := 1 / t - 1 / (2 * t ^ 2) + 1 / (6 * t ^ 3)

/-- The formula for `1/x²` from `a` to `a + N`. The number `-1/720` in `b₄` has cancelled the
correction with the third derivative. -/
lemma formula4 (a N : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.range N, 1 / ((a : ℝ) + i + 1) ^ 2 =
      U a - U (a + N) - ∫ x in (a : ℝ)..a + N,
        Int.fract x ^ 2 * (1 - Int.fract x) ^ 2 / 24 * (120 / x ^ 6) ∧
    0 ≤ (∫ x in (a : ℝ)..a + N,
        Int.fract x ^ 2 * (1 - Int.fract x) ^ 2 / 24 * (120 / x ^ 6)) ∧
    (∫ x in (a : ℝ)..a + N,
        Int.fract x ^ 2 * (1 - Int.fract x) ^ 2 / 24 * (120 / x ^ 6)) ≤
      1 / 384 * (24 / (a : ℝ) ^ 5) := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have le : (a : ℝ) ≤ a + N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have t0 : (0 : ℝ) < a + N := a0.trans_le le
  have pos : ∀ x ∈ [[(a : ℝ), a + N]], 0 < x := by
    intro x hx
    rw [uIcc_of_le le] at hx
    exact a0.trans_le hx.1
  have sm : EulerMaclaurin.Smooth F 4 ((a : ℤ) : ℝ) (((a : ℤ) : ℝ) + N) := by
    simp only [Int.cast_natCast]
    constructor
    · intro j hj
      rcases hj.lt_or_eq with h | rfl
      · exact fun x hx => (F_slope h (a0.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact F_four_cont a0
    · exact fun j hj x hx => F_slope hj (a0.trans hx.1)
  have h := EulerMaclaurin.summation (a : ℤ) N (by norm_num) sm
  simp only [Int.cast_natCast] at h
  -- the rest without the number
  have we : (fun x : ℝ => Int.fract x ^ 2 * (1 - Int.fract x) ^ 2 / 24 * (120 / x ^ 6)) =
      fun x => q x ^ 2 / 6 * F 4 x := by
    funext x
    simp only [q, F, Int.fract]
    ring
  have i4 : IntervalIntegrable (F 4) volume a (a + N) :=
    (F_four_cont a0).intervalIntegrable_of_Icc le
  have iw : IntervalIntegrable (fun x => q x ^ 2 / 6 * F 4 x) volume a (a + N) :=
    (((q_continuous.pow 2).div_const 6).continuousOn.mul
      (F_four_cont a0)).intervalIntegrable_of_Icc le
  have e4 : ∫ x in (a : ℝ)..a + N, F 4 x = F 3 (a + N) - F 3 a :=
    integral_eq_sub_of_hasDerivAt (fun x hx => F_slope (by norm_num) (pos x hx)) i4
  have e0 : ∫ x in (a : ℝ)..a + N, F 0 x = 1 / a - 1 / (a + N) := by
    have c : ContinuousOn (F 0) (Icc (a : ℝ) (a + N)) := fun x hx =>
      (F_slope (by norm_num) (a0.trans_le hx.1)).continuousAt.continuousWithinAt
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => -1 / x ^ (0 + 1)) (f' := F 0)
      (fun x hx => (slope (-1) 0 (pos x hx)).congr_deriv (by norm_num [F]))
      (c.intervalIntegrable_of_Icc le)]
    ring
  have er : ∫ x in (a : ℝ)..a + N, EulerMaclaurin.rem F 4 x =
      24 * (∫ x in (a : ℝ)..a + N, q x ^ 2 / 6 * F 4 x) - 1 / 30 * (F 3 (a + N) - F 3 a) := by
    rw [← e4, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iw.const_mul _) (i4.const_mul _)]
    congr 1
    funext x
    change bernoulliFun 4 (Int.fract x) * F 4 x = _
    rw [b4_eq, b4]
    simp only [q, Int.fract]
    ring
  rw [we]
  refine ⟨?_, ?_, ?_⟩
  · have c4 : EulerMaclaurin.coeff 4 = 1 / 24 := by norm_num [EulerMaclaurin.coeff, Nat.factorial]
    have bd : ∀ t : ℝ, EulerMaclaurin.boundary F 4 t =
        1 / 2 * F 0 t + 1 / 12 * F 1 t - 1 / 720 * F 3 t := by
      intro t
      simp [EulerMaclaurin.boundary, EulerMaclaurin.coeff, Finset.sum_range_succ,
        bernoulli_one, bernoulli_two, bernoulli_four,
        bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num), Nat.factorial]
      ring
    rw [er, e0, c4, bd, bd] at h
    change ∑ i ∈ Finset.range N, F 0 ((a : ℝ) + i + 1) = _
    rw [h]
    generalize (a : ℝ) + N = t
    simp only [F, U]
    ring
  · apply integral_nonneg le
    intro x hx
    have : 0 < x := a0.trans_le hx.1
    simp only [F]
    positivity
  · calc ∫ x in (a : ℝ)..a + N, q x ^ 2 / 6 * F 4 x
        ≤ ∫ x in (a : ℝ)..a + N, 1 / 384 * F 4 x := by
          apply integral_mono_on le iw (i4.const_mul _)
          intro x hx
          have x0 : 0 < x := a0.trans_le hx.1
          have f0 : 0 ≤ F 4 x := by simp only [F]; positivity
          apply mul_le_mul_of_nonneg_right _ f0
          nlinarith [q_bounds x]
      _ = 1 / 384 * (24 / (a : ℝ) ^ 5 - 24 / ((a : ℝ) + N) ^ 5) := by
          rw [intervalIntegral.integral_const_mul, e4]
          simp only [F]
          ring
      _ ≤ _ := by
          have : 0 < 24 / ((a : ℝ) + N) ^ 5 := by positivity
          linarith

lemma summable_all : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  simpa using h

lemma summable_tail (a : ℕ) : Summable fun i : ℕ => 1 / ((a : ℝ) + i + 1) ^ 2 := by
  have h := (summable_nat_add_iff a).2 summable_all
  refine h.congr fun i => ?_
  push_cast
  ring

/-- All terms after the one with `a`, for every `a ≥ 1`. -/
lemma tail_bounds (a : ℕ) (ha : 1 ≤ a) :
    U a - 1 / 384 * (24 / (a : ℝ) ^ 5) ≤ ∑' i : ℕ, 1 / ((a : ℝ) + i + 1) ^ 2 ∧
    ∑' i : ℕ, 1 / ((a : ℝ) + i + 1) ^ 2 ≤ U a := by
  have lim := (summable_tail a).hasSum.tendsto_sum_nat
  have t : Tendsto (fun N : ℕ => (a : ℝ) + N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have z : Tendsto (fun N : ℕ => U (a + N)) atTop (𝓝 0) := by
    have i := t.inv_tendsto_atTop
    have := (i.sub ((i.pow 2).div_const 2)).add ((i.pow 3).div_const 6)
    norm_num at this
    refine this.congr fun N => ?_
    simp only [U]
    field_simp
  have add := lim.add z
  rw [add_zero] at add
  constructor
  · refine ge_of_tendsto' add fun N => ?_
    have h := formula4 a N ha
    linarith [h.1, h.2.2]
  · refine le_of_tendsto' add fun N => ?_
    have h := formula4 a N ha
    linarith [h.1, h.2.1]

/-- The claim `m9`. The sum over `k > 10` is written with `k = 10 + i + 1`, and the sum of all
`1/k²` with `k + 1` in place of `k`. -/
theorem certificate :
    -- the formula with `b₄`, from 10 to `10 + N`
    (∀ u : ℝ, bernoulliFun 4 u / 4 ! = u ^ 2 * (1 - u) ^ 2 / 24 - 1 / 720) ∧
    (∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / ((10 : ℝ) + i + 1) ^ 2 =
      U 10 - U (10 + N) - ∫ x in (10 : ℝ)..10 + N,
        Int.fract x ^ 2 * (1 - Int.fract x) ^ 2 / 24 * (120 / x ^ 6)) ∧
    -- all terms with `k > 10` together
    Summable (fun i : ℕ => 1 / ((10 : ℝ) + i + 1) ^ 2) ∧
    (1 / 10 - 1 / 200 + 1 / 6000 - 1 / 1000000 < ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 ∧
      ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 < 1 / 10 - 1 / 200 + 1 / 6000) ∧
    -- the first ten terms
    (1.549767 < ∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 < 1.549768) ∧
    -- the whole sum
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) ∧
    (1.644932 < ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 ∧
      ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 < 1.644935) := by
  have b10 := tail_bounds 10 (by norm_num)
  have b11 := tail_bounds 11 (by norm_num)
  have s10 := summable_tail 10
  have f10 := fun N => (formula4 10 N (by norm_num)).1
  simp only [Nat.cast_ofNat] at b10 b11 s10 f10
  -- the first of these terms split off, for the strict upper bound
  have split : ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 =
      1 / 121 + ∑' i : ℕ, 1 / ((11 : ℝ) + i + 1) ^ 2 := by
    rw [s10.tsum_eq_zero_add]
    congr 1
    · norm_num
    · refine tsum_congr fun i => ?_
      push_cast
      ring
  have ten : ∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.range 10, 1 / ((k : ℝ) + 1) ^ 2 := by
    norm_num [Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have whole := summable_all.sum_add_tsum_nat_add 10
  have shift : ∑' i : ℕ, 1 / (((i + 10 : ℕ) : ℝ) + 1) ^ 2 =
      ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 := by
    refine tsum_congr fun i => ?_
    push_cast
    ring
  rw [shift, ← ten] at whole
  have tail : 1 / 10 - 1 / 200 + 1 / 6000 - 1 / 1000000 < ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 ∧
      ∑' i : ℕ, 1 / ((10 : ℝ) + i + 1) ^ 2 < 1 / 10 - 1 / 200 + 1 / 6000 := by
    constructor
    · refine lt_of_lt_of_le ?_ b10.1
      norm_num [U]
    · rw [split]
      have := b11.2
      norm_num [U] at this ⊢
      linarith
  have first : 1.549767 < ∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 10, 1 / (k : ℝ) ^ 2 < 1.549768 := by
    rw [ten]
    norm_num [Finset.sum_range_succ]
  refine ⟨fun u => ?_, f10, s10, tail, first, summable_all, ?_⟩
  · rw [b4_eq, b4]
    norm_num [Nat.factorial]
  · rw [← whole]
    constructor
    · have := tail.1
      have := first.1
      norm_num at *
      linarith
    · have := tail.2
      have := first.2
      norm_num at *
      linarith

end Arche.Developments.PackOfCards.Claim9
