import Arche.Lessons.ExplicitFormula.RiemannHypothesis
import Arche.Developments.Treatises.Primes
import Arche.Developments.Treatises.Primes3
import Arche.Developments.Treatises.Primes4
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.NumberTheory.Harmonic.Remainder

/-!
Certificates for the treatise "The primes", second part: the logarithmic integral and its value at
ten million, the zeros of the zeta function in the strip, the Riemann hypothesis as a statement on
the primes, and the formula of Riemann and von Mangoldt. The logarithmic integral is TauCeti's `li`;
`principal_value` says that it is the integral of the text.
-/

namespace Arche.Developments.Treatises.Primes2

open Finset Filter Complex
open scoped Topology Nat Nat.Prime Chebyshev ComplexConjugate
open TauCeti.Real (li)

/-! ### The gold curve -/

lemma continuousOn_inv_log {x : ℝ} (hx : x < 1) :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 0 x) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases ht.1.eq_or_lt with rfl | h
  · rw [continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
    exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
  · exact (Real.continuousAt_log h.ne').inv₀ (Real.log_neg h (ht.2.trans_lt hx)).ne

lemma li_below {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    li x = ∫ t in (0 : ℝ)..x, (Real.log t)⁻¹ := by
  have i : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 0 x :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le h0.le]; exact continuousOn_inv_log h1)
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h0
    (fun t ht => TauCeti.Real.hasDerivAt_li ht.1 (ht.2.trans h1).ne) i
    TauCeti.Real.tendsto_li_nhdsGT_zero
    ((TauCeti.Real.continuousAt_li h0 h1.ne).tendsto.mono_left nhdsWithin_le_nhds)).symm

lemma cancel : Tendsto (fun ε : ℝ => li (1 + ε) - li (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_const_add (1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_sub_left (1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun ε : ℝ => Real.log (1 + ε) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    exact (hd.tendsto_slope_zero.congr fun ε => by simp [div_eq_inv_mul]).mono_left
      (nhdsGT_le_nhdsNE 0)
  have b : Tendsto (fun ε : ℝ => -Real.log (1 - ε) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) 1 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)).fun_neg
    exact (hd.tendsto_slope_zero.congr fun ε => by simp [div_eq_inv_mul]).mono_left
      (nhdsGT_le_nhdsNE 0)
  have c := (a.log one_ne_zero).sub (b.log one_ne_zero)
  have s := (TauCeti.Real.tendsto_tsum_log_pow_div_mul_factorial_nhds_one.comp hp).sub
    (TauCeti.Real.tendsto_tsum_log_pow_div_mul_factorial_nhds_one.comp hm)
  have t := c.add s
  rw [sub_self, sub_self, add_zero] at t
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨h0, h1⟩
  have l1 : Real.log (1 + ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have l2 : Real.log (1 - ε) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
  rw [TauCeti.Real.li_def, TauCeti.Real.li_def, Real.log_div l1 h0.ne',
    Real.log_div (neg_ne_zero.mpr l2) h0.ne', Real.log_neg_eq_log]
  simp only [Function.comp]
  ring

/-- "`li(x) = ∫₀ˣ dt / log t`, where the infinite parts on both sides of `t = 1` cancel": leave out
the numbers from `1 - ε` to `1 + ε` and let `ε` tend to `0`. -/
theorem principal_value {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..(1 - ε), 1 / Real.log t) +
      ∫ t in (1 + ε)..x, 1 / Real.log t) (𝓝[>] 0) (𝓝 (li x)) := by
  have h : Tendsto (fun ε : ℝ => li x - (li (1 + ε) - li (1 - ε))) (𝓝[>] 0) (𝓝 (li x)) := by
    simpa using tendsto_const_nhds.sub cancel
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨h0, h1⟩
  simp only [one_div]
  rw [← li_below (by linarith) (by linarith),
    TauCeti.Real.integral_inv_log_eq_li_sub_li (by linarith) hx]
  ring

/-- "The line lies on the curve": `π(x) / li(x)` tends to `1`. -/
theorem on_the_curve : Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) / li x) atTop (𝓝 1) := by
  have a : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have b := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.add (a.const_mul (li 2))
  rw [mul_zero, add_zero] at b
  have c := Primes.pnt.div b one_ne_zero
  rw [div_one] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have l : 0 < Real.log x := Real.log_pos hx
  have x0 : 0 < x := by linarith
  simp only [Pi.div_apply]
  rw [TauCeti.Real.li_eq_logIntegral_add_li_two hx,
    show TauCeti.Real.logIntegral x * Real.log x / x + li 2 * (Real.log x / x) =
      (TauCeti.Real.logIntegral x + li 2) * Real.log x / x by ring,
    div_div_div_cancel_right₀ x0.ne', mul_div_mul_right _ _ l.ne']

/-! ### Its value at ten million -/

lemma log_ten : 2.3025850925 < Real.log 10 ∧ Real.log 10 < 2.3025850935 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 3 / 128)
    (by rw [abs_of_pos] <;> norm_num) 7)
  have two := abs_le.mp Real.log_two_near_10
  have e : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (125 / 128) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, show (10 : ℝ) * Real.log 2 = (10 : ℕ) * Real.log 2 by
      norm_num, ← Real.log_pow, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 128)] at h
  norm_num [sum_range_succ] at h two
  constructor <;> linarith

/-- "Near a thousand the steps are about `7` apart, near ten million about `16`. That is the natural
logarithm of the place where one stands." -/
theorem steps : |Real.log 1000 - 6.9| < 0.01 ∧ |Real.log 10000000 - 16.1| < 0.02 := by
  obtain ⟨a, b⟩ := log_ten
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, show (10000000 : ℝ) = 10 ^ 7 by norm_num,
    Real.log_pow, Real.log_pow, abs_lt, abs_lt]
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The terms of the series for `li`. -/
noncomputable def term (u : ℝ) (n : ℕ) : ℝ := u ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ))

lemma tail {u : ℝ} (h0 : 0 < u) (h1 : u < 17) :
    Summable (term u) ∧ ∑' n, term u (n + 60) ≤ 2 * term u 60 := by
  have pos (n : ℕ) : 0 < term u n := by unfold term; positivity
  have step (n : ℕ) (hn : 60 ≤ n) : term u (n + 1) ≤ term u n * (1 / 2) := by
    have : term u (n + 1) = term u n * (u * (n + 1) / ((n + 2) * (n + 2))) := by
      unfold term
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (pos n).le
    have n60 : (60 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have geo (j : ℕ) : term u (j + 60) ≤ term u 60 * (1 / 2) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := step (j + 60) (by omega)
      rw [show j + 1 + 60 = j + 60 + 1 by ring, pow_succ]
      nlinarith
  have g := summable_geometric_two.mul_left (term u 60)
  have s : Summable fun j => term u (j + 60) :=
    g.of_nonneg_of_le (fun j => (pos _).le) geo
  refine ⟨(summable_nat_add_iff 60).mp s, (s.tsum_le_tsum geo g).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_two, mul_comm]

lemma lower_sum : (66491503 / 100 : ℚ) <
    ∑ n ∈ range 60, (1611809564 / 100000000 : ℚ) ^ (n + 1) / (((n : ℚ) + 1) * ((n + 1)! : ℚ)) := by
  decide +kernel

lemma upper_sum : ∑ n ∈ range 60,
      (1611809566 / 100000000 : ℚ) ^ (n + 1) / (((n : ℚ) + 1) * ((n + 1)! : ℚ)) +
    2 * ((1611809566 / 100000000 : ℚ) ^ 61 / (61 * (61 ! : ℚ))) < 66491507 / 100 := by
  decide +kernel

set_option maxRecDepth 4000 in
lemma low_term {u : ℝ} (hu : 1611809564 / 100000000 ≤ u) :
    66491503 / 100 < ∑ n ∈ range 60, term u n := by
  have h := (Rat.cast_lt (K := ℝ)).mpr lower_sum
  push_cast at h
  refine lt_of_lt_of_le h (sum_le_sum fun n _ => ?_)
  unfold term
  gcongr

set_option maxRecDepth 4000 in
lemma high_term {u : ℝ} (h0 : 0 < u) (hu : u ≤ 1611809566 / 100000000) :
    ∑ n ∈ range 60, term u n + 2 * term u 60 < 66491507 / 100 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr upper_sum
  push_cast at h
  have e : term u 60 = u ^ 61 / (61 * (61 ! : ℝ)) := by
    unfold term; push_cast; norm_num only
  rw [e]
  refine lt_of_le_of_lt (add_le_add (sum_le_sum fun n _ => ?_) ?_) h
  · unfold term; gcongr
  · gcongr

set_option maxRecDepth 4000 in
/-- "The rule promises `664,918` primes": `li(10000000)` lies between `664918` and `664919`, in fact
between `664918.3` and `664918.5`. -/
theorem promise : 664918.3 < li 10000000 ∧ li 10000000 < 664918.5 := by
  obtain ⟨a, b⟩ := log_ten
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log 10000000 := ⟨_, rfl⟩
  have e : u = 7 * Real.log 10 := by
    rw [hu, show (10000000 : ℝ) = 10 ^ 7 by norm_num, Real.log_pow]; norm_num
  have u1 : 16.11809564 < u := by rw [e]; linarith
  have u2 : u < 16.11809566 := by rw [e]; linarith
  have u0 : 0 < u := by linarith
  have g1 := TauCeti.eulerMascheroniConstant_gt_d5
  have g2 := TauCeti.eulerMascheroniConstant_lt_d5
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have l1 : 2.7725 < Real.log u := by
    have := Real.log_lt_log (by norm_num) (by linarith : (16 : ℝ) < u)
    linarith
  have l2 : Real.log u < 2.7801 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 16)
    rw [Real.log_div u0.ne' (by norm_num)] at h
    linarith
  obtain ⟨s, t⟩ := tail u0 (by linarith)
  have pos (n : ℕ) : 0 < term u n := by unfold term; positivity
  have split := s.sum_add_tsum_nat_add 60
  have low := low_term (u := u) (by linarith)
  have high := high_term u0 (by linarith)
  have nn : 0 ≤ ∑' n, term u (n + 60) := tsum_nonneg fun n => (pos _).le
  have d : li 10000000 = Real.eulerMascheroniConstant + Real.log u + ∑' n, term u n := by
    rw [TauCeti.Real.li_def, ← hu]; rfl
  rw [d, ← split]
  clear hu d e
  constructor <;> linarith

/-- At ten million the staircase is below the gold curve: `664,579` primes, and the rule promises
`664,918`. -/
theorem below : (π 10000000 : ℝ) = 664579 ∧ (π 10000000 : ℝ) < li 10000000 := by
  rw [Primes3.ten_million]
  refine ⟨by norm_num, lt_trans ?_ promise.1⟩
  norm_num

/-! ### The zeros and the waves -/

/-- "The zeros lie in pairs `β` and `1 - β`": with a zero `β + iγ` in the strip also `1 - β + iγ` is
one, at the same height, and so are the two mirror images below. -/
theorem pairs {ρ : ℂ} (h : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta ((1 - ρ.re : ℝ) + ρ.im * I) = 0 ∧ riemannZeta (conj ρ) = 0 ∧
      riemannZeta (1 - ρ) = 0 := by
  have refl {s : ℂ} (h : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
      riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub (fun n e => ?_) (fun e => ?_), h, mul_zero]
    · rw [e] at h0; simp at h0; linarith [n.cast_nonneg (α := ℝ)]
    · rw [e] at h1; simp at h1
  have c : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, h, map_zero]
  refine ⟨?_, c, refl h h0 h1⟩
  have := refl c (by simpa) (by simpa)
  convert this using 2
  apply Complex.ext <;> simp

/-- One wave of the formula for `ψ`: a zero `ρ = β + iγ` and its mirror image together contribute
`2 x^β / |ρ| · cos(γ log x - arg ρ)`. So `γ` is a frequency, `β` says how fast the wave grows, and
the wave is quieter in proportion to `1/|ρ|`. -/
theorem wave {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ ≠ 0) :
    (x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (conj ρ) / conj ρ =
      ((2 * x ^ ρ.re / ‖ρ‖ * Real.cos (ρ.im * Real.log x - arg ρ) : ℝ) : ℂ) := by
  have c : (x : ℂ) ^ (conj ρ) / conj ρ = conj ((x : ℂ) ^ ρ / ρ) := by
    rw [map_div₀, Complex.cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact
      Real.pi_pos.ne), conj_ofReal]
  have n : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ
  have p : (x : ℂ) ^ ρ / ρ =
      ((x ^ ρ.re / ‖ρ‖ : ℝ) : ℂ) * exp ((ρ.im * Real.log x - arg ρ : ℝ) * I) := by
    have q : ρ = ‖ρ‖ * exp (arg ρ * I) := (norm_mul_exp_arg_mul_I ρ).symm
    have r : (x : ℂ) ^ ρ = ((x ^ ρ.re : ℝ) : ℂ) * exp ((ρ.im * Real.log x : ℝ) * I) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), Real.rpow_def_of_pos hx, ofReal_exp,
        ← exp_add, ← ofReal_log hx.le]
      congr 1
      conv_lhs => rw [← re_add_im ρ]
      push_cast; ring
    have w : exp (arg ρ * I) ≠ 0 := exp_ne_zero _
    have n' : (‖ρ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr n
    rw [r, ofReal_sub, sub_mul, exp_sub, div_eq_iff hρ]
    calc _ = ((x ^ ρ.re : ℝ) : ℂ) * exp ((ρ.im * Real.log x : ℝ) * I) / (‖ρ‖ * exp (arg ρ * I)) *
          (‖ρ‖ * exp (arg ρ * I)) := by field_simp
      _ = _ := by
        rw [← q, div_mul_cancel₀ _ hρ]
        push_cast
        field_simp
        rw [mul_comm I]
        exact q.symm
  rw [c, add_conj, p, re_ofReal_mul, exp_ofReal_mul_I_re]
  congr 1
  ring

/-- "The Riemann hypothesis says that all `β` are `1/2`. … The error would then be at most a multiple
of `√x log x`." The converse holds too, so that the statement on the primes says exactly the same as
the statement on the zeros. -/
theorem riemann_hypothesis :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) ↔
      ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |(π ⌊x⌋₊ : ℝ) - li x| ≤ C * √x * Real.log x := by
  have key := Arche.Lessons.ExplicitFormula.RiemannHypothesis.equivalent.out 1 3
  have e {x : ℝ} (hx : 2 ≤ x) : ∫ u in (2 : ℝ)..x, 1 / Real.log u = li x - li 2 := by
    simp only [one_div]
    exact TauCeti.Real.integral_inv_log_eq_li_sub_li one_lt_two (by linarith)
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have big {x : ℝ} (hx : 2 ≤ x) : |li 2| ≤ |li 2| / Real.log 2 * √x * Real.log x := by
    have a : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
    have b : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
    calc |li 2| = |li 2| / Real.log 2 * 1 * Real.log 2 := by field_simp
      _ ≤ _ := by gcongr
  rw [key]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C + |li 2| / Real.log 2, fun x hx => ?_⟩
    have a := h x hx
    rw [e hx] at a
    have b := abs_sub ((π ⌊x⌋₊ : ℝ) - (li x - li 2)) (li 2)
    rw [show (π ⌊x⌋₊ : ℝ) - (li x - li 2) - li 2 = π ⌊x⌋₊ - li x by ring] at b
    have c := big hx
    linarith
  · rintro ⟨C, h⟩
    refine ⟨C + |li 2| / Real.log 2, fun x hx => ?_⟩
    have a := h x hx
    rw [e hx]
    have b := abs_add_le ((π ⌊x⌋₊ : ℝ) - li x) (li 2)
    rw [show (π ⌊x⌋₊ : ℝ) - li x + li 2 = π ⌊x⌋₊ - (li x - li 2) by ring] at b
    have c := big hx
    linarith

/-- The zeros of `ζ` in the strip whose height is at most `T`, above and below. -/
def zerosUpTo (T : ℝ) : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- "For every `x > 1` that is not a power of a prime, `ψ(x) = x - ∑ x^ρ/ρ - log 2π - ½ log(1 -
1/x²)`, where `ρ` runs over the zeros of `ζ` in the strip, from the lowest upwards, each together
with its mirror image below." There are finitely many zeros up to each height `T`, and as `T` grows
the right side with the zeros up to `T` tends to `ψ(x)`. A zero counts as often as its order says. -/
theorem formula : (∀ T : ℝ, (zerosUpTo T).Finite) ∧
    ∀ x : ℝ, 1 < x → (∀ n : ℕ, IsPrimePow n → (n : ℝ) ≠ x) →
      Tendsto (fun T : ℝ => (x : ℂ) -
          ∑ᶠ ρ ∈ zerosUpTo T, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
          Real.log (2 * Real.pi) - ((1 / 2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 (ψ x)) := by
  have box (T : ℝ) : zerosUpTo T = Arche.Lessons.ExplicitFormula.Zeros.box T := by
    ext ρ
    rw [mem_coe, Arche.Lessons.ExplicitFormula.Zeros.memBox]
    simp only [zerosUpTo, Arche.Lessons.ExplicitFormula.Zeros.strip, Set.mem_ofPred_eq, and_assoc]
  refine ⟨fun T => by rw [box]; exact finite_toSet _, fun x hx np => ?_⟩
  have side (T : ℝ) : (x : ℂ) -
      ∑ᶠ ρ ∈ zerosUpTo T, (analyticOrderNatAt riemannZeta ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      Real.log (2 * Real.pi) - ((1 / 2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ) =
      Arche.Lessons.ExplicitFormula.Formula.side x T := by
    rw [box, finsum_mem_coe_finset]; rfl
  simp only [side]
  rcases lt_or_ge x 2 with h2 | h2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2, ofReal_zero]
    exact Primes4.formula hx h2
  have h := Arche.Lessons.ExplicitFormula.Formula.formula.2 x h2
  have p : Arche.Lessons.ExplicitFormula.FormulaSum.psi0 x = ψ x := by
    have z : (if (⌊x⌋₊ : ℝ) = x then ArithmeticFunction.vonMangoldt ⌊x⌋₊ / 2 else 0) = 0 := by
      split_ifs with q
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun r => np _ r q, zero_div]
      · rfl
    rw [Arche.Lessons.ExplicitFormula.FormulaSum.psi0, z, sub_zero]
    rfl
  rw [p] at h
  have k := ((tendsto_const_nhds (x := (x : ℂ))).sub h).sub_const
    ((Real.log (2 * Real.pi) : ℂ) + ((1 / 2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ))
  convert k using 2 with T
  · rw [Arche.Lessons.ExplicitFormula.Formula.side]; ring
  · ring

end Arche.Developments.Treatises.Primes2
