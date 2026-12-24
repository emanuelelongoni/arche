import Mathlib
import Arche.Lessons.AnalyticPrimes.ThetaIntegral

namespace Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
open Real Chebyshev Finset Filter Topology
noncomputable section

/-- nt.analytic.prime-number-theorem.proof, the two finite comparisons of step 2. -/
theorem comparisons (x e : ℝ) (hx : 1 < x) (he : 0 < e) (he' : e < 1) :
    theta x ≤ (⌊x⌋₊.primeCounting : ℝ) * log x ∧
    (1-e) * log x * (⌊x⌋₊.primeCounting - x ^ (1-e)) ≤ theta x := by
  let y := x ^ (1-e)
  have hy : 0 < y := by unfold y; positivity
  have hx' : 0 < x := by linarith
  have hlog := log_pos hx
  let s := Nat.primesLE ⌊x⌋₊
  let t := Nat.primesLE ⌊y⌋₊
  have sub : t ⊆ s := Nat.primesLE_mono (Nat.floor_mono
    (show y ≤ x from Real.rpow_le_self_of_one_le hx.le (by linarith)))
  have ht : (t.card : ℝ) ≤ y := by
    refine le_trans ?_ (Nat.floor_le hy.le)
    have h : t ⊆ Ioc 0 ⌊y⌋₊ := fun p hp =>
      mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
    exact_mod_cast (show t.card ≤ ⌊y⌋₊ by simpa using card_le_card h)
  rw [theta_eq_sum_primesLE, ← Nat.primesLE_card_eq_primeCounting]
  constructor
  · calc
      _ ≤ ∑ _p ∈ s, log x := sum_le_sum fun p hp => log_le_log
        (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
        ((Nat.le_floor_iff hx'.le).mp (Nat.mem_primesLE.mp hp).1)
      _ = _ := by simp [s]
  · have hc : ((s \ t).card : ℝ) = s.card - (t.card : ℝ) := by
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    calc
      _ ≤ (1-e)*log x * ((s \ t).card : ℝ) := by
        rw [hc]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (by positivity)
      _ = ∑ _p ∈ s \ t, (1-e)*log x := by simp [mul_comm]
      _ ≤ ∑ p ∈ s \ t, log p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
        have hlt : ⌊y⌋₊ < p := lt_of_not_ge fun h =>
          h₂ (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp h₁).2⟩)
        rw [← log_rpow hx']
        exact log_le_log hy ((Nat.floor_lt hy.le).mp hlt).le
      _ ≤ ∑ p ∈ s, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)

private lemma integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => (theta t - t) / t^2) MeasureTheory.volume a b := by
  have pos : ∀ t ∈ Set.uIcc a b, t^2 ≠ 0 := fun t ht =>
    pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'
  have h : IntervalIntegrable (fun t => theta t - t) MeasureTheory.volume a b :=
    (theta_mono.intervalIntegrable).sub (continuous_id'.intervalIntegrable a b)
  simp only [div_eq_mul_inv]
  exact h.mul_continuousOn ((continuous_pow 2).continuousOn.inv₀ pos)

private lemma modelIntegrable {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => (c - t) / t^2) MeasureTheory.volume a b := by
  have pos : ∀ t ∈ Set.uIcc a b, t^2 ≠ 0 := fun t ht =>
    pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'
  exact ((continuous_const.sub continuous_id).continuousOn.div
    (continuous_pow 2).continuousOn pos).intervalIntegrable

/-- The substitution `t = x * u` makes the comparison integral independent of `x`. -/
private lemma scale (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in x*a..x*b, (c*x - t) / t^2 = ∫ u in a..b, (c-u) / u^2 := by
  rw [← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · field_simp

/-- Convergence of the integral: over the window from `x*a` to `x*b` it tends to zero. -/
private lemma window {L : ℝ}
    (hL : Tendsto (fun X => ∫ x in (1:ℝ)..X, (theta x - x) / x^2) atTop (𝓝 L))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => ∫ t in x*a..x*b, (theta t - t) / t^2) atTop (𝓝 0) := by
  have h := (hL.comp (tendsto_id.atTop_mul_const hb)).sub
    (hL.comp (tendsto_id.atTop_mul_const ha))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact intervalIntegral.integral_interval_sub_left
    (integrable one_pos (by simp only [id]; positivity))
    (integrable one_pos (by simp only [id]; positivity))

/-- nt.analytic.prime-number-theorem.proof, step 1. If `θ x ≥ c x` for arbitrarily large `x` with
`c > 1`, or `θ x ≤ c x` with `c < 1`, the integral changes by a fixed amount again and again. -/
theorem weighted
    (H : ∃ L : ℝ, Tendsto (fun X => ∫ x in (1:ℝ)..X, (theta x - x) / x^2) atTop (𝓝 L)) :
    Tendsto (fun x => theta x / x) atTop (𝓝 1) := by
  obtain ⟨L, hL⟩ := H
  have lower : ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ x in atTop, c * x < theta x := by
    intro c hc hc1
    have neg : ∫ u in c..1, (c-u) / u^2 < 0 := by
      have : 0 < ∫ u in c..1, -((c-u) / u^2) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (modelIntegrable c hc one_pos).neg
          (fun u hu => by
            rw [← neg_div]
            exact div_pos (by linarith [hu.1]) (pow_pos (hc.trans hu.1) 2)) hc1
      rw [intervalIntegral.integral_neg] at this
      linarith
    filter_upwards [(window hL hc one_pos).eventually_const_lt neg, eventually_gt_atTop 0]
      with x hw hx
    by_contra! bad
    refine hw.not_ge ?_
    rw [← scale c 1 c hx]
    refine intervalIntegral.integral_mono_on (by nlinarith)
      (integrable (by positivity) (by positivity))
      (modelIntegrable _ (by positivity) (by positivity)) fun t ht => ?_
    have : theta t ≤ theta x := theta_mono (by linarith [ht.2])
    gcongr
    linarith
  have upper : ∀ c : ℝ, 1 < c → ∀ᶠ x in atTop, theta x < c * x := by
    intro c hc
    have hc0 : 0 < c := by linarith
    have pos : 0 < ∫ u in (1:ℝ)..c, (c-u) / u^2 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (modelIntegrable c one_pos hc0)
        (fun u hu => div_pos (by linarith [hu.2]) (pow_pos (one_pos.trans hu.1) 2)) hc
    filter_upwards [(window hL one_pos hc0).eventually_lt_const pos, eventually_gt_atTop 0]
      with x hw hx
    by_contra! bad
    refine hw.not_ge ?_
    rw [← scale 1 c c hx]
    refine intervalIntegral.integral_mono_on (by nlinarith)
      (modelIntegrable _ (by positivity) (by positivity))
      (integrable (by positivity) (by positivity)) fun t ht => ?_
    have : theta x ≤ theta t := theta_mono (by linarith [ht.1])
    gcongr
    linarith
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hc, hc1⟩ := exists_between (max_lt ha one_pos)
    filter_upwards [lower c ((le_max_right _ _).trans_lt hc) hc1, eventually_gt_atTop 0]
      with x h hx
    exact ((le_max_left _ _).trans_lt hc).trans ((lt_div_iff₀ hx).mpr h)
  · filter_upwards [upper a ha, eventually_gt_atTop 0] with x h hx
    exact (div_lt_iff₀ hx).mpr h

/-- nt.analytic.prime-number-theorem.proof, step 2. First `x → ∞`, then `ε → 0`. -/
theorem counting (h : Tendsto (fun x => theta x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * log x / x) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [h.eventually_const_lt ha, eventually_gt_atTop 1] with x hx h1
    refine hx.trans_le ?_
    have := (comparisons x (1/2) h1 (by norm_num) (by norm_num)).1
    gcongr
  · let e := (a-1) / (2*a)
    have he : 0 < e := div_pos (by linarith) (by linarith)
    have hd : 1 - e = (a+1) / (2*a) := by unfold e; field_simp; ring
    have he' : 0 < 1 - e := by rw [hd]; exact div_pos (by linarith) (by linarith)
    have lim : Tendsto (fun x => 1/(1-e) * (theta x / x) + log x / x^e) atTop
        (𝓝 (1/(1-e) * 1 + 0)) :=
      (h.const_mul _).add (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
    have small : 1/(1-e) * 1 + 0 < a := by
      rw [hd, mul_one, add_zero, one_div_div, div_lt_iff₀ (by linarith)]
      nlinarith
    filter_upwards [lim.eventually_lt_const small, eventually_gt_atTop 1] with x hx h1
    refine lt_of_le_of_lt ?_ hx
    have h0 : 0 < x := by linarith
    have hc := (comparisons x e h1 he (by linarith)).2
    have hp : x^(1-e) = x / x^e := by rw [rpow_sub h0, rpow_one]
    have hq : 0 < x^e := by positivity
    rw [hp] at hc
    rw [div_le_iff₀ h0]
    calc _ = 1/(1-e) * ((1-e) * log x * (⌊x⌋₊.primeCounting - x / x^e)) + log x * (x / x^e) := by
          field_simp; ring
      _ ≤ 1/(1-e) * theta x + log x * (x / x^e) := by gcongr
      _ = _ := by field_simp

/-- Both limits of nt.analytic.prime-number-theorem, from the convergence of the integral. -/
theorem ofIntegral
    (H : ∃ L : ℝ, Tendsto (fun X => ∫ x in (1:ℝ)..X, (theta x - x) / x^2) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * log x / x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => 1/x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p) atTop (𝓝 1) := by
  have h := weighted H
  refine ⟨counting h, h.congr fun x => ?_⟩
  rw [theta_eq_sum_primesLE, one_div, div_eq_inv_mul]

/-- nt.analytic.prime-number-theorem.proof: for real `x → ∞`, `π(x) ln x / x → 1` and
`(1/x) ∑_{p ≤ x} ln p → 1`. -/
theorem primeNumberTheorem :
    Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * log x / x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => 1/x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p) atTop (𝓝 1) :=
  ofIntegral ThetaIntegral.thetaIntegral.2

end
end Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
