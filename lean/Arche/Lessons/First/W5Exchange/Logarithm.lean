import Arche.Lessons.First.W5Exchange.Parameter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of `(x - 1) / ln x` over `[0, 1]`

The integral with the parameter `t` in the exponent is differentiated with the theorem
`ana.exchange.parameter`, which is certified in `Parameter.lean`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Lessons.First.W5Exchange.Logarithm

/-- The function of the problem: `0` for `x = 0`, `t` for `x = 1`, and `(x ^ t - 1) / ln x` for
the other `x`. -/
noncomputable def f (t x : ℝ) : ℝ :=
  if x = 0 then 0 else if x = 1 then t else (x ^ t - 1) / Real.log x

/-- The integral with the parameter `t`. -/
noncomputable def F (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f t x

theorem f_zero (t : ℝ) : f t 0 = 0 := by simp [f]

theorem f_one (t : ℝ) : f t 1 = t := by simp [f]

theorem f_of_ne {t x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) : f t x = (x ^ t - 1) / Real.log x := by
  simp [f, h0, h1]

theorem log_ne {x : ℝ} (h0 : 0 < x) (h1 : x ≠ 1) : Real.log x ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one h0 h1

/-- For `x > 0` the power `x ^ u` is continuous in `u`. -/
theorem power_continuous {x : ℝ} (h0 : 0 < x) : Continuous fun u : ℝ => x ^ u :=
  Real.continuous_const_rpow h0.ne'

/-- Part (a), the formula `f(t, x) = ∫₀ᵗ x ^ u du` for `0 < x ≤ 1`. -/
theorem f_eq_integral (t : ℝ) {x : ℝ} (h0 : 0 < x) : f t x = ∫ u in (0 : ℝ)..t, x ^ u := by
  by_cases h1 : x = 1
  · subst h1; simp [f_one]
  · -- The function `x ^ u / ln x` of `u` has the derivative `x ^ u`.
    have hd (u : ℝ) : HasDerivAt (fun u : ℝ => x ^ u / Real.log x) (x ^ u) u := by
      have := (Real.hasStrictDerivAt_const_rpow h0 u).hasDerivAt.div_const (Real.log x)
      rwa [mul_div_cancel_right₀ _ (log_ne h0 h1)] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((power_continuous h0).intervalIntegrable _ _), f_of_ne h0.ne' h1, Real.rpow_zero, sub_div]

/-- Part (a). The function `x ^ u` is continuous for `u > 0` and `0 ≤ x ≤ 1`. -/
theorem power_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1) (Ioi 0 ×ˢ Icc 0 1) := by
  rintro ⟨u, x⟩ ⟨hu, hx⟩
  have hu : 0 < u := hu
  rcases hx.1.eq_or_lt with h | h
  · -- At `(u, 0)` use `0 ≤ x' ^ u' ≤ x' ^ (u / 2)` for `u' ≥ u / 2`.
    have h : x = 0 := h.symm
    subst h
    have lim : Tendsto (fun p : ℝ × ℝ => p.2 ^ (u / 2)) (𝓝[Ioi 0 ×ˢ Icc 0 1] (u, 0)) (𝓝 0) := by
      have c : ContinuousAt (fun p : ℝ × ℝ => p.2 ^ (u / 2)) (u, 0) :=
        ContinuousAt.comp (g := fun x : ℝ => x ^ (u / 2)) (f := fun p : ℝ × ℝ => p.2)
          (Real.continuousAt_rpow_const 0 (u / 2) (Or.inr (half_pos hu).le)) continuousAt_snd
      have := c.tendsto
      simp only [Real.zero_rpow (half_pos hu).ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have near : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioi 0 ×ˢ Icc 0 1] (u, 0), u / 2 < p.1 :=
      nhdsWithin_le_nhds (continuousAt_fst.eventually (lt_mem_nhds (half_lt_self hu)))
    change Tendsto _ _ (𝓝 ((0 : ℝ) ^ u))
    rw [Real.zero_rpow hu.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp using Real.rpow_nonneg hp.2.1 _
    · filter_upwards [self_mem_nhdsWithin, near] with p hp hpu
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp hp.2.1 hp.2.2 hpu.le
        fun _ e => absurd e ((half_pos hu).trans hpu).ne'
  · -- At the other points `x ^ u = e ^ (u ln x)`.
    have e : (fun p : ℝ × ℝ => p.2 ^ p.1) =ᶠ[𝓝 (u, x)] fun p => Real.exp (Real.log p.2 * p.1) := by
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h)] with p hp
      exact Real.rpow_def_of_pos hp _
    refine (ContinuousAt.congr ?_ e.symm).continuousWithinAt
    exact Real.continuous_exp.continuousAt.comp
      (((Real.continuousAt_log h.ne').comp (f := fun p : ℝ × ℝ => p.2) continuousAt_snd).mul
        continuousAt_fst)

/-- For `u ≥ 0` and `0 < x ≤ 1` the integrand lies between `0` and `1`. -/
theorem power_bounds {x u : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hu : 0 ≤ u) :
    0 ≤ x ^ u ∧ x ^ u ≤ 1 :=
  ⟨Real.rpow_nonneg h0.le _, Real.rpow_le_one h0.le h1 hu⟩

/-- Part (a), the bound `|f(t, x) - f(t', x)| ≤ |t - t'|`. -/
theorem f_lipschitz {t t' x : ℝ} (ht : 0 < t) (ht' : 0 < t') (hx : x ∈ Icc (0 : ℝ) 1) :
    |f t x - f t' x| ≤ |t - t'| := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, f_zero, f_zero, sub_zero, abs_zero]; exact abs_nonneg _
  · have i (p q : ℝ) : IntervalIntegrable (fun u : ℝ => x ^ u) volume p q :=
      (power_continuous h).intervalIntegrable _ _
    rw [f_eq_integral t h, f_eq_integral t' h,
      intervalIntegral.integral_interval_sub_left (i _ _) (i _ _), ← Real.norm_eq_abs,
      ← one_mul |t - t'|]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu0 : 0 ≤ u := ((lt_min ht' ht).trans hu.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (power_bounds h hx.2 hu0).1]
    exact (power_bounds h hx.2 hu0).2

/-- Part (a). For each `t > 0` the function `x ↦ f(t, x)` is continuous on `[0, 1]`. -/
theorem f_continuous_right {t : ℝ} (ht : 0 < t) : ContinuousOn (f t) (Icc 0 1) := by
  intro x hx
  by_cases h0 : x = 0
  · -- For `x → 0` the numerator tends to `-1` and `ln x → -∞`.
    subst h0
    rw [← continuousWithinAt_sdiff_self]
    change Tendsto _ _ (𝓝 (f t 0))
    rw [f_zero]
    have num : Tendsto (fun x : ℝ => x ^ t - 1) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 (-1)) := by
      have := ((Real.continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto.sub_const 1)
      rw [Real.zero_rpow ht.ne', zero_sub] at this
      exact this.mono_left nhdsWithin_le_nhds
    have den : Tendsto Real.log (𝓝[Icc 0 1 \ {0}] 0) atBot :=
      Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => hx.2)
    refine (num.div_atBot den).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
      with x hx hx1
    exact (f_of_ne hx.2 hx1.ne).symm
  by_cases h1 : x = 1
  · -- For `x → 1` put `v = ln x`: the quotient `(e ^ (t v) - 1) / v` tends to `t`.
    subst h1
    rw [← continuousWithinAt_sdiff_self]
    change Tendsto _ _ (𝓝 (f t 1))
    rw [f_one]
    have der : HasDerivAt (fun v : ℝ => Real.exp (t * v)) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).exp
    have quo := hasDerivAt_iff_tendsto_slope.mp der
    have sub : Tendsto Real.log (𝓝[Icc 0 1 \ {1}] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (Real.continuousAt_log one_ne_zero).tendsto
        rw [Real.log_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))]
          with x hx hx0 using log_ne hx0 hx.2
    refine (quo.comp sub).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one' ℝ))]
      with x hx hx0
    rw [f_of_ne hx0.ne' hx.2, Function.comp_apply, slope_def_field, mul_zero, Real.exp_zero,
      sub_zero, Real.rpow_def_of_pos hx0, mul_comm t]
  · -- For `0 < x < 1` this is clear from the formula.
    have e : f t =ᶠ[𝓝 x] fun x => (x ^ t - 1) / Real.log x := by
      filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with y hy0 hy1
      exact f_of_ne hy0 hy1
    refine (ContinuousAt.congr ?_ e.symm).continuousWithinAt
    exact ((Real.continuousAt_rpow_const x t (Or.inl h0)).sub continuousAt_const).div
      (Real.continuousAt_log h0) (log_ne (lt_of_le_of_ne hx.1 (Ne.symm h0)) h1)

/-- Part (a). The function `f` is continuous on `(0, ∞) × [0, 1]`. -/
theorem f_continuousOn : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Icc 0 1) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht : 0 < t := ht
  have c : Tendsto (fun p : ℝ × ℝ => f t p.2) (𝓝[Ioi 0 ×ˢ Icc 0 1] (t, x)) (𝓝 (f t x)) :=
    (f_continuous_right ht x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with p hp using hp.2⟩)
  have d : Tendsto (fun p : ℝ × ℝ => |p.1 - t|) (𝓝[Ioi 0 ×ˢ Icc 0 1] (t, x)) (𝓝 0) := by
    have : ContinuousAt (fun p : ℝ × ℝ => |p.1 - t|) (t, x) := by fun_prop
    have := this.tendsto
    simp only [sub_self, abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have z : Tendsto (fun p : ℝ × ℝ => f p.1 p.2 - f t p.2) (𝓝[Ioi 0 ×ˢ Icc 0 1] (t, x)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ d
    filter_upwards [self_mem_nhdsWithin] with p hp using f_lipschitz hp.1 ht hp.2
  have := z.add c
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- Part (a). For each `x` in `[0, 1]` the derivative of `f` with respect to `t` is `x ^ t`. -/
theorem f_hasDerivAt {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => f s x) (x ^ t) t := by
  by_cases h0 : x = 0
  · subst h0
    simp only [f_zero, Real.zero_rpow ht.ne']
    exact hasDerivAt_const _ _
  by_cases h1 : x = 1
  · subst h1
    simp only [f_one, Real.one_rpow]
    exact hasDerivAt_id' t
  · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    simp only [f_of_ne h0 h1]
    have := ((Real.hasStrictDerivAt_const_rpow hpos t).hasDerivAt.sub_const 1).div_const
      (Real.log x)
    rwa [mul_div_cancel_right₀ _ (log_ne hpos h1)] at this

/-- Part (b). Differentiate under the integral. -/
theorem F_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt F (1 / (t + 1)) t := by
  have h := Parameter.exchange_parameter (J := Ioi 0) ordConnected_Ioi
    ⟨1, zero_lt_one' ℝ, 2, zero_lt_two' ℝ, by norm_num⟩ zero_lt_one (f := f)
    (f' := fun t x => x ^ t) f_continuousOn
    (fun x hx s hs => (f_hasDerivAt hs hx).hasDerivWithinAt) power_continuousOn t ht
  have e : ∫ x in (0 : ℝ)..1, x ^ t = 1 / (t + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero]
  rw [e] at h
  exact h.hasDerivAt (Ioi_mem_nhds ht)

/-- Part (c), the bounds `0 ≤ f(t, x) ≤ t`. -/
theorem f_bounds {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f t x ∧ f t x ≤ t := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, f_zero]; exact ⟨le_rfl, ht.le⟩
  · rw [f_eq_integral t h]
    refine ⟨intervalIntegral.integral_nonneg ht.le fun u hu => (power_bounds h hx.2 hu.1).1, ?_⟩
    have := intervalIntegral.integral_mono_on ht.le
      ((power_continuous h).intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) fun u hu => (power_bounds h hx.2 hu.1).2
    simpa using this

/-- Part (c), the bounds `0 ≤ F(t) ≤ t`. -/
theorem F_bounds {t : ℝ} (ht : 0 < t) : 0 ≤ F t ∧ F t ≤ t := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun x hx => (f_bounds ht hx).1, ?_⟩
  have i : IntervalIntegrable (f t) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact f_continuous_right ht)
  have := intervalIntegral.integral_mono_on zero_le_one i
    (intervalIntegrable_const (c := t)) fun x hx => (f_bounds ht hx).2
  simpa [F] using this

/-- Part (c). For `0 < s < t` integrate `F'` from `s` to `t`. -/
theorem F_sub {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    F t - F s = Real.log (t + 1) - Real.log (s + 1) := by
  have pos {u : ℝ} (hu : u ∈ uIcc s t) : 0 < u := by
    rw [uIcc_of_le hst.le] at hu; exact hs.trans_le hu.1
  have i : IntervalIntegrable (fun u : ℝ => 1 / (u + 1)) volume s t := by
    refine ContinuousOn.intervalIntegrable fun u hu => ContinuousAt.continuousWithinAt ?_
    have : u + 1 ≠ 0 := by linarith [pos hu]
    fun_prop (disch := assumption)
  have h1 : ∫ u in s..t, 1 / (u + 1) = F t - F s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => F_hasDerivAt (pos hu)) i
  have h2 : ∫ u in s..t, 1 / (u + 1) = Real.log (t + 1) - Real.log (s + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.log (u + 1))
      (fun u hu => ((hasDerivAt_id' u).add_const 1).log (by linarith [pos hu])) i
  rw [← h1, h2]

/-- Part (c). Let `s → 0` to obtain `F(t) = ln (t + 1)`. -/
theorem F_eq {t : ℝ} (ht : 0 < t) : F t = Real.log (t + 1) := by
  have l1 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using (F_bounds hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (F_bounds hs).2
  have l2 : Tendsto (fun s : ℝ => Real.log (s + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => Real.log (s + 1)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have := this.tendsto
    rw [zero_add, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e : (fun s => F t - F s) =ᶠ[𝓝[>] 0] fun s => Real.log (t + 1) - Real.log (s + 1) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht)] with s hs hst
    exact F_sub hs hst
  have := tendsto_nhds_unique ((l1.const_sub (F t)).congr' e) (l2.const_sub (Real.log (t + 1)))
  simpa using this

/-- **`x.ana.exchange.logarithm.solution`.** Part (a): `f` is continuous on `(0, ∞) × [0, 1]` and
its derivative with respect to `t` is `x ^ t`. Part (b): `F'(t) = 1 / (t + 1)`. Part (c):
`0 ≤ f(t, x) ≤ t`, `F(t) = ln (t + 1)`, and the integral of `(x - 1) / ln x` is `ln 2`. -/
theorem logarithm :
    (ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Icc 0 1) ∧
      ∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f s x) (x ^ t) t) ∧
    (∀ t > 0, HasDerivAt F (1 / (t + 1)) t) ∧
    (∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f t x ∧ f t x ≤ t) ∧
    (∀ t > 0, F t = Real.log (t + 1)) ∧ F 1 = Real.log 2 ∧
    ∫ x in (0 : ℝ)..1, (x - 1) / Real.log x = Real.log 2 := by
  have h1 : F 1 = Real.log 2 := by rw [F_eq one_pos]; norm_num
  refine ⟨⟨f_continuousOn, fun t ht x hx => f_hasDerivAt ht hx⟩, fun t ht => F_hasDerivAt ht,
    fun t ht x hx => f_bounds ht hx, fun t ht => F_eq ht, h1, ?_⟩
  -- The two integrands differ only at the end point `1`.
  rw [← h1, F]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx hx'
  rw [uIoc_of_le zero_le_one] at hx'
  rw [f_of_ne hx'.1.ne' hx, Real.rpow_one]

end Arche.Lessons.First.W5Exchange.Logarithm
