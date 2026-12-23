import Arche.Lessons.InequalitiesTwo.Hardy

namespace Arche.Lessons.InequalitiesTwo.HardyEquality
open Real MeasureTheory Set Filter Hardy SharedA
open scoped ENNReal NNReal

variable {p q x : ℝ} {f : ℝ → ℝ}

lemma measurable_bound (p q : ℝ) (f : ℝ → ℝ) : Measurable (bound p q f) := by
  have m : Monotone fun x => ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t ^ p * t^(1/q)) :=
    fun a b h => lintegral_mono_set (Ioo_subset_Ioo_right h)
  exact ((measurable_id.pow_const _).const_mul _).ennreal_ofReal.mul m.measurable

/-- Equality in the result requires equality in the estimate for almost every `x`. -/
lemma estimate_eq (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f)
    (f0 : ∀ t, 0 < t → 0 ≤ f t) (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0))
    (e : ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p = (p/(p-1))^p * ∫ x in Ioi 0, f x ^ p) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), (∫ t in Ioo 0 x, f t)^p =
      q^(p-1) * x^((p-1)/q) * ∫ t in Ioo 0 x, f t ^ p * t^(1/q) := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith [(exponents hp hq).1]
  obtain ⟨int, i, -⟩ := hardy_real hp mf f0 hf
  have F0 (x) : 0 ≤ ∫ t in Ioo 0 x, f t := setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1
  have n1 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => ((∫ t in Ioo 0 x, f t)/x)^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact rpow_nonneg (div_nonneg (F0 x) (le_of_lt hx)) _
  have n2 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => f x ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using rpow_nonneg (f0 x hx) _
  have left : ∫⁻ x in Ioi 0, (F f x / ENNReal.ofReal x)^p =
      ENNReal.ofReal (∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx => integrand hp mf f0 hf hx,
      ofReal_integral_eq_lintegral_ofReal i n1]
  have right : ∫⁻ x in Ioi 0, ENNReal.ofReal (x^(-p)) * bound p q f x =
      ENNReal.ofReal (∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p) := by
    rw [exchange hp hq mf, ← ofReal_integral_eq_lintegral_ofReal hf n2,
      ← ENNReal.ofReal_mul (rpow_nonneg Q.le _), e, hq]
  have ae := ae_eq_of_ae_le_of_lintegral_le (μ := volume.restrict (Ioi 0))
    (f := fun x => (F f x / ENNReal.ofReal x)^p)
    (g := fun x => ENNReal.ofReal (x^(-p)) * bound p q f x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [quotient hp hx]
      gcongr
      exact step_one hp hq mf f0 hx)
    (by rw [left]; exact ENNReal.ofReal_ne_top)
    ((measurable_id.pow_const _).ennreal_ofReal.mul (measurable_bound p q f)).aemeasurable
    (by rw [left, right])
  filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with x hx x0
  have x0' : 0 < x := x0
  rw [quotient hp x0, ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos x0' _)).ne' ENNReal.ofReal_ne_top] at hx
  have nn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] fun t => f t ^ p * t^(1/q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (rpow_nonneg (f0 t ht.1) _) (rpow_nonneg ht.1.le _)
  have c : 0 ≤ q^(p-1) * x^((p-1)/q) := by positivity
  rw [bound, F_eq f0 (int x x0'), ← ofReal_integral_eq_lintegral_ofReal
      (finite hp hq mf f0 hf x) nn, ← ENNReal.ofReal_mul c,
    ENNReal.ofReal_rpow_of_nonneg (F0 x) P.le] at hx
  exact (ENNReal.ofReal_eq_ofReal_iff (rpow_nonneg (F0 x) _)
    (mul_nonneg c (integral_nonneg_of_ae nn))).mp hx

/-- Equality in the estimate at `x` forces `f^p = c/t` on `(0,x)`, and then `f = 0` there. -/
lemma vanish (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f)
    (f0 : ∀ t, 0 < t → 0 ≤ f t) (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0)) (hx : 0 < x)
    (e : (∫ t in Ioo 0 x, f t)^p =
      q^(p-1) * x^((p-1)/q) * ∫ t in Ioo 0 x, f t ^ p * t^(1/q)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 x)), f t ^ p = 0 := by
  obtain ⟨-, h, -, -⟩ := exponents hp hq
  obtain ⟨α, β, α0, β0, ne, ae⟩ := (point hp hq mf f0 hx (finite hp hq mf f0 hf x)).2.2 e
  have nz : NeZero (volume.restrict (Ioo 0 x)) := by
    refine ⟨fun k => ?_⟩
    have := Measure.restrict_eq_zero.mp k
    simp [hx.not_ge] at this
  have αp : 0 < α := by
    refine α0.lt_of_ne' fun z => ne ⟨z, ?_⟩
    obtain ⟨t, k, ht⟩ := (ae.and (ae_restrict_mem measurableSet_Ioo)).exists
    rw [z, zero_mul] at k
    exact (mul_eq_zero.mp k.symm).resolve_right (rpow_pos_of_pos ht.1 _).ne'
  have ae' : ∀ᵐ t ∂(volume.restrict (Ioo 0 x)), f t ^ p = β/α * t^(-1:ℝ) := by
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioo] with t k ht
    have tp := rpow_pos_of_pos ht.1 (1/q)
    apply mul_right_cancel₀ (mul_pos αp tp).ne'
    calc
      _ = α * (f t ^ p * t^(1/q)) := by ring
      _ = β * t^(-(1/p)) := k
      _ = β * (t^(-1:ℝ) * t^(1/q)) := by rw [← rpow_add ht.1]; congr 2; linarith
      _ = _ := by field_simp
  rcases (div_nonneg β0 α0).eq_or_lt with c | c
  · filter_upwards [ae'] with t k; rw [k, ← c, zero_mul]
  · exfalso
    have i : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioo 0 x) := by
      have j := ((hf.mono_set (show Ioo 0 x ⊆ Ioi 0 from Ioo_subset_Ioi_self)).congr ae').const_mul (β/α)⁻¹
      refine j.congr (.of_forall fun t => ?_)
      exact inv_mul_cancel_left₀ c.ne' _
    exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mp i)

/-- "What is true" in ana.inequalities-two.false-equality.witness: the inequality is strict. -/
theorem hardy_strict (hp : 1 < p) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0)) (pos : 0 < ∫ t in Ioi 0, f t ^ p) :
    ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p < (p/(p-1))^p * ∫ x in Ioi 0, f x ^ p := by
  refine (hardy_real hp mf f0 hf).2.2.lt_of_ne fun e => pos.ne' ?_
  have ae := estimate_eq hp rfl mf f0 hf e
  have all (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) n)), f t ^ p = 0 := by
    have sub : Ioi (n:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi n.cast_nonneg
    have nz : NeZero (volume.restrict (Ioi (n:ℝ))) := by
      refine ⟨fun k => ?_⟩
      have := Measure.restrict_eq_zero.mp k
      simp at this
    obtain ⟨x, k, hx⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset sub ae).and (ae_restrict_mem measurableSet_Ioi)).exists
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (le_of_lt hx))
      (vanish hp rfl mf f0 hf (sub hx) k)
  have cover : Ioi (0:ℝ) = ⋃ n : ℕ, Ioo (0:ℝ) n := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    exact ⟨fun h => (exists_nat_gt t).imp fun n k => ⟨h, k⟩, fun ⟨_, h⟩ => h.1⟩
  refine integral_eq_zero_of_ae ?_
  rw [cover]
  exact (ae_restrict_iUnion_iff _ _).mpr all

/-- ana.inequalities-two.false-equality.witness: for no `p > 1` is there a function with equality. -/
theorem no_equality : ¬ ∃ p : ℝ, 1 < p ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ t, 0 < t → 0 ≤ f t) ∧
    IntegrableOn (fun t => f t ^ p) (Ioi 0) ∧ 0 < ∫ x in Ioi 0, f x ^ p ∧
    ∫ x in Ioi 0, (1/x * ∫ t in Ioo 0 x, f t)^p = (p/(p-1))^p * ∫ x in Ioi 0, f x ^ p := by
  rintro ⟨p, hp, f, mf, f0, hf, pos, e⟩
  simp_rw [one_div_mul_eq_div] at e
  exact (hardy_strict hp mf f0 hf pos).ne e

/-- The last sentences of the witness: the restrictions `cut p R` of `x^{-1/p}` to `[1,R]` come
arbitrarily close to the constant, and they have no limit in the space of functions with finite norm. -/
theorem no_limit (hp : 1 < p) :
    (∀ C, C < (p/(p-1))^p → ∀ᶠ R in atTop, C * ∫ x in Ioi 0, cut p R x ^ p <
      ∫ x in Ioi 0, ((∫ t in Ioo 0 x, cut p R t)/x)^p) ∧
    ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) (volume.restrict (Ioi 0)) →
      ¬ Tendsto (fun R => eLpNorm (cut p R - g) (ENNReal.ofReal p) (volume.restrict (Ioi 0)))
        atTop (nhds 0) := by
  have P : 0 < p := by linarith
  refine ⟨fun C hC => ?_, fun g hg t => ?_⟩
  · by_contra k
    simp only [not_eventually, not_lt] at k
    have key (l : Filter ℝ) (_ : l.NeBot) (hl : l ≤ atTop)
        (hk : ∀ᶠ R in l, ∫ x in Ioi 0, ((∫ t in Ioo 0 x, cut p R t)/x)^p ≤
          C * ∫ x in Ioi 0, cut p R x ^ p) : (p/(p-1))^p ≤ C := by
      refine two_limits (tendsto_log_atTop.mono_left hl) hp rfl (fun K => log K) fun K hK => ?_
      filter_upwards [hl (eventually_gt_atTop (K:ℝ)), hk] with R hR hC'
      exact cut_bound hp rfl (by exact_mod_cast hK) hR hC'
    exact hC.not_ge (key _ (frequently_iff_neBot.mp k) inf_le_left
      (mem_inf_of_right (mem_principal_self _)))
  · have norm {R : ℝ} (hR : 1 ≤ R) : eLpNorm (cut p R) (ENNReal.ofReal p)
        (volume.restrict (Ioi 0)) = ENNReal.ofReal (log R ^ p⁻¹) := by
      obtain ⟨i, v⟩ := cut_norm hp hR
      have p0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr P).ne'
      have e (x) : ‖cut p R x‖ ^ (ENNReal.ofReal p).toReal = cut p R x ^ p := by
        rw [ENNReal.toReal_ofReal P.le, norm_of_nonneg (cut_nonneg p R x)]
      have m : MemLp (cut p R) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) :=
        (integrable_norm_rpow_iff (cut_measurable p R).aestronglyMeasurable p0
          ENNReal.ofReal_ne_top).mp (by simp only [e]; exact i)
      rw [m.eLpNorm_eq_integral_rpow_norm p0 ENNReal.ofReal_ne_top]
      simp only [e]
      rw [v, ENNReal.toReal_ofReal P.le]
    have big : Tendsto (fun R => ENNReal.ofReal (log R ^ p⁻¹)) atTop (nhds ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp
        ((tendsto_rpow_atTop (inv_pos.mpr P)).comp tendsto_log_atTop)
    have low : ∀ᶠ R in atTop, ENNReal.ofReal (log R ^ p⁻¹) ≤
        eLpNorm (cut p R - g) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) +
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      rw [← norm hR]
      have a := eLpNorm_add_le (f := cut p R - g) (g := g) (μ := volume.restrict (Ioi 0))
        (show 1 ≤ ENNReal.ofReal p by simpa using hp.le)
      rwa [sub_add_cancel] at a
    have l := le_of_tendsto_of_tendsto big (t.add_const _) low
    rw [zero_add] at l
    exact hg.eLpNorm_ne_top (top_le_iff.mp l)

/-! The example: the averages of a step. -/

/-- The function with the value `1` on `(0,1]` and `0` elsewhere. -/
noncomputable def step : ℝ → ℝ := (Ioc 0 1).indicator fun _ => 1

lemma step_measurable : Measurable step := measurable_const.indicator measurableSet_Ioc

lemma step_nonneg (t : ℝ) : 0 ≤ step t := indicator_nonneg (fun _ _ => zero_le_one) t

/-- `F(x) = x` for `x ≤ 1` and `F(x) = 1` for `x ≥ 1`. -/
lemma step_integral (hx : 0 < x) :
    IntegrableOn step (Ioo 0 x) ∧ ∫ t in Ioo 0 x, step t = min x 1 := by
  refine ⟨(integrableOn_const (C := (1:ℝ)) (by simp)).indicator measurableSet_Ioc, ?_⟩
  unfold step
  rw [setIntegral_indicator measurableSet_Ioc]
  rcases le_total x 1 with h | h
  · rw [inter_eq_left.mpr fun t (ht : t ∈ Ioo 0 x) => (⟨ht.1, ht.2.le.trans h⟩ : t ∈ Ioc (0:ℝ) 1)]
    simp [min_eq_left h, hx.le]
  · rw [setIntegral_congr_set (t := Ioo 0 1) ?_]
    · simp [min_eq_right h]
    · have e : (Ioo 0 x ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] (Ioo 0 x ∩ Ioo 0 1 : Set ℝ) :=
        (by rfl : (Ioo 0 x : Set ℝ) =ᵐ[volume] Ioo 0 x).inter Ioo_ae_eq_Ioc.symm
      rwa [inter_eq_right.mpr (Ioo_subset_Ioo_right h)] at e

/-- The average is `1` up to the point `1` and `1/x` after it. -/
lemma step_average :
    (∀ x ∈ Ioc (0:ℝ) 1, (∫ t in Ioo 0 x, step t)/x = 1) ∧
    (∀ x ∈ Ioi (1:ℝ), (∫ t in Ioo 0 x, step t)/x = 1/x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [(step_integral hx.1).2, min_eq_left hx.2, div_self hx.1.ne']
  · rw [(step_integral (one_pos.trans hx)).2, min_eq_right (le_of_lt hx)]

/-- ana.inequalities-two.eg-hardy, the exponents `p > 1`. -/
theorem step_values (hp : 1 < p) :
    ∫ x in Ioi 0, step x ^ p = 1 ∧
    ∫ x in Ioi 0, ((∫ t in Ioo 0 x, step t)/x)^p = p/(p-1) ∧ p/(p-1) ≤ (p/(p-1))^p := by
  have h : 0 < p - 1 := by linarith
  have e : (fun x => step x ^ p) = step := by
    ext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp [step, hx]
    · simp [step, hx, zero_rpow (show p ≠ 0 by linarith)]
  have one : ∫ x in Ioi 0, step x ^ p = 1 := by
    rw [e, step, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    simp
  have int : IntegrableOn (fun x => step x ^ p) (Ioi 0) := by
    by_contra k; rw [integral_undef k] at one; exact zero_ne_one one
  have i := (hardy_real hp step_measurable (fun t _ => step_nonneg t) int).2.1
  refine ⟨one, ?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (Ioi_subset_Ioi zero_le_one)),
      setIntegral_congr_fun (g := fun _ => (1:ℝ)) measurableSet_Ioc
        fun x hx => by simp only [step_average.1 x hx, one_rpow],
      setIntegral_congr_fun (g := fun x => x^(-p)) measurableSet_Ioi fun x hx => by
        simp only [step_average.2 x hx]
        rw [one_div, inv_rpow (zero_le_one.trans (le_of_lt hx)),
          rpow_neg (zero_le_one.trans (le_of_lt hx))],
      integral_Ioi_rpow_of_lt (by linarith) one_pos, one_rpow]
    have h1 : -p + 1 ≠ 0 := by linarith
    simp
    field_simp; ring
  · refine self_le_rpow_of_one_le ?_ hp.le
    rw [le_div_iff₀ h]; linarith

/-- ana.inequalities-two.eg-hardy, `p = 2`: the integral is `2` and the bound is `4`. -/
theorem step_two : ∫ x in Ioi 0, ((∫ t in Ioo 0 x, step t)/x)^(2:ℝ) = 2 ∧
    ((2:ℝ)/(2-1))^(2:ℝ) * ∫ x in Ioi 0, step x ^ (2:ℝ) = 4 := by
  obtain ⟨a, b, -⟩ := step_values (p := 2) (by norm_num)
  rw [a, b]; norm_num

/-- ana.inequalities-two.eg-hardy, the exponent `1`: the step has the integral `1`, its averages have
an infinite integral, and there is no inequality with any constant. -/
theorem step_one_infinite : ∫⁻ x in Ioi 0, ENNReal.ofReal (step x) = 1 ∧
    ∫⁻ x in Ioi 0, F step x / ENNReal.ofReal x = ∞ ∧
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      ∫⁻ x in Ioi 0, F f x / ENNReal.ofReal x ≤ C * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) := by
  have one : ∫⁻ x in Ioi 0, ENNReal.ofReal (step x) = 1 := by
    have e : (fun x => ENNReal.ofReal (step x)) = (Ioc 0 1).indicator fun _ => 1 := by
      ext x; by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [step, hx]
    rw [e, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    simp
  have top : ∫⁻ x in Ioi 0, F step x / ENNReal.ofReal x = ∞ := by
    refine top_le_iff.mp (le_trans (le_of_eq ?_)
      (lintegral_mono_set (Ioi_subset_Ioi (zero_le_one (α := ℝ)))))
    have e : ∀ x ∈ Ioi (1:ℝ), F step x / ENNReal.ofReal x = ENNReal.ofReal (x^(-1:ℝ)) := by
      intro x hx
      have x0 : 0 < x := one_pos.trans hx
      obtain ⟨i, v⟩ := step_integral x0
      rw [F_eq (fun t _ => step_nonneg t) i, v, min_eq_right (le_of_lt hx),
        ← ENNReal.ofReal_div_of_pos x0, rpow_neg_one, one_div]
    rw [setLIntegral_congr_fun measurableSet_Ioi e]
    by_contra k
    have i := (lintegral_ofReal_ne_top_iff_integrable
      (measurable_id.pow_const (-1:ℝ)).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _)).mp (Ne.symm k)
    exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff one_pos).mp i)
  refine ⟨one, top, ?_⟩
  rintro ⟨C, hC⟩
  have k := hC step step_measurable fun t _ => step_nonneg t
  rw [one, top, mul_one] at k
  exact ENNReal.coe_ne_top (top_le_iff.mp k)

/-- ana.inequalities-two.eg-hardy: the integrals and averages of the step, both sides for `p > 1`, the
case `p = 2`, and the failure for the exponent `1`. -/
theorem step_example :
    (∀ x, 0 < x → ∫ t in Ioo 0 x, step t = min x 1) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, (∫ t in Ioo 0 x, step t)/x = 1) ∧
    (∀ x ∈ Ioi (1:ℝ), (∫ t in Ioo 0 x, step t)/x = 1/x) ∧
    (∀ p : ℝ, 1 < p → ∫ x in Ioi 0, step x ^ p = 1 ∧
      ∫ x in Ioi 0, ((∫ t in Ioo 0 x, step t)/x)^p = p/(p-1) ∧ p/(p-1) ≤ (p/(p-1))^p) ∧
    (∫ x in Ioi 0, ((∫ t in Ioo 0 x, step t)/x)^(2:ℝ) = 2 ∧
      ((2:ℝ)/(2-1))^(2:ℝ) * ∫ x in Ioi 0, step x ^ (2:ℝ) = 4) ∧
    ∫⁻ x in Ioi 0, ENNReal.ofReal (step x) = 1 ∧
    ∫⁻ x in Ioi 0, F step x / ENNReal.ofReal x = ∞ ∧
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      ∫⁻ x in Ioi 0, F f x / ENNReal.ofReal x ≤ C * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) :=
  ⟨fun _ hx => (step_integral hx).2, step_average.1, step_average.2, fun _ => step_values,
    step_two, step_one_infinite⟩

end Arche.Lessons.InequalitiesTwo.HardyEquality
