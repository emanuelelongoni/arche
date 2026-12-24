import Arche.Lessons.InequalitiesTwo.Hoelder
import Arche.Lessons.InequalitiesTwo.SharedA

namespace Arche.Lessons.InequalitiesTwo.Hardy
open Real MeasureTheory Set Filter Topology SharedA
open scoped ENNReal

variable {p q x : ℝ} {f : ℝ → ℝ}

/-- The second integral of step 1. -/
lemma weight (hq : 1 < q) (h : 1/p + 1/q = 1) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t^(-(1/p))) (Ioo 0 x) ∧
    ∫ t in Ioo 0 x, t^(-(1/p)) = q * x^(1/q) := by
  have k : 0 < 1/q := one_div_pos.mpr (by linarith)
  refine ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr (by linarith), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
    integral_rpow (Or.inl (by linarith)), show -(1/p) + 1 = 1/q by linarith, zero_rpow k.ne']
  field_simp; ring

/-- Step 1 with finite integrals: Hölder's inequality on `(0,x)` with an inserted power. Equality
gives the numbers of the condition for equality. -/
lemma point (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hx : 0 < x) (hi : IntegrableOn (fun t => f t ^ p * t^(1/q)) (Ioo 0 x)) :
    IntegrableOn f (Ioo 0 x) ∧
    (∫ t in Ioo 0 x, f t)^p ≤
      q^(p-1) * x^((p-1)/q) * ∫ t in Ioo 0 x, f t ^ p * t^(1/q) ∧
    ((∫ t in Ioo 0 x, f t)^p = q^(p-1) * x^((p-1)/q) * ∫ t in Ioo 0 x, f t ^ p * t^(1/q) →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ¬(α = 0 ∧ β = 0) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 x)), α * (f t ^ p * t^(1/q)) = β * t^(-(1/p))) := by
  obtain ⟨q1, h, pq, -⟩ := exponents hp hq
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  obtain ⟨wi, wv⟩ := weight q1 h hx
  let u := fun t : ℝ => f t * t^(1/(p*q))
  let v := fun t : ℝ => t^(-(1/(p*q)))
  have pos : ∀ᵐ t ∂(volume.restrict (Ioo 0 x)), 0 < t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using ht.1
  have up : ∀ t ∈ Ioo 0 x, f t ^ p * t^(1/q) = u t ^ p := by
    intro t ht
    simp only [u]
    rw [mul_rpow (f0 t ht.1) (rpow_nonneg ht.1.le _), ← rpow_mul ht.1.le]
    congr 2; field_simp
  have vq : ∀ t ∈ Ioo 0 x, t^(-(1/p)) = v t ^ q := by
    intro t ht
    simp only [v]
    rw [← rpow_mul ht.1.le]
    congr 1; field_simp
  have uv : ∀ t ∈ Ioo 0 x, u t * v t = f t := by
    intro t ht
    simp only [u, v]
    rw [mul_assoc, ← rpow_add ht.1, add_neg_cancel, rpow_zero, mul_one]
  have e := Hoelder.hoelder (μ := volume.restrict (Ioo 0 x)) (f := u) (g := v) hp q1 h
    (mf.mul (measurable_id.pow_const _)).aemeasurable (measurable_id.pow_const _).aemeasurable
    (by filter_upwards [pos] with t ht using mul_nonneg (f0 t ht) (rpow_nonneg ht.le _))
    (by filter_upwards [pos] with t ht using rpow_nonneg ht.le _)
    (hi.congr_fun up measurableSet_Ioo) (wi.congr_fun vq measurableSet_Ioo)
  rw [setIntegral_congr_fun measurableSet_Ioo uv, ← setIntegral_congr_fun measurableSet_Ioo up,
    ← setIntegral_congr_fun measurableSet_Ioo vq, wv] at e
  obtain ⟨ei, le, eq⟩ := e
  have I0 : 0 ≤ ∫ t in Ioo 0 x, f t ^ p * t^(1/q) := setIntegral_nonneg measurableSet_Ioo
    fun t ht => mul_nonneg (rpow_nonneg (f0 t ht.1) _) (rpow_nonneg ht.1.le _)
  have F0 : 0 ≤ ∫ t in Ioo 0 x, f t := setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1
  have J0 : 0 ≤ q * x^(1/q) := by positivity
  have power : ((∫ t in Ioo 0 x, f t ^ p * t^(1/q))^(1/p) * (q * x^(1/q))^(1/q))^p =
      q^(p-1) * x^((p-1)/q) * ∫ t in Ioo 0 x, f t ^ p * t^(1/q) := by
    rw [mul_rpow (rpow_nonneg I0 _) (rpow_nonneg J0 _), one_div p, rpow_inv_rpow I0 P.ne',
      ← rpow_mul J0, one_div_mul_eq_div, pq, mul_rpow Q.le (rpow_nonneg hx.le _),
      ← rpow_mul hx.le, one_div_mul_eq_div]
    ring
  refine ⟨IntegrableOn.congr_fun ei uv measurableSet_Ioo, power ▸ rpow_le_rpow F0 le P.le, fun k => ?_⟩
  rw [← power, rpow_left_inj F0 (mul_nonneg (rpow_nonneg I0 _) (rpow_nonneg J0 _)) P.ne'] at k
  obtain ⟨α, β, α0, β0, ne, ae⟩ := eq.mp k
  refine ⟨α, β, α0, β0, ne, ?_⟩
  filter_upwards [ae, ae_restrict_mem measurableSet_Ioo] with t e ht
  rw [up t ht, vq t ht]; exact e

/-- The integral of `f` from `0` to `x`, a number or infinite. -/
noncomputable def F (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t)

lemma measurable_F : Measurable (F f) := by
  have m : Monotone (F f) := fun a b h => lintegral_mono_set (Ioo_subset_Ioo_right h)
  exact m.measurable

lemma F_eq (f0 : ∀ t, 0 < t → 0 ≤ f t) (hi : IntegrableOn f (Ioo 0 x)) :
    F f x = ENNReal.ofReal (∫ t in Ioo 0 x, f t) :=
  (ofReal_integral_eq_lintegral_ofReal hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using f0 t ht.1)).symm

/-- The right side of step 1. -/
noncomputable def bound (p q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (q^(p-1) * x^((p-1)/q)) * ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t ^ p * t^(1/q))

/-- Step 1: if the integral on the right is infinite, there is nothing to prove. -/
lemma step_one (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hx : 0 < x) : F f x ^ p ≤ bound p q f x := by
  have Q : 0 < q := by linarith [(exponents hp hq).1]
  have P : 0 < p := by linarith
  have c : 0 < q^(p-1) * x^((p-1)/q) := by positivity
  have nn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] fun t => f t ^ p * t^(1/q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (rpow_nonneg (f0 t ht.1) _) (rpow_nonneg ht.1.le _)
  have ms : Measurable fun t => f t ^ p * t^(1/q) :=
    (mf.pow_const p).mul (measurable_id.pow_const _)
  unfold bound
  by_cases top : ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t ^ p * t^(1/q)) = ∞
  · rw [top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr c).ne']; exact le_top
  have hi : IntegrableOn (fun t => f t ^ p * t^(1/q)) (Ioo 0 x) :=
    (lintegral_ofReal_ne_top_iff_integrable ms.aestronglyMeasurable nn).mp top
  obtain ⟨i, e, -⟩ := point hp hq mf f0 hx hi
  have F0 : 0 ≤ ∫ t in Ioo 0 x, f t := setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1
  rw [F_eq f0 i, ← ofReal_integral_eq_lintegral_ofReal hi nn, ← ENNReal.ofReal_mul c.le,
    ENNReal.ofReal_rpow_of_nonneg F0 P.le]
  exact ENNReal.ofReal_le_ofReal e

/-- Step 2, the equation: exchange the integrations over `x` and `t`. -/
lemma exchange (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x^(-p)) * bound p q f x =
      ENNReal.ofReal (q^p) * ∫⁻ t in Ioi 0, ENNReal.ofReal (f t ^ p) := by
  obtain ⟨q1, h, -, ex⟩ := exponents hp hq
  have Q : 0 < q := by linarith
  let φ := fun t => ENNReal.ofReal (f t ^ p * t^(1/q))
  let ψ := fun x : ℝ => ENNReal.ofReal (q^(p-1) * x^(-1-1/q))
  have mφ : Measurable φ := ((mf.pow_const p).mul (measurable_id.pow_const _)).ennreal_ofReal
  have mψ : Measurable ψ := ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  let K := fun x t : ℝ => (Iio x).indicator (fun t => ψ x * φ t) t
  have mK : Measurable (Function.uncurry K) := by
    have : Function.uncurry K =
        {z : ℝ × ℝ | z.2 < z.1}.indicator fun z => ψ z.1 * φ z.2 := by
      ext ⟨a, b⟩; simp [K, Function.uncurry, indicator]
    rw [this]
    exact ((mψ.comp measurable_fst).mul (mφ.comp measurable_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫⁻ x in Ioi 0, ∫⁻ t in Ioi 0, K x t := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : 0 < x := hx
      simp only [K, bound]
      rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
        lintegral_const_mul _ mφ, ← mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg hx'.le _)]
      congr 2
      rw [mul_left_comm, ← rpow_add hx', ← ex]
      congr 2; ring
    _ = ∫⁻ t in Ioi 0, ∫⁻ x in Ioi 0, K x t := lintegral_lintegral_swap mK.aemeasurable
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (q^p) * ENNReal.ofReal (f t ^ p) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0 < t := ht
      have k : 0 < 1/q := one_div_pos.mpr Q
      have inner : ∫⁻ x in Ioi t, ψ x = ENNReal.ofReal (q^p * t^(-(1/q))) := by
        have i := (integrableOn_Ioi_rpow_of_lt (a := -1-1/q) (by linarith) ht').const_mul (q^(p-1))
        rw [← ofReal_integral_eq_lintegral_ofReal i (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have : 0 < x := ht'.trans hx
          positivity), integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht']
        congr 1
        rw [show -1 - 1/q + 1 = -(1/q) by ring, rpow_sub_one Q.ne' p]
        field_simp
      have e : ∀ x, K x t = (Ioi t).indicator (fun x => ψ x * φ t) x := by
        intro x; simp [K, indicator]
      simp_rw [e]
      rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht'.le),
        lintegral_mul_const _ mψ, inner, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show q^p * t^(-(1/q)) * (f t ^ p * t^(1/q)) = q^p * f t ^ p * (t^(-(1/q)) * t^(1/q)) by
        ring, ← rpow_add ht', neg_add_cancel, rpow_zero, mul_one]
    _ = _ := lintegral_const_mul _ (mf.pow_const p).ennreal_ofReal

lemma quotient (hp : 1 < p) (hx : 0 < x) :
    (F f x / ENNReal.ofReal x)^p = ENNReal.ofReal (x^(-p)) * F f x ^ p := by
  rw [ENNReal.div_rpow_of_nonneg _ _ (by linarith), rpow_neg hx.le,
    ENNReal.ofReal_inv_of_pos (rpow_pos_of_pos hx _), ENNReal.ofReal_rpow_of_pos hx,
    div_eq_mul_inv, mul_comm]

/-- ana.inequalities-two.hardy.proof, part (a), where both sides may be infinite. -/
theorem hardy (hp : 1 < p) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t) :
    ∫⁻ x in Ioi 0, (F f x / ENNReal.ofReal x)^p ≤
      ENNReal.ofReal ((p/(p-1))^p) * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x ^ p) := by
  rw [← exchange hp rfl mf]
  refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
  rw [quotient hp hx]
  gcongr
  exact step_one hp rfl mf f0 hx

/-- If `f^p` is integrable, the integrals up to `x` are finite. -/
lemma finite (hp : 1 < p) (hq : q = p/(p-1)) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun t => f t ^ p * t^(1/q)) (Ioo 0 x) := by
  have Q : 0 < q := by linarith [(exponents hp hq).1]
  refine ((hf.mono_set Ioo_subset_Ioi_self).mul_const (x^(1/q))).mono'
    ((mf.pow_const p).mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have a := rpow_nonneg (f0 t ht.1) p
  rw [norm_of_nonneg (mul_nonneg a (rpow_nonneg ht.1.le _))]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow ht.1.le ht.2.le (one_div_pos.mpr Q).le) a

/-- The integrand of part (a) for finite integrals. -/
lemma integrand (hp : 1 < p) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0)) (hx : 0 < x) :
    (F f x / ENNReal.ofReal x)^p = ENNReal.ofReal (((∫ t in Ioo 0 x, f t)/x)^p) := by
  have i := (point hp rfl mf f0 hx (finite hp rfl mf f0 hf x)).1
  have F0 : 0 ≤ ∫ t in Ioo 0 x, f t := setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1
  rw [F_eq f0 i, ← ENNReal.ofReal_div_of_pos hx,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg F0 hx.le) (by linarith)]

/-- ana.inequalities-two.hardy.proof, part (a) for finite integrals, as an inequality between real
numbers. -/
theorem hardy_real (hp : 1 < p) (mf : Measurable f) (f0 : ∀ t, 0 < t → 0 ≤ f t)
    (hf : IntegrableOn (fun t => f t ^ p) (Ioi 0)) :
    (∀ x, 0 < x → IntegrableOn f (Ioo 0 x)) ∧
    IntegrableOn (fun x => ((∫ t in Ioo 0 x, f t)/x)^p) (Ioi 0) ∧
    ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p ≤ (p/(p-1))^p * ∫ x in Ioi 0, f x ^ p := by
  have int (x : ℝ) (hx : 0 < x) := (point hp rfl mf f0 hx (finite hp rfl mf f0 hf x)).1
  have c : 0 ≤ (p/(p-1))^p := rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have n1 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => ((∫ t in Ioo 0 x, f t)/x)^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact rpow_nonneg (div_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1) (le_of_lt hx)) _
  have n2 : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => f x ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using rpow_nonneg (f0 x hx) _
  have e := hardy hp mf f0
  rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx => integrand hp mf f0 hf hx,
    ← ofReal_integral_eq_lintegral_ofReal hf n2, ← ENNReal.ofReal_mul c] at e
  have ms : AEStronglyMeasurable (fun x => ((∫ t in Ioo 0 x, f t)/x)^p)
      (volume.restrict (Ioi 0)) := by
    have a : Measurable fun x => ((F f x).toReal / x)^p :=
      (measurable_F.ennreal_toReal.div measurable_id).pow_const p
    refine a.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [F_eq f0 (int x hx), ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioo fun t ht => f0 t ht.1)]
  have i : IntegrableOn (fun x => ((∫ t in Ioo 0 x, f t)/x)^p) (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable ms n1).mp (e.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨int, i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i n1] at e
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg c (integral_nonneg_of_ae n2))).mp e

/-! Step 3: the restrictions of `x^{-1/p}`. -/

/-- The function `x^{-1/p}` on `[1,R]`. -/
noncomputable def cut (p R : ℝ) : ℝ → ℝ := (Icc 1 R).indicator fun x => x^(-(1/p))

lemma cut_measurable (p R : ℝ) : Measurable (cut p R) :=
  (measurable_id.pow_const _).indicator measurableSet_Icc

lemma cut_nonneg (p R t : ℝ) : 0 ≤ cut p R t :=
  indicator_nonneg (fun _ (ht : _ ∈ Icc 1 R) => rpow_nonneg (zero_le_one.trans ht.1) _) t

lemma inv_integral {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    IntegrableOn (fun x : ℝ => x⁻¹) (Icc a b) ∧ ∫ x in Icc a b, x⁻¹ = log b - log a := by
  refine ⟨(continuousOn_id.inv₀ fun x (hx : x ∈ Icc a b) =>
    (ha.trans_le hx.1).ne').integrableOn_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    integral_inv_of_pos ha (ha.trans_le hb), log_div (ha.trans_le hb).ne' ha.ne']

lemma cut_norm {R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    IntegrableOn (fun x => cut p R x ^ p) (Ioi 0) ∧ ∫ x in Ioi 0, cut p R x ^ p = log R := by
  have P : 0 < p := by linarith
  have e : (fun x => cut p R x ^ p) = (Icc 1 R).indicator fun x => x⁻¹ := by
    ext x
    by_cases hx : x ∈ Icc 1 R
    · rw [cut, indicator_of_mem hx, indicator_of_mem hx, ← rpow_mul (zero_le_one.trans hx.1),
        neg_mul, one_div_mul_cancel P.ne', rpow_neg_one]
    · rw [cut, indicator_of_notMem hx, indicator_of_notMem hx, zero_rpow P.ne']
  obtain ⟨i, v⟩ := inv_integral one_pos hR
  have s : Ioi (0:ℝ) ∩ Icc 1 R = Icc 1 R :=
    inter_eq_right.mpr fun x hx => one_pos.trans_le hx.1
  rw [e]
  refine ⟨((integrable_indicator_iff measurableSet_Icc).mpr i).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Icc, s, v, log_one, sub_zero]

lemma cut_average {R : ℝ} (q1 : 1 < q) (h : 1/p + 1/q = 1) (h1 : 1 ≤ x) (hR : x ≤ R) :
    (∫ t in Ioo 0 x, cut p R t)/x = q * x^(-(1/p)) * (1 - x^(-(1/q))) := by
  have hx : 0 < x := one_pos.trans_le h1
  have Q : 0 < q := by linarith
  have k : 0 < 1/q := one_div_pos.mpr Q
  have s : Ioo 0 x ∩ Icc 1 R = Ico 1 x := by
    ext t; constructor
    · exact fun ht => ⟨ht.2.1, ht.1.2⟩
    · exact fun ht => ⟨⟨one_pos.trans_le ht.1, ht.2⟩, ht.1, ht.2.le.trans hR⟩
  unfold cut
  rw [setIntegral_indicator measurableSet_Icc, s, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1,
    integral_rpow (Or.inl (by linarith)), show -(1/p) + 1 = 1/q by linarith, one_rpow,
    div_div_eq_mul_div, div_one, mul_sub (q * x^(-(1/p))), mul_assoc q, mul_assoc q,
    ← rpow_add hx, show -(1/p) + -(1/q) = -1 by linarith,
    show -(1/p) = 1/q - 1 by linarith, rpow_sub_one hx.ne', rpow_neg_one]
  field_simp

/-- The inequality of step 3 for one pair `K < R`. -/
lemma cut_bound {K R C : ℝ} (hp : 1 < p) (hq : q = p/(p-1)) (hK : 1 < K) (hR : K < R)
    (hC : ∫ x in Ioi 0, ((∫ t in Ioo 0 x, cut p R t)/x)^p ≤
      C * ∫ x in Ioi 0, cut p R x ^ p) :
    q^p * (1 - K^(-(1/q)))^p * (log R - log K) ≤ C * log R := by
  obtain ⟨q1, h, -, -⟩ := exponents hp hq
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  have K0 : 0 < K := by linarith
  have k : 0 < 1/q := one_div_pos.mpr Q
  obtain ⟨ni, nv⟩ := cut_norm hp (hK.trans hR).le
  obtain ⟨-, i, -⟩ := hardy_real hp (cut_measurable p R) (fun t _ => cut_nonneg p R t) ni
  obtain ⟨ii, iv⟩ := inv_integral K0 hR.le
  rw [nv] at hC
  refine le_trans ?_ hC
  rw [← iv, ← integral_const_mul]
  have sub : Icc K R ⊆ Ioi 0 := fun x hx => K0.trans_le hx.1
  refine le_trans (setIntegral_mono_on (ii.const_mul _) (i.mono_set sub) measurableSet_Icc ?_)
    (setIntegral_mono_set i ?_ (.of_forall sub))
  · intro x hx
    have x0 : 0 < x := sub hx
    have small : K^(-(1/q)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hK.le (by linarith)
    have mono : x^(-(1/q)) ≤ K^(-(1/q)) := rpow_le_rpow_of_nonpos K0 hx.1 (by linarith)
    rw [cut_average q1 h (hK.le.trans hx.1) hx.2]
    have e : q^p * (1 - K^(-(1/q)))^p * x⁻¹ = (q * x^(-(1/p)) * (1 - K^(-(1/q))))^p := by
      rw [mul_rpow (by positivity) (by linarith), mul_rpow Q.le (rpow_nonneg x0.le _),
        ← rpow_mul x0.le, neg_mul, one_div_mul_cancel P.ne', rpow_neg_one]
      ring
    rw [e]
    refine rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) ?_ P.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact rpow_nonneg (div_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun t _ => cut_nonneg p R t) (le_of_lt hx)) _

/-- ana.inequalities-two.hardy.proof, part (b): the constant is the best possible. -/
theorem hardy_constant (hp : 1 < p) {C : ℝ}
    (hC : ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      IntegrableOn (fun t => f t ^ p) (Ioi 0) →
      ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p ≤ C * ∫ x in Ioi 0, f x ^ p) :
    (p/(p-1))^p ≤ C := by
  refine two_limits tendsto_log_atTop hp rfl (fun K => log K) fun K hK => ?_
  filter_upwards [eventually_gt_atTop (K:ℝ)] with R hR
  have hK' : (1:ℝ) < K := by exact_mod_cast hK
  exact cut_bound hp rfl hK' hR (hC _ (cut_measurable p R) (fun t _ => cut_nonneg p R t)
    (cut_norm hp (hK'.trans hR).le).1)

/-- ana.inequalities-two.hardy.proof, both parts: (a) where both sides may be infinite, (a) between
real numbers if `f^p` is integrable, and (b). -/
theorem hardy_parts (hp : 1 < p) :
    (∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      ∫⁻ x in Ioi 0, (F f x / ENNReal.ofReal x)^p ≤
        ENNReal.ofReal ((p/(p-1))^p) * ∫⁻ x in Ioi 0, ENNReal.ofReal (f x ^ p)) ∧
    (∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      IntegrableOn (fun t => f t ^ p) (Ioi 0) →
      (∀ x, 0 < x → IntegrableOn f (Ioo 0 x)) ∧
      IntegrableOn (fun x => ((∫ t in Ioo 0 x, f t)/x)^p) (Ioi 0) ∧
      ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p ≤ (p/(p-1))^p * ∫ x in Ioi 0, f x ^ p) ∧
    ∀ C : ℝ, (∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 < t → 0 ≤ f t) →
      IntegrableOn (fun t => f t ^ p) (Ioi 0) →
      ∫ x in Ioi 0, ((∫ t in Ioo 0 x, f t)/x)^p ≤ C * ∫ x in Ioi 0, f x ^ p) →
      (p/(p-1))^p ≤ C :=
  ⟨fun _ => hardy hp, fun _ => hardy_real hp, fun _ => hardy_constant hp⟩

end Arche.Lessons.InequalitiesTwo.Hardy
