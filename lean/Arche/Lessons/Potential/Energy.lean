import Mathlib

/-!
# The logarithmic energy

The plane is `ℂ`, whose distance and Lebesgue measure are those of `ℝ²`. The energy is the
Lebesgue integral of the kernel with values in `EReal`: the integral of the positive part minus
the integral of the negative part. `OnSet K μ` says that `μ` is a measure on `K`.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Arche.Lessons.Potential.Energy

/-- The kernel `ln (1/|x-y|)`, with the value `∞` on the diagonal. -/
def ker (x y : ℂ) : EReal := if x = y then ⊤ else ((Real.log (1 / ‖x - y‖) : ℝ) : EReal)

/-- The mixed energy `I(μ, ν)`, an integral in the extended real numbers. -/
def I (μ ν : Measure ℂ) : EReal :=
  ((∫⁻ p, (ker p.1 p.2).toENNReal ∂(μ.prod ν) : ℝ≥0∞) : EReal) -
    ((∫⁻ p, (-ker p.1 p.2).toENNReal ∂(μ.prod ν) : ℝ≥0∞) : EReal)

/-- `μ` is a measure on the set `K`. -/
def OnSet (K : Set ℂ) (μ : Measure ℂ) : Prop := μ Kᶜ = 0

/-- `ln (R/|x-y|)` as a nonnegative extended number, for distances up to `R`. -/
def L (R : ℝ) (x y : ℂ) : ℝ≥0∞ := if x = y then ⊤ else ENNReal.ofReal (Real.log (R / ‖x - y‖))

/-- The number `J(μ, ν)` of Step 3. -/
def J (R : ℝ) (μ ν : Measure ℂ) : ℝ≥0∞ := ∫⁻ p, L R p.1 p.2 ∂(μ.prod ν)

variable {μ ν : Measure ℂ} {K : Set ℂ} {R t : ℝ}

lemma diagMeas : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

lemma kerMeas : Measurable fun p : ℂ × ℂ => ker p.1 p.2 :=
  Measurable.ite diagMeas measurable_const (by fun_prop)

lemma LMeas (R : ℝ) : Measurable fun p : ℂ × ℂ => L R p.1 p.2 :=
  Measurable.ite diagMeas measurable_const (by fun_prop)

/-- Pointwise comparison of the kernel and `L R`: adding `ln R`, with signs separated. -/
lemma shift (pR : 0 < R) {x y : ℂ} (h : ‖x - y‖ ≤ R) :
    L R x y + (-ker x y).toENNReal + ENNReal.ofReal (-Real.log R) =
      (ker x y).toENNReal + ENNReal.ofReal (Real.log R) := by
  by_cases e : x = y
  · simp [L, ker, e]
  have pd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  let k := Real.log (1 / ‖x - y‖)
  have a : Real.log (R / ‖x - y‖) = Real.log R + k := by
    simp only [k]
    rw [← Real.log_mul pR.ne' (by positivity)]
    congr 1; ring
  have nn : 0 ≤ Real.log R + k := a ▸ Real.log_nonneg ((one_le_div pd).mpr h)
  have m (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by simp
  simp only [L, ker, e, ite_false, a, ← EReal.coe_neg]
  change ENNReal.ofReal (Real.log R + k) + ENNReal.ofReal (-k) + ENNReal.ofReal (-Real.log R) =
    ENNReal.ofReal k + ENNReal.ofReal (Real.log R)
  rw [m (-k), m (-Real.log R), m k, m (Real.log R), ← ENNReal.ofReal_add nn (le_max_right _ _),
    ← ENNReal.ofReal_add (by positivity) (le_max_right _ _),
    ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  have m1 (a : ℝ) : max (-a) 0 = max a 0 - a := by
    rcases le_total a 0 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
  rw [m1, m1]
  ring

lemma aePair [SFinite μ] [SFinite ν] (hμ : OnSet K μ) (hν : OnSet K ν) :
    ∀ᵐ p ∂(μ.prod ν), p.1 ∈ K ∧ p.2 ∈ K := by
  have a : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hμ
  have b : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hν
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
    Measure.quasiMeasurePreserving_snd.ae b] with p h1 h2 using ⟨h1, h2⟩

/-- `J(μ, ν) = ln R + I(μ, ν)`. In particular the energy is never `-∞`. -/
lemma translate [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : OnSet K μ)
    (hν : OnSet K ν) (pR : 0 < R) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) :
    I μ ν = (J R μ ν : EReal) - ((Real.log R : ℝ) : EReal) := by
  let P := ∫⁻ p, (ker p.1 p.2).toENNReal ∂(μ.prod ν)
  let N := ∫⁻ p, (-ker p.1 p.2).toENNReal ∂(μ.prod ν)
  have mP : Measurable fun p : ℂ × ℂ => (ker p.1 p.2).toENNReal := kerMeas.ereal_toENNReal
  have eq : J R μ ν + N + ENNReal.ofReal (-Real.log R) = P + ENNReal.ofReal (Real.log R) := by
    have c (r : ℝ) : ENNReal.ofReal r = ∫⁻ _, ENNReal.ofReal r ∂(μ.prod ν) := by simp
    rw [c (-Real.log R), c (Real.log R), J, ← lintegral_add_left (LMeas R),
      ← lintegral_add_right _ measurable_const, ← lintegral_add_left mP]
    exact lintegral_congr_ae ((aePair hμ hν).mono fun p hp => shift pR (hR _ hp.1 _ hp.2))
  have fN : N ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.log R)) ENNReal.ofReal_ne_top ?_
    rw [show ENNReal.ofReal (Real.log R) = ∫⁻ _, ENNReal.ofReal (Real.log R) ∂(μ.prod ν) by simp]
    refine lintegral_mono_ae ((aePair hμ hν).mono fun p hp => ?_)
    by_cases e : p.1 = p.2
    · simp [ker, e]
    have pd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    simp only [ker, e, ite_false, ← EReal.coe_neg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, Real.log_inv, neg_neg]
    exact Real.log_le_log pd (hR _ hp.1 _ hp.2)
  change (P : EReal) - (N : EReal) = _
  by_cases fJ : J R μ ν = ⊤
  · have fP : P = ⊤ := by
      rw [fJ, top_add, top_add] at eq
      exact (ENNReal.add_eq_top.mp eq.symm).resolve_right ENNReal.ofReal_ne_top
    rw [fJ, fP, EReal.coe_ennreal_top]
    rw [← EReal.coe_ennreal_toReal fN]
    rfl
  · have fP : P ≠ ⊤ := by
      intro h
      rw [h, top_add] at eq
      simp [ENNReal.add_eq_top, fJ, fN] at eq
    have r := congrArg ENNReal.toReal eq
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fJ fN,
      ENNReal.toReal_add fP (by finiteness), ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at r
    rw [← EReal.coe_ennreal_toReal fJ, ← EReal.coe_ennreal_toReal fN, ← EReal.coe_ennreal_toReal fP,
      ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    rcases le_total (Real.log R) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)] at r
      linarith
    · rw [max_eq_left h, max_eq_right (by linarith)] at r
      linarith

/-! ### Step 1 -/

lemma expInt {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / 2 * rexp (-t * s)) = ENNReal.ofReal (1 / (2 * s)) := by
  have int : IntegrableOn (fun t => 1 / 2 * rexp (-t * s)) (Ioi 0) := by
    have := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun t => ?_)
    dsimp only; congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal int (Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [integral_const_mul, show (fun t => rexp (-t * s)) = fun t => rexp (-s * t) by
    ext t; congr 1; ring, integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  simp
  ring

/-- The two integrals exchanged. -/
lemma exchange {r : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((rexp (-t * r ^ 2) - rexp (-t * R ^ 2)) / (2 * t)) =
      ∫⁻ s in Ioc (r ^ 2) (R ^ 2), ENNReal.ofReal (1 / (2 * s)) := by
  have sq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr h 2
  have inner (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal ((rexp (-t * r ^ 2) - rexp (-t * R ^ 2)) / (2 * t)) =
        ∫⁻ s in Ioc (r ^ 2) (R ^ 2), ENNReal.ofReal (1 / 2 * rexp (-t * s)) := by
    have pt : (0 : ℝ) < t := ht
    have c : Continuous fun s => 1 / 2 * rexp (-t * s) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Ioc)
      (Eventually.of_forall fun s => by positivity), ← intervalIntegral.integral_of_le sq]
    congr 1
    have d (s : ℝ) : HasDerivAt (fun s => -(1 / (2 * t)) * rexp (-t * s))
        (1 / 2 * rexp (-t * s)) s := by
      have d1 : HasDerivAt (fun s => -t * s) (-t) s := by
        simpa using (hasDerivAt_id' s).const_mul (-t)
      convert (d1.exp).const_mul (-(1 / (2 * t))) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c.intervalIntegrable _ _)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi inner, lintegral_lintegral_swap (by fun_prop)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => expInt ((sq_nonneg r).trans_lt hs.1)

lemma recip {r : ℝ} (hr : 0 < r) (h : r ≤ R) :
    ∫⁻ s in Ioc (r ^ 2) (R ^ 2), ENNReal.ofReal (1 / (2 * s)) = ENNReal.ofReal (Real.log (R / r)) := by
  have pR := hr.trans_le h
  have sq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le h 2
  have pos (s) (hs : s ∈ Icc (r ^ 2) (R ^ 2)) : 0 < s := (by positivity : 0 < r ^ 2).trans_le hs.1
  have c : ContinuousOn (fun s : ℝ => 1 / (2 * s)) (Icc (r ^ 2) (R ^ 2)) := by
    intro s hs
    have nz : 2 * s ≠ 0 := (mul_pos two_pos (pos s hs)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact nz))
  have i1 : IntegrableOn (fun s : ℝ => 1 / (2 * s)) (Icc (r ^ 2) (R ^ 2)) volume :=
    c.integrableOn_Icc
  have i2 : IntegrableOn (fun s : ℝ => 1 / (2 * s)) (Ioc (r ^ 2) (R ^ 2)) volume :=
    i1.mono_set Ioc_subset_Icc_self
  have nn : 0 ≤ᵐ[volume.restrict (Ioc (r ^ 2) (R ^ 2))] fun s : ℝ => 1 / (2 * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have := pos s (Ioc_subset_Icc_self hs)
    simp only [Pi.zero_apply]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal i2 nn, ← intervalIntegral.integral_of_le sq]
  congr 1
  have : (fun s : ℝ => 1 / (2 * s)) = fun s => 1 / 2 * s⁻¹ := by ext s; simp; ring
  rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity)
    (by positivity), ← div_pow, Real.log_pow]
  push_cast; ring

/-- ana.potential.energy.proof, Step 1. The logarithm as an integral, with both sides infinite
for `r = 0`. -/
theorem logInt {r : ℝ} (hr : 0 ≤ r) (h : r ≤ R) (pR : 0 < R) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((rexp (-t * r ^ 2) - rexp (-t * R ^ 2)) / (2 * t)) =
      if r = 0 then ⊤ else ENNReal.ofReal (Real.log (R / r)) := by
  rw [exchange hr h]
  split_ifs with z
  · subst z
    refine top_unique (le_of_tendsto (f := fun k : ℕ => ENNReal.ofReal (k : ℝ))
      (x := atTop) ?_ (Eventually.of_forall fun k => ?_))
    · exact ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
    · have pr : 0 < R * rexp (-k) := by positivity
      have le : R * rexp (-k) ≤ R := mul_le_of_le_one_right pR.le (by simp)
      have l := recip pr le
      rw [show R / (R * rexp (-k)) = rexp k by rw [Real.exp_neg]; field_simp, Real.log_exp] at l
      rw [← l]
      exact lintegral_mono_set (Ioc_subset_Ioc_left (by rw [zero_pow two_ne_zero]; positivity))
  · exact recip (lt_of_le_of_ne hr (Ne.symm z)) h

lemma logIntL {x y : ℂ} (h : ‖x - y‖ ≤ R) (pR : 0 < R) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((rexp (-t * ‖x - y‖ ^ 2) - rexp (-t * R ^ 2)) / (2 * t)) = L R x y := by
  rw [logInt (norm_nonneg _) h pR]
  simp [L, sub_eq_zero]

/-! ### Step 2 -/

/-- The Gaussian energy. -/
def G (t : ℝ) (μ ν : Measure ℂ) : ℝ := ∫ p, rexp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν)

/-- The Gaussian potential. -/
def g (t : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ x, rexp (-(2 * t) * ‖x - z‖ ^ 2) ∂μ

lemma gaussInt {b : ℝ} (hb : 0 < b) : ∫ z : ℂ, rexp (-b * ‖z‖ ^ 2) = π / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
  norm_num

lemma gaussIntegrable {b : ℝ} (hb : 0 < b) : Integrable fun z : ℂ => rexp (-b * ‖z‖ ^ 2) := by
  by_contra h
  have := integral_undef h
  rw [gaussInt hb] at this
  exact (div_pos pi_pos hb).ne' this

/-- With the midpoint of `x` and `y`. -/
lemma midpoint (t : ℝ) (x y z : ℂ) :
    rexp (-(2 * t) * ‖x - z‖ ^ 2) * rexp (-(2 * t) * ‖y - z‖ ^ 2) =
      rexp (-t * ‖x - y‖ ^ 2) * rexp (-(4 * t) * ‖z - (x + y) / 2‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
  ring

lemma pairInt (ht : 0 < t) (x y : ℂ) :
    ∫ z, rexp (-(2 * t) * ‖x - z‖ ^ 2) * rexp (-(2 * t) * ‖y - z‖ ^ 2) =
      π / (4 * t) * rexp (-t * ‖x - y‖ ^ 2) := by
  simp_rw [midpoint, integral_const_mul]
  rw [integral_sub_right_eq_self (fun z : ℂ => rexp (-(4 * t) * ‖z‖ ^ 2)), gaussInt (by positivity)]
  ring

lemma expLe {b : ℝ} (hb : 0 ≤ b) (w : ℂ) : rexp (-b * ‖w‖ ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])

lemma expIntegrable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ht : 0 ≤ t) :
    Integrable (fun p : ℂ × ℂ => rexp (-t * ‖p.1 - p.2‖ ^ 2)) (μ.prod ν) :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact expLe ht _)

/-- `G_t(μ, ν) = (4t/π) ∫ g_μ g_ν dλ`. -/
lemma mixed [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ht : 0 < t) :
    Integrable (fun z => g t μ z * g t ν z) ∧
      G t μ ν = 4 * t / π * ∫ z, g t μ z * g t ν z := by
  let F := fun q : (ℂ × ℂ) × ℂ =>
    rexp (-(2 * t) * ‖q.1.1 - q.2‖ ^ 2) * rexp (-(2 * t) * ‖q.1.2 - q.2‖ ^ 2)
  have iF : Integrable F ((μ.prod ν).prod volume) := by
    rw [integrable_prod_iff (by unfold F; fun_prop)]
    constructor
    · refine Eventually.of_forall fun p => ?_
      simp only [F, midpoint]
      exact ((gaussIntegrable (by positivity : 0 < 4 * t)).comp_sub_right _).const_mul _
    · have : (fun p : ℂ × ℂ => ∫ z, ‖F (p, z)‖) =
          fun p => π / (4 * t) * rexp (-t * ‖p.1 - p.2‖ ^ 2) := by
        ext p
        rw [← pairInt ht]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact Real.norm_of_nonneg (by positivity)
      rw [this]
      exact (expIntegrable ht.le).const_mul _
  have prodEq (z : ℂ) : ∫ p, F (p, z) ∂(μ.prod ν) = g t μ z * g t ν z :=
    integral_prod_mul (fun x => rexp (-(2 * t) * ‖x - z‖ ^ 2))
      (fun y => rexp (-(2 * t) * ‖y - z‖ ^ 2))
  refine ⟨(iF.integral_prod_right).congr (Eventually.of_forall prodEq), ?_⟩
  have sw := integral_integral_swap (f := fun p z => F (p, z)) iF
  simp only [prodEq] at sw
  rw [← sw]
  simp only [F, pairInt ht, integral_const_mul, G]
  field_simp

/-- ana.potential.energy.proof, Step 2. -/
theorem square [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ht : 0 < t) :
    Integrable (fun z => (g t μ z - g t ν z) ^ 2) ∧
    G t μ μ + G t ν ν - 2 * G t μ ν = 4 * t / π * ∫ z, (g t μ z - g t ν z) ^ 2 := by
  obtain ⟨i1, e1⟩ := mixed (μ := μ) (ν := μ) ht
  obtain ⟨i2, e2⟩ := mixed (μ := ν) (ν := ν) ht
  obtain ⟨i3, e3⟩ := mixed (μ := μ) (ν := ν) ht
  have ex : (fun z => (g t μ z - g t ν z) ^ 2) =
      fun z => (g t μ z * g t μ z + g t ν z * g t ν z) - 2 * (g t μ z * g t ν z) := by
    ext z; ring
  have i12 : Integrable fun z => g t μ z * g t μ z + g t ν z * g t ν z := i1.add i2
  refine ⟨by rw [ex]; exact i12.sub (i3.const_mul 2), ?_⟩
  rw [ex, integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul, e1, e2, e3]
  ring

/-! ### Step 3 -/

lemma GMeas [SFinite μ] [SFinite ν] : Measurable fun t => G t μ ν := by
  have : StronglyMeasurable (Function.uncurry fun (t : ℝ) (p : ℂ × ℂ) =>
      rexp (-t * ‖p.1 - p.2‖ ^ 2)) := by
    unfold Function.uncurry
    exact Continuous.stronglyMeasurable (by fun_prop)
  exact (this.integral_prod_right (ν := μ.prod ν)).measurable

section
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The integrand in Step 3 is at least `0`. -/
lemma Glower (hμ : OnSet K μ) (hν : OnSet K ν) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R)
    (ht : 0 < t) : 0 ≤ (G t μ ν - rexp (-t * R ^ 2)) / (2 * t) := by
  refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
  have : ∫ _, rexp (-t * R ^ 2) ∂(μ.prod ν) ≤ G t μ ν :=
    integral_mono_ae (integrable_const _) (expIntegrable ht.le)
      ((aePair hμ hν).mono fun p hp => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hR _ hp.1 _ hp.2) 2
        exact Real.exp_le_exp.mpr (by nlinarith))
  simpa using this

/-- The formula for `J` in Step 3, by Step 1 and the exchange of the integrals. -/
lemma Jformula (hμ : OnSet K μ) (hν : OnSet K ν) (pR : 0 < R)
    (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) :
    J R μ ν = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((G t μ ν - rexp (-t * R ^ 2)) / (2 * t)) := by
  have a : J R μ ν = ∫⁻ p, (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((rexp (-t * ‖p.1 - p.2‖ ^ 2) - rexp (-t * R ^ 2)) / (2 * t))) ∂(μ.prod ν) :=
    lintegral_congr_ae ((aePair hμ hν).mono fun p hp => (logIntL (hR _ hp.1 _ hp.2) pR).symm)
  rw [a, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have pt : (0 : ℝ) < t := ht
  have int : Integrable (fun p : ℂ × ℂ =>
      (rexp (-t * ‖p.1 - p.2‖ ^ 2) - rexp (-t * R ^ 2)) / (2 * t)) (μ.prod ν) :=
    ((expIntegrable pt.le).sub (integrable_const _)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal int ((aePair hμ hν).mono fun p hp => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hR _ hp.1 _ hp.2) 2
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by positivity)),
    integral_div, integral_sub (expIntegrable pt.le) (integrable_const _)]
  simp [G]

/-- The defect of the inequality: `∫₀^∞ (2/π) ∫ (g_μ - g_ν)² dλ dt`. -/
def defect (μ ν : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 / π * ∫ z, (g t μ z - g t ν z) ^ 2)

lemma defectEq (ht : 0 < t) : 2 / π * ∫ z, (g t μ z - g t ν z) ^ 2 =
    (G t μ μ + G t ν ν - 2 * G t μ ν) / (2 * t) := by
  rw [(square ht).2]
  field_simp
  ring

/-- Steps 2 and 3 together: the identity behind the inequality. -/
lemma balance (hμ : OnSet K μ) (hν : OnSet K ν) (pR : 0 < R)
    (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) :
    J R μ μ + J R ν ν = 2 * J R μ ν + defect μ ν := by
  have m (α β : Measure ℂ) [SFinite α] [SFinite β] : Measurable fun t =>
      ENNReal.ofReal ((G t α β - rexp (-t * R ^ 2)) / (2 * t)) := by
    have := GMeas (μ := α) (ν := β)
    fun_prop
  rw [Jformula hμ hμ pR hR, Jformula hν hν pR hR, Jformula hμ hν pR hR, defect,
    ← lintegral_add_left (m μ μ), ← lintegral_const_mul _ (m μ ν),
    ← lintegral_add_left ((m μ ν).const_mul 2)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have pt : (0 : ℝ) < t := ht
  have a := Glower hμ hμ hR pt
  have b := Glower hν hν hR pt
  have c := Glower hμ hν hR pt
  have d : 0 ≤ 2 / π * ∫ z, (g t μ z - g t ν z) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)
  rw [← ENNReal.ofReal_add a b, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) d, defectEq pt]
  congr 1
  ring

/-- ana.potential.energy.proof, Step 3, for `J`. -/
lemma Jle (hμ : OnSet K μ) (hν : OnSet K ν) (pR : 0 < R)
    (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) : 2 * J R μ ν ≤ J R μ μ + J R ν ν :=
  (balance hμ hν pR hR).symm ▸ le_self_add

/-! ### Step 4 -/

lemma gCont (ht : 0 < t) : Continuous (g t μ) :=
  continuous_of_dominated (bound := fun _ => 1) (fun z => by fun_prop)
    (fun z => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact expLe (by positivity) _)
    (integrable_const _) (Eventually.of_forall fun x => by fun_prop)

/-- If the defect is `0`, then `g_μ = g_ν` for a sequence of values `t → ∞`. -/
lemma equalPotentials (h : defect μ ν = 0) : ∃ᶠ t in atTop, 0 < t ∧ g t μ = g t ν := by
  have m : AEMeasurable (fun t => ENNReal.ofReal (2 / π * ∫ z, (g t μ z - g t ν z) ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := GMeas (μ := μ) (ν := μ)
    have h2 := GMeas (μ := ν) (ν := ν)
    have h3 := GMeas (μ := μ) (ν := ν)
    have : Measurable fun t => ENNReal.ofReal
        ((G t μ μ + G t ν ν - 2 * G t μ ν) / (2 * t)) := by fun_prop
    refine this.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [defectEq ht]
  have z := (lintegral_eq_zero_iff' m).mp h
  have good : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t ∧ g t μ = g t ν := by
    filter_upwards [z, ae_restrict_mem measurableSet_Ioi] with t h0 ht
    have pt : (0 : ℝ) < t := ht
    refine ⟨pt, ?_⟩
    have nn : 0 ≤ ∫ z, (g t μ z - g t ν z) ^ 2 := integral_nonneg fun z => sq_nonneg _
    have le : 2 / π * ∫ z, (g t μ z - g t ν z) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
    have e : ∫ z, (g t μ z - g t ν z) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right le (by positivity)) nn
    have ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (square pt).1).mp e
    refine Continuous.ae_eq_iff_eq volume (gCont pt) (gCont pt) |>.mp ?_
    filter_upwards [ae] with z hz
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)
  rw [frequently_atTop]
  intro a
  have pos : volume.restrict (Ioi (0 : ℝ)) (Ioi (max a 0)) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr
      (Ioi_subset_Ioi (le_max_right _ _)), Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  obtain ⟨t, h1, h2⟩ := ((frequently_ae_mem_iff.mpr pos).and_eventually good).exists
  exact ⟨t, (le_max_left _ _).trans (le_of_lt h1), h2⟩
end

/-- The mean of `f` with the Gaussian weight around `x`. -/
def smear (t : ℝ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  2 * t / π * ∫ z, f z * rexp (-(2 * t) * ‖x - z‖ ^ 2)

/-- The Gaussian means converge uniformly to a continuous function with compact support. -/
lemma smearUniform {f : ℂ → ℝ} (cf : Continuous f) (sf : HasCompactSupport f) {ε : ℝ}
    (pe : 0 < ε) : ∀ᶠ t in atTop, ∀ x, |smear t f x - f x| ≤ ε := by
  obtain ⟨M, hM⟩ := sf.exists_bound_of_continuous cf
  have pM : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, pδ, hδ⟩ := Metric.uniformContinuous_iff.mp
    (sf.uniformContinuous_of_continuous cf) (ε / 2) (half_pos pe)
  have lim : Tendsto (fun t : ℝ => 4 * M * rexp (-(t * δ ^ 2))) atTop (𝓝 (4 * M * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (by positivity : 0 < δ ^ 2))).const_mul _
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos pe)), eventually_gt_atTop 0]
    with t small pt x
  have i2 := gaussIntegrable (by positivity : 0 < 2 * t)
  have i1 := gaussIntegrable pt
  -- the substitution `z = x + w`
  have sub : smear t f x = 2 * t / π * ∫ w, f (x + w) * rexp (-(2 * t) * ‖w‖ ^ 2) := by
    rw [smear, ← integral_add_left_eq_self _ x]
    simp
  have ifw : Integrable fun w => f (x + w) * rexp (-(2 * t) * ‖w‖ ^ 2) :=
    i2.bdd_mul (by fun_prop) (Eventually.of_forall fun w => hM (x + w))
  have dif : smear t f x - f x =
      2 * t / π * ∫ w, (f (x + w) - f x) * rexp (-(2 * t) * ‖w‖ ^ 2) := by
    simp only [sub_mul]
    rw [integral_sub ifw (i2.const_mul _), integral_const_mul, gaussInt (by positivity), sub]
    field_simp
  have point (w : ℂ) : ‖(f (x + w) - f x) * rexp (-(2 * t) * ‖w‖ ^ 2)‖ ≤
      ε / 2 * rexp (-(2 * t) * ‖w‖ ^ 2) + 2 * M * rexp (-(t * δ ^ 2)) * rexp (-t * ‖w‖ ^ 2) := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases h : ‖w‖ < δ
    · have a : ‖f (x + w) - f x‖ ≤ ε / 2 := by
        have := hδ (a := x + w) (b := x) (by simpa [dist_eq_norm] using h)
        exact (dist_eq_norm (f (x + w)) (f x) ▸ this).le
      exact (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (by positivity))
    · have a : ‖f (x + w) - f x‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM (x + w), hM x])
      have b : rexp (-(2 * t) * ‖w‖ ^ 2) ≤ rexp (-(t * δ ^ 2)) * rexp (-t * ‖w‖ ^ 2) := by
        rw [← Real.exp_add]
        have := pow_le_pow_left₀ pδ.le (not_lt.mp h) 2
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc _ ≤ 2 * M * (rexp (-(t * δ ^ 2)) * rexp (-t * ‖w‖ ^ 2)) :=
            mul_le_mul a b (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by
          rw [mul_assoc (2 * M)]
          exact le_add_of_nonneg_left (by positivity)
  have bound := norm_integral_le_of_norm_le
    ((i2.const_mul (ε / 2)).add (i1.const_mul (2 * M * rexp (-(t * δ ^ 2)))))
    (Eventually.of_forall point)
  have val : ∫ w : ℂ, (ε / 2 * rexp (-(2 * t) * ‖w‖ ^ 2) +
      2 * M * rexp (-(t * δ ^ 2)) * rexp (-t * ‖w‖ ^ 2)) =
      ε / 2 * (π / (2 * t)) + 2 * M * rexp (-(t * δ ^ 2)) * (π / t) := by
    rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      gaussInt (by positivity), gaussInt pt]
  have bound' : |∫ w, (f (x + w) - f x) * rexp (-(2 * t) * ‖w‖ ^ 2)| ≤
      ε / 2 * (π / (2 * t)) + 2 * M * rexp (-(t * δ ^ 2)) * (π / t) := val ▸ bound
  rw [dif, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left bound' (by positivity)).trans ?_
  have : 2 * t / π * (ε / 2 * (π / (2 * t)) + 2 * M * rexp (-(t * δ ^ 2)) * (π / t)) =
      ε / 2 + 4 * M * rexp (-(t * δ ^ 2)) := by
    field_simp
    ring
  rw [this]
  linarith

/-- The integrals exchanged: `∫ smear f dμ = (2t/π) ∫ f g_μ dλ`. -/
lemma smearInt [IsProbabilityMeasure μ] {f : ℂ → ℝ} (cf : Continuous f)
    (sf : HasCompactSupport f) (ht : 0 < t) :
    Integrable (smear t f) μ ∧ ∫ x, smear t f x ∂μ = 2 * t / π * ∫ z, f z * g t μ z := by
  have i : Integrable (Function.uncurry fun (x z : ℂ) => f z * rexp (-(2 * t) * ‖x - z‖ ^ 2))
      (μ.prod volume) := by
    have a : Integrable (fun p : ℂ × ℂ => (1 : ℝ) * f p.2) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (cf.integrable_of_hasCompactSupport sf)
    refine a.mono (by unfold Function.uncurry; fun_prop) (Eventually.of_forall fun p => ?_)
    rw [Function.uncurry, norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (expLe (by positivity) _)
  refine ⟨i.integral_prod_left.const_mul _, ?_⟩
  simp only [smear, integral_const_mul]
  rw [integral_integral_swap i]
  simp only [integral_const_mul, g]

/-- ana.potential.energy.proof, Step 4. A vanishing defect gives equal measures. -/
theorem equal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : defect μ ν = 0) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have cf : Continuous f := f.continuous
  have sf : HasCompactSupport f := f.hasCompactSupport
  have intf (α : Measure ℂ) [IsProbabilityMeasure α] : Integrable f α :=
    cf.integrable_of_hasCompactSupport sf
  refine eq_of_forall_dist_le fun ε pe => ?_
  rw [Real.dist_eq]
  obtain ⟨t, ⟨pt, eq⟩, close⟩ := ((equalPotentials h).and_eventually
    (smearUniform cf sf (half_pos pe))).exists
  have near (α : Measure ℂ) [IsProbabilityMeasure α] :
      |∫ x, smear t f x ∂α - ∫ x, f x ∂α| ≤ ε / 2 := by
    rw [← integral_sub (smearInt cf sf pt).1 (intf α)]
    have := norm_integral_le_of_norm_le_const (μ := α) (f := fun x => smear t f x - f x)
      (Eventually.of_forall close)
    simpa using this
  have same : ∫ x, smear t f x ∂μ = ∫ x, smear t f x ∂ν := by
    rw [(smearInt cf sf pt).2, (smearInt cf sf pt).2, eq]
  have a := abs_le.mp (near μ)
  have b := abs_le.mp (near ν)
  rw [same] at a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A radius `R` that is at least every distance in a compact set. -/
lemma radius (hK : IsCompact K) : ∃ R > 0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨2 * |C| + 1, by positivity, fun x hx y hy => ?_⟩
  linarith [norm_sub_le x y, hC x hx, hC y hy, le_abs_self C]

/-- The kernel is bounded from below on a compact set, and the energies are not `-∞`. -/
lemma notBot [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hK : IsCompact K)
    (hμ : OnSet K μ) (hν : OnSet K ν) : I μ ν ≠ ⊥ := by
  obtain ⟨R, pR, hR⟩ := radius hK
  rw [translate hμ hν pR hR]
  by_cases h : J R μ ν = ⊤
  · rw [h, EReal.coe_ennreal_top, EReal.top_sub_coe]
    exact bot_lt_top.ne'
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

lemma kerBelow (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) :
    ∀ x ∈ K, ∀ y ∈ K, ((-Real.log R : ℝ) : EReal) ≤ ker x y := by
  intro x hx y hy
  by_cases e : x = y
  · simp [ker, e]
  have pd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  simp only [ker, e, ite_false]
  rw [EReal.coe_le_coe_iff, one_div, Real.log_inv]
  exact neg_le_neg (Real.log_le_log pd (hR x hx y hy))

/-- The energy is finite exactly if `J` is. -/
lemma finiteIff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : OnSet K μ)
    (hν : OnSet K ν) (pR : 0 < R) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) :
    (I μ ν ≠ ⊤ ↔ J R μ ν ≠ ⊤) ∧
      (J R μ ν ≠ ⊤ → I μ ν = (((J R μ ν).toReal - Real.log R : ℝ) : EReal)) := by
  rw [translate hμ hν pR hR]
  have b (h : J R μ ν ≠ ⊤) : (J R μ ν : EReal) - ((Real.log R : ℝ) : EReal) =
      (((J R μ ν).toReal - Real.log R : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal h]
  refine ⟨⟨fun h j => h ?_, fun h => ?_⟩, b⟩
  · rw [j, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · rw [b h]
    exact EReal.coe_ne_top _

/-- ana.potential.energy.proof. The kernel is bounded from below, so the energies are in
`ℝ ∪ {∞}`. If two energies are finite, so is the mixed one, and `2 I(μ,ν) ≤ I(μ) + I(ν)` with
equality only for `μ = ν`. -/
theorem energy (hK : IsCompact K) (_ne : K.Nonempty) (μ ν : Measure ℂ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : OnSet K μ) (hν : OnSet K ν) :
    (∃ m : ℝ, ∀ x ∈ K, ∀ y ∈ K, (m : EReal) ≤ ker x y) ∧ I μ ν ≠ ⊥ ∧
    (I μ μ ≠ ⊤ → I ν ν ≠ ⊤ → I μ ν ≠ ⊤ ∧ 2 * I μ ν ≤ I μ μ + I ν ν ∧
      (2 * I μ ν = I μ μ + I ν ν ↔ μ = ν)) := by
  obtain ⟨R, pR, hR⟩ := radius hK
  refine ⟨⟨_, kerBelow hR⟩, notBot hK hμ hν, fun fμ fν => ?_⟩
  obtain ⟨a1, a2⟩ := finiteIff hμ hμ pR hR
  obtain ⟨b1, b2⟩ := finiteIff hν hν pR hR
  obtain ⟨c1, c2⟩ := finiteIff hμ hν pR hR
  have jμ := a1.mp fμ
  have jν := b1.mp fν
  have le := Jle hμ hν pR hR
  have j : J R μ ν ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top two_ne_zero, top_le_iff] at le
    exact ENNReal.add_ne_top.mpr ⟨jμ, jν⟩ le
  have bal := balance hμ hν pR hR
  have dfin : defect μ ν ≠ ⊤ := by
    intro h
    rw [h, add_top] at bal
    exact ENNReal.add_ne_top.mpr ⟨jμ, jν⟩ bal
  have r := congrArg ENNReal.toReal bal
  rw [ENNReal.toReal_add jμ jν, ENNReal.toReal_add (by finiteness) dfin, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at r
  have nn : 0 ≤ (defect μ ν).toReal := ENNReal.toReal_nonneg
  have two : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  refine ⟨c1.mpr j, ?_, ?_⟩
  · rw [a2 jμ, b2 jν, c2 j, two, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · constructor
    · intro e
      rw [a2 jμ, b2 jν, c2 j, two, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at e
      refine equal ((ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right dfin)
    · rintro rfl
      rw [a2 jμ, two, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring

end Arche.Lessons.Potential.Energy
