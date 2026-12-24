import Arche.Lessons.FredholmDeterminant.Function
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
The example ana.fredholm.eg-string: the operator with the kernel `min(s,t)` on `L²([0,1])`.
The number `j ≥ 1` of the text is `j + 1` here.
-/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Arche.Lessons.FredholmDeterminant.String
open FredholmOperators.HilbertSchmidt FredholmOperators.Trace

/-- The space `L²([0,1])`. -/
abbrev E := Lp ℂ 2 unit

local postfix:max "⋆" => ContinuousLinearMap.adjoint

/-! ### Operators with a bounded kernel -/

/-- A bounded measurable kernel on the square. -/
structure Ker where
  /-- the function -/
  k : ℝ → ℝ → ℂ
  meas : Measurable (Function.uncurry k)
  bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖k s t‖ ≤ 1

lemma ae_unit : ∀ᵐ s ∂unit, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

lemma ae_square : ∀ᵐ z ∂unit.prod unit, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 :=
  (Measure.ae_prod_iff_ae_ae (μ := unit) (ν := unit)
    (p := fun z : ℝ × ℝ => z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1)
    (measurableSet_Icc.prod measurableSet_Icc)).mpr (by
      filter_upwards [ae_unit] with x hx
      filter_upwards [ae_unit] with y hy
      exact ⟨hx, hy⟩)

namespace Ker

lemma ae_bound (K : Ker) : ∀ᵐ z ∂unit.prod unit, ‖K.k z.1 z.2‖ ≤ 1 := by
  filter_upwards [ae_square] with z hz
  exact K.bound _ hz.1 _ hz.2

lemma memLp (K : Ker) : MemLp (Function.uncurry K.k) 2 (unit.prod unit) :=
  .of_bound K.meas.aestronglyMeasurable 1 K.ae_bound

/-- The integral operator with the kernel `K`. -/
def op (K : Ker) : E →L[ℂ] E := kernelOp K.memLp.toLp

theorem apply (K : Ker) (f : E) : K.op f =ᵐ[unit] fun s => ∫ t, K.k s t * f t ∂unit := by
  filter_upwards [kernelOp_apply K.memLp.toLp f,
    Measure.ae_ae_of_ae_prod K.memLp.coeFn_toLp] with s hs hk
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [hk] with t ht
  rw [ht]; rfl

/-- ana.fredholm.hilbert-schmidt (c). -/
theorem isHS (K : Ker) : IsHS K.op := by
  obtain ⟨S, ⟨h, h', _⟩, _⟩ := partC K.memLp.toLp
  have : S = K.op := ContinuousLinearMap.ext fun f =>
    Lp.ext ((h f).trans (kernelOp_apply _ f).symm)
  exact this ▸ h'

end Ker

lemma int (f : E) : Integrable f unit := (Lp.memLp f).integrable (by norm_num)

lemma int_prod (K : Ker) {f g : ℝ → ℂ} (hf : Integrable f unit) (hg : Integrable g unit) :
    Integrable (fun z : ℝ × ℝ => K.k z.1 z.2 * (f z.1 * g z.2)) (unit.prod unit) :=
  (hf.mul_prod hg).bdd_mul K.meas.aestronglyMeasurable K.ae_bound

/-- The kernel of the adjoint operator. -/
def Ker.flip (K : Ker) : Ker where
  k s t := conj (K.k t s)
  meas := Complex.continuous_conj.measurable.comp (K.meas.comp measurable_swap)
  bound s hs t ht := by rw [RCLike.norm_conj]; exact K.bound t ht s hs

theorem Ker.adjoint (K : Ker) : K.op⋆ = K.flip.op := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  have hx : Integrable (fun t => conj (x t)) unit :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (int x))
  rw [L2.inner_def, L2.inner_def]
  calc ∫ s, ⟪K.flip.op x s, y s⟫_ℂ ∂unit
      = ∫ s, ∫ t, K.k t s * (conj (x t) * y s) ∂unit ∂unit := by
        refine integral_congr_ae ?_
        filter_upwards [K.flip.apply x] with s hs
        rw [hs, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [flip, map_mul, Complex.conj_conj]; ring
    _ = ∫ t, ∫ s, K.k t s * (conj (x t) * y s) ∂unit ∂unit :=
        (integral_integral_swap (int_prod K hx (int y))).symm
    _ = ∫ t, ⟪x t, K.op y t⟫_ℂ ∂unit := by
        refine integral_congr_ae ?_
        filter_upwards [K.apply y] with t ht
        rw [ht, RCLike.inner_apply, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        ring

/-- The kernel of a product, by the exchange of the two integrals. -/
theorem Ker.mul (K L M : Ker)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, K.k s u * L.k u t ∂unit = M.k s t) :
    K.op * L.op = M.op := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [K.apply (L.op f), M.apply f, ae_unit] with s h1 h2 hs
  rw [h2]
  refine h1.trans ?_
  have i : Integrable (fun z : ℝ × ℝ => K.k s z.1 * (L.k z.1 z.2 * (1 * f z.2)))
      (unit.prod unit) := by
    refine (int_prod L (integrable_const (1 : ℂ)) (int f)).bdd_mul (c := 1)
      (K.meas.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [ae_square] with z hz
    exact K.bound s hs _ hz.1
  calc ∫ u, K.k s u * L.op f u ∂unit = ∫ u, ∫ t, K.k s u * (L.k u t * (1 * f t)) ∂unit ∂unit := by
        refine integral_congr_ae ?_
        filter_upwards [L.apply f] with u hu
        rw [hu, ← integral_const_mul]
        simp only [one_mul]
    _ = ∫ t, ∫ u, K.k s u * (L.k u t * (1 * f t)) ∂unit ∂unit := integral_integral_swap i
    _ = ∫ t, M.k s t * f t ∂unit := by
        refine integral_congr_ae ?_
        filter_upwards [ae_unit] with t ht
        rw [← h s hs t ht, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        ring

/-! ### A trace class operator -/

/-- The kernel of `V`: it is `1` for `t ≤ s` and `0` for `t > s`. -/
def v : Ker where
  k s t := if t ≤ s then 1 else 0
  meas := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const
  bound s _ t _ := by split_ifs <;> simp

/-- The kernel `min(s,t)`. -/
def m : Ker where
  k s t := ((min s t : ℝ) : ℂ)
  meas := by fun_prop
  bound s hs t ht := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min hs.1 ht.1)]
    exact (min_le_left _ _).trans hs.2

/-- The operator `V`. -/
def V : E →L[ℂ] E := v.op

/-- The operator `T` of the string. -/
def T : E →L[ℂ] E := m.op

lemma int_low {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : ℝ → ℂ) :
    ∫ t, (if t ≤ s then 1 else 0) * h t ∂unit = ∫ t in (0 : ℝ)..s, h t := by
  have : (fun t => (if t ≤ s then (1 : ℂ) else 0) * h t) = (Iic s).indicator h := by
    ext t; simp [indicator_apply]
  rw [this, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hs.1,
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h.1, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.trans hs.2⟩, h'⟩

lemma int_high {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : ℝ → ℂ) :
    ∫ t, (if s ≤ t then 1 else 0) * h t ∂unit = ∫ t in s..1, h t := by
  have : (fun t => (if s ≤ t then (1 : ℂ) else 0) * h t) = (Ici s).indicator h := by
    ext t; simp [indicator_apply]
  rw [this, setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hs.2,
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext t; simp only [mem_inter_iff, mem_Icc, mem_Ici]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h', h.2⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨hs.1.trans h, h'⟩, h⟩

/-- `(Vf)(s) = ∫₀ˢ f`. -/
theorem V_apply (f : E) : V f =ᵐ[unit] fun s => ∫ t in (0 : ℝ)..s, f t := by
  filter_upwards [v.apply f, ae_unit] with s h hs
  exact h.trans (int_low hs f)

/-- `(V*f)(u) = ∫ᵤ¹ f`. -/
theorem Vadj_apply (f : E) : V⋆ f =ᵐ[unit] fun u => ∫ t in u..1, f t := by
  rw [V, v.adjoint]
  filter_upwards [v.flip.apply f, ae_unit] with s h hs
  rw [← int_high hs f, h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Ker.flip, v]
  split_ifs <;> simp

/-- `T = VV*`: the numbers `u ≤ s` with `u ≤ t` form an interval of the length `min(s,t)`. -/
theorem T_eq : T = V * V⋆ := by
  rw [V, v.adjoint]
  refine (Ker.mul v v.flip m fun s hs t ht => ?_).symm
  have hm : min s t ∈ Icc (0 : ℝ) 1 := ⟨le_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩
  have e : ∀ u, v.k s u * v.flip.k u t = (if u ≤ min s t then 1 else 0) * 1 := fun u => by
    simp only [Ker.flip, v, le_min_iff]
    by_cases h1 : u ≤ s <;> by_cases h2 : u ≤ t <;> simp [h1, h2]
  simp only [e]
  rw [int_low hm fun _ => 1]
  simp [m]

theorem T_apply (f : E) :
    T f =ᵐ[unit] fun s => ∫ t in Icc (0 : ℝ) 1, ((min s t : ℝ) : ℂ) * f t := m.apply f

theorem T_traceClass : TraceClass T := by
  rw [T_eq]; exact .product v.isHS v.isHS.adjoint

theorem T_selfAdjoint : T⋆ = T := by
  rw [T_eq]
  change (V ∘L V⋆)⋆ = V ∘L V⋆
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

lemma inner_T (f : E) : ⟪f, T f⟫_ℂ = ((‖V⋆ f‖ ^ 2 : ℝ) : ℂ) := by
  rw [T_eq]
  change ⟪f, V (V⋆ f)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-! ### The kernel is zero -/

/-- `f`, continued by `0` to the line. -/
def ext (f : E) : ℝ → ℂ := (Icc 0 1).indicator f

lemma ext_ae (f : E) : ext f =ᵐ[unit] f := 
  indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet

lemma ext_int (f : E) : Integrable (ext f) := (integrable_indicator_iff measurableSet_Icc).mpr (int f)

lemma congr_low {h k : ℝ → ℂ} (e : h =ᵐ[unit] k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..s, h t = ∫ t in (0 : ℝ)..s, k t := by
  rw [← int_low hs, ← int_low hs]
  exact integral_congr_ae (e.mono fun t ht => by simp only [ht])

lemma congr_high {h k : ℝ → ℂ} (e : h =ᵐ[unit] k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ t in s..1, h t = ∫ t in s..1, k t := by
  rw [← int_high hs, ← int_high hs]
  exact integral_congr_ae (e.mono fun t ht => by simp only [ht])

/-- The continuous function `u ↦ ∫ᵤ¹ f`. -/
def prim (f : E) (u : ℝ) : ℂ := ∫ t in u..1, ext f t

lemma prim_continuous (f : E) : Continuous (prim f) := by
  have : prim f = fun u => -∫ t in (1 : ℝ)..u, ext f t := by
    ext u; exact intervalIntegral.integral_symm _ _
  rw [this]
  exact (intervalIntegral.continuous_primitive
    (fun a b => (ext_int f).intervalIntegrable) 1).neg

lemma prim_ae (f : E) : V⋆ f =ᵐ[unit] prim f := by
  filter_upwards [Vadj_apply f, ae_unit] with u h hu
  rw [h]; exact (congr_high (ext_ae f) hu).symm

lemma Vadj_injective {f : E} (h : V⋆ f = 0) : f = 0 := by
  -- the integral `∫ᵤ¹ f` is `0` for almost all `u`, and for all `u` by continuity
  have z : EqOn (prim f) (fun _ => 0) (Icc 0 1) := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ (prim_continuous f).continuousOn
      continuousOn_const
    filter_upwards [prim_ae f, h ▸ Lp.coeFn_zero ℂ 2 unit] with u h1 h2
    rw [← h1, h2]; rfl
  -- the derivative of the integral is `f` almost everywhere
  refine Lp.ext ?_
  have d := ae_restrict_of_ae (s := Icc (0 : ℝ) 1)
    (LocallyIntegrable.ae_hasDerivAt_integral (ext_int f).locallyIntegrable)
  have o : ∀ᵐ x ∂unit, x ∈ Ioo (0 : ℝ) 1 := by
    have e : unit = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    rw [e]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ext_ae f, d, Lp.coeFn_zero ℂ 2 unit, o] with x h1 h2 h3 hx
  rw [h3, ← h1]
  refine (h2 1).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
  rw [intervalIntegral.integral_symm]
  exact neg_eq_zero.mpr (z hu)

/-- The kernel of `T` is zero. -/
theorem T_injective {f : E} (h : T f = 0) : f = 0 := by
  have k := inner_T f
  rw [h, inner_zero_right] at k
  refine Vadj_injective (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_))
  exact_mod_cast k.symm

/-! ### The eigenvectors -/

lemma sin_deriv (ω x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.sin (ω * x) : ℝ) : ℂ))
    ((Real.cos (ω * x) * ω : ℝ) : ℂ) x := by
  have h := ((hasDerivAt_id x).const_mul ω).sin.ofReal_comp
  simpa using h

lemma cos_deriv (ω x : ℝ) : HasDerivAt (fun x : ℝ => ((Real.cos (ω * x) : ℝ) : ℂ))
    ((-Real.sin (ω * x) * ω : ℝ) : ℂ) x := by
  have h := ((hasDerivAt_id x).const_mul ω).cos.ofReal_comp
  simpa using h

/-- The equation `F'' = -ω² F` with `F(0) = 0` and `F'(1) = 0`, where `F' = ω² G`. -/
lemma equation {F G : ℝ → ℂ} {ω : ℝ}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F ((ω : ℂ) ^ 2 * G x) x)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G (-F x) x) (h0 : F 0 = 0) (h1 : G 1 = 0) :
    (∀ x ∈ Icc (0 : ℝ) 1, F x = ω * G 0 * (Real.sin (ω * x) : ℝ)) ∧
      ω * G 0 * (Real.cos ω : ℝ) = 0 := by
  let a : ℝ → ℂ := fun x => F x * (Real.sin (ω * x) : ℝ) + ω * G x * (Real.cos (ω * x) : ℝ)
  let b : ℝ → ℂ := fun x => F x * (Real.cos (ω * x) : ℝ) - ω * G x * (Real.sin (ω * x) : ℝ)
  have da : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt a 0 x := fun x hx =>
    (((hF x hx).mul (sin_deriv ω x)).add
      (((hG x hx).const_mul (ω : ℂ)).mul (cos_deriv ω x))).congr_deriv (by push_cast; ring)
  have db : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt b 0 x := fun x hx =>
    (((hF x hx).mul (cos_deriv ω x)).sub
      (((hG x hx).const_mul (ω : ℂ)).mul (sin_deriv ω x))).congr_deriv (by push_cast; ring)
  have ca : ∀ x ∈ Icc (0 : ℝ) 1, a x = ω * G 0 := fun x hx => by
    rw [constant_of_has_deriv_right_zero (fun y hy => (da y hy).continuousAt.continuousWithinAt)
      (fun y hy => (da y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx]
    simp [a]
  have cb : ∀ x ∈ Icc (0 : ℝ) 1, b x = 0 := fun x hx => by
    rw [constant_of_has_deriv_right_zero (fun y hy => (db y hy).continuousAt.continuousWithinAt)
      (fun y hy => (db y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx]
    simp [b, h0]
  have py (x : ℝ) : ((Real.sin (ω * x) : ℝ) : ℂ) ^ 2 + ((Real.cos (ω * x) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (ω * x)
  constructor
  · intro x hx
    rw [← ca x hx]
    linear_combination -(F x) * py x + (Real.cos (ω * x) : ℝ) * cb x hx
  · have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have p := py 1
    have ha := ca 1 o
    have hb := cb 1 o
    simp only [a, b, h1, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at ha hb p
    rw [← ha]
    linear_combination (Real.sin ω : ℝ) * hb

lemma sin_memLp (ω : ℝ) : MemLp (fun s : ℝ => ((Real.sin (ω * s) : ℝ) : ℂ)) 2 unit :=
  .of_bound (by fun_prop) 1 (Eventually.of_forall fun s => by
    rw [Complex.norm_real]; exact Real.abs_sin_le_one _)

/-- The class of the function `s ↦ sin ωs`. -/
def sinE (ω : ℝ) : E := (sin_memLp ω).toLp

lemma sinE_ae (ω : ℝ) : sinE ω =ᵐ[unit] fun s : ℝ => ((Real.sin (ω * s) : ℝ) : ℂ) :=
  (sin_memLp ω).coeFn_toLp

/-- The frequencies `(j - 1/2)π` with `j ≥ 1`, numbered from `0`. -/
def om (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) * Real.pi

/-- The numbers `λ_j = 1 / ((j - 1/2)² π²)` with `j ≥ 1`, numbered from `0`. -/
def ev (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2)

lemma om_pos (j : ℕ) : 0 < om j := by unfold om; positivity
lemma ev_eq (j : ℕ) : ev j = 1 / om j ^ 2 := by rw [ev, om, mul_pow]
lemma ev_pos (j : ℕ) : 0 < ev j := by unfold ev; positivity

lemma cos_om (j : ℕ) : Real.cos (om j) = 0 :=
  Real.cos_eq_zero_iff.mpr ⟨j, by rw [om]; push_cast; ring⟩

lemma ev_injective : Function.Injective ev := by
  intro i j h
  rw [ev_eq, ev_eq, one_div, one_div, inv_inj,
    sq_eq_sq₀ (om_pos i).le (om_pos j).le] at h
  have := mul_right_cancel₀ Real.pi_ne_zero h
  exact_mod_cast add_right_cancel this

lemma om_of_cos {ω : ℝ} (hω : 0 < ω) (h : Real.cos ω = 0) : ∃ j, ω = om j := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hk0 : 0 ≤ k := by
    by_contra hn
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  lift k to ℕ using hk0
  exact ⟨k, by rw [hk, om]; push_cast; ring⟩

/-- An eigenvector is a multiple of `sin ωs` with `ω = (j - 1/2)π`, and the eigenvalue is
`1/ω²`. -/
theorem eigen {f : E} (hf : f ≠ 0) {μ : ℂ} (h : T f = μ • f) :
    ∃ (j : ℕ) (c : ℂ), μ = (ev j : ℂ) ∧ f = c • sinE (om j) := by
  -- `μ` is a positive number `1/ω²`, since `μ ‖f‖² = ‖V* f‖² > 0`
  have pf : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have pv : 0 < ‖V⋆ f‖ := norm_pos_iff.mpr fun z => hf (Vadj_injective z)
  let ω : ℝ := ‖f‖ / ‖V⋆ f‖
  have hω : 0 < ω := div_pos pf pv
  have hμ : μ = ((1 / ω ^ 2 : ℝ) : ℂ) := by
    have k := inner_T f
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K] at k
    have pf' : (‖f‖ : ℂ) ≠ 0 := by exact_mod_cast pf.ne'
    have pv' : (‖V⋆ f‖ : ℂ) ≠ 0 := by exact_mod_cast pv.ne'
    simp only [ω]; push_cast
    field_simp
    push_cast at k
    exact k
  have hfT : f = ((ω : ℂ) ^ 2) • T f := by
    have : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    rw [h, smul_smul, hμ]; push_cast
    rw [mul_one_div_cancel (pow_ne_zero 2 this), one_smul]
  -- `f` may be taken continuous with `f(0) = 0`
  let F : ℝ → ℂ := fun s => (ω : ℂ) ^ 2 * ∫ u in (0 : ℝ)..s, prim f u
  have dF (x : ℝ) : HasDerivAt F ((ω : ℂ) ^ 2 * prim f x) x :=
    ((prim_continuous f).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  have fF : f =ᵐ[unit] F := by
    have e := Lp.coeFn_smul ((ω : ℂ) ^ 2) (T f)
    rw [← hfT] at e
    have e' : T f =ᵐ[unit] fun s => ∫ u in (0 : ℝ)..s, V⋆ f u := by
      rw [T_eq]; exact V_apply (V⋆ f)
    filter_upwards [e, e', ae_unit] with s h1 h2 hs
    rw [h1, Pi.smul_apply, h2, congr_low (prim_ae f) hs]; rfl
  -- `V* f` has the derivative `-f` and is `0` at `1`
  let G : ℝ → ℂ := fun u => ∫ t in u..1, F t
  have eG : ∀ u ∈ Icc (0 : ℝ) 1, prim f u = G u := fun u hu =>
    congr_high ((ext_ae f).trans fF) hu
  have dG (x : ℝ) : HasDerivAt G (-F x) x := by
    have : G = fun u => -∫ t in (1 : ℝ)..u, F t := by
      ext u; exact intervalIntegral.integral_symm _ _
    rw [this]
    exact (cF.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  obtain ⟨hs, hc⟩ := equation (ω := ω) (fun x hx => eG x hx ▸ dF x) (fun x _ => dG x)
    (by simp [F]) (by simp [G])
  have e : f = (ω * G 0) • sinE ω := by
    refine Lp.ext ?_
    filter_upwards [fF, Lp.coeFn_smul (ω * G 0) (sinE ω), sinE_ae ω, ae_unit] with x h1 h2 h3 hx
    rw [h1, h2, Pi.smul_apply, h3, hs x hx, smul_eq_mul]
  have nz : ω * G 0 ≠ 0 := fun z => hf (by rw [e, z, zero_smul])
  obtain ⟨j, hj⟩ := om_of_cos hω (by exact_mod_cast (mul_eq_zero.mp hc).resolve_left nz)
  exact ⟨j, ω * G 0, by rw [hμ, ev_eq, hj], by rw [← hj]; exact e⟩

/-- Conversely `(V* sin ω·)(u) = cos(ωu)/ω` and `T sin ω· = ω⁻² sin ω·` for `cos ω = 0`. -/
theorem T_sin (j : ℕ) : T (sinE (om j)) = (ev j : ℂ) • sinE (om j) := by
  set ω := om j with hω
  have o : (ω : ℂ) ≠ 0 := by exact_mod_cast (om_pos j).ne'
  have a : V⋆ (sinE ω) =ᵐ[unit] fun u : ℝ => ((Real.cos (ω * u) : ℝ) : ℂ) / ω := by
    filter_upwards [Vadj_apply (sinE ω), ae_unit] with u h hu
    rw [h, congr_high (sinE_ae ω) hu, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(((Real.cos (ω * x) : ℝ) : ℂ) / ω))
      (fun x _ => ((cos_deriv ω x).div_const _).neg.congr_deriv (by push_cast; field_simp))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_one, cos_om]; simp
  refine Lp.ext ?_
  rw [T_eq]
  filter_upwards [V_apply (V⋆ (sinE ω)), Lp.coeFn_smul (ev j : ℂ) (sinE ω), sinE_ae ω, ae_unit]
    with s h1 h2 h3 hs
  refine h1.trans ?_
  rw [congr_low a hs, h2, Pi.smul_apply, h3, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (((Real.sin (ω * x) : ℝ) : ℂ) / ω ^ 2))
      (fun x _ => ((sin_deriv ω x).div_const _).congr_deriv (by push_cast; field_simp))
      (Continuous.intervalIntegrable (by fun_prop) _ _), ev_eq]
  simp; ring

lemma norm_sinE (j : ℕ) : ‖sinE (om j)‖ ^ 2 = 1 / 2 := by
  set ω := om j with hω
  have o : ω ≠ 0 := (om_pos j).ne'
  have h : ((‖sinE ω‖ ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sinE ω)).symm.trans ?_
    rw [L2.inner_def]
    have : ∫ s, ⟪sinE ω s, sinE ω s⟫_ℂ ∂unit = ∫ s, ((Real.sin (ω * s) ^ 2 : ℝ) : ℂ) ∂unit := by
      refine integral_congr_ae ?_
      filter_upwards [sinE_ae ω] with s hs
      rw [hs, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
    rw [this, integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => x / 2 - Real.sin (ω * x) * Real.cos (ω * x) / (2 * ω)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · rw [mul_one, cos_om]; simp
    · have l : HasDerivAt (fun x => ω * x) ω x := by simpa using (hasDerivAt_id x).const_mul ω
      refine (((hasDerivAt_id x).div_const 2).sub ((l.sin.mul l.cos).div_const _)).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (ω * x)
      field_simp
      linear_combination -this
  exact_mod_cast h

lemma sinE_ne (j : ℕ) : sinE (om j) ≠ 0 := fun h => by
  have := norm_sinE j
  rw [h] at this; norm_num at this

/-- The eigenvalues are the numbers `λ_j`. -/
theorem eigenvalues (μ : ℂ) :
    Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ ↔ ∃ j, μ = (ev j : ℂ) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    obtain ⟨j, _, e, _⟩ := eigen hf.2 (Module.End.mem_eigenspace_iff.mp hf.1)
    exact ⟨j, e⟩
  · rintro ⟨j, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (T_sin j), sinE_ne j⟩

/-- Each eigenspace has the dimension `1`. -/
theorem eigenspace_dim (j : ℕ) :
    Module.finrank ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E) (ev j : ℂ)) = 1 := by
  refine finrank_eq_one_iff'.mpr
    ⟨⟨sinE (om j), Module.End.mem_eigenspace_iff.mpr (T_sin j)⟩,
      fun h => sinE_ne j (congrArg Subtype.val h), fun w => ?_⟩
  by_cases hw : (w : E) = 0
  · exact ⟨0, Subtype.ext (by simp [hw])⟩
  · obtain ⟨i, c, e, h⟩ := eigen hw (Module.End.mem_eigenspace_iff.mp w.2)
    obtain rfl := ev_injective (Complex.ofReal_injective e)
    exact ⟨c, Subtype.ext h.symm⟩

/-- The normed eigenvector `√2 sin((j - 1/2)πs)`. -/
def vec (j : ℕ) : E := ((√2 : ℝ) : ℂ) • sinE (om j)

lemma T_vec (j : ℕ) : T (vec j) = (ev j : ℂ) • vec j := by
  rw [vec, map_smul, T_sin, smul_comm]

lemma T_symmetric : (T : E →ₗ[ℂ] E).IsSymmetric := fun x y => by
  change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, T_selfAdjoint]

lemma vec_orthonormal : Orthonormal ℂ vec := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · have : ‖vec j‖ ^ 2 = 1 := by
      rw [vec, norm_smul, mul_pow, norm_sinE, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt two_pos.le]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  · have e := T_symmetric (vec i) (vec j)
    change ⟪T (vec i), vec j⟫_ℂ = ⟪vec i, T (vec j)⟫_ℂ at e
    rw [T_vec, T_vec, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at e
    have : (ev i : ℂ) - ev j ≠ 0 :=
      sub_ne_zero.mpr fun q => h (ev_injective (Complex.ofReal_injective q))
    exact (mul_eq_zero.mp (show ((ev i : ℂ) - ev j) * ⟪vec i, vec j⟫_ℂ = 0 by
      rw [sub_mul, e, sub_self])).resolve_left this

/-- By the spectral theorem, and as the kernel is `0`, the eigenvectors form a basis. -/
def basis : HilbertBasis ℕ ℂ E :=
  .mkOfOrthogonalEqBot vec_orthonormal <| by
    have s := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      T_traceClass.isCompact T_symmetric
    rw [eq_bot_iff, ← s]
    refine Submodule.orthogonal_le (iSup_le fun μ f hf => ?_)
    have hf := Module.End.mem_eigenspace_iff.mp hf
    by_cases h0 : f = 0
    · rw [h0]; exact Submodule.zero_mem _
    obtain ⟨j, c, -, e⟩ := eigen h0 hf
    have : sinE (om j) = (((√2 : ℝ) : ℂ)⁻¹) • vec j := by
      rw [vec, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
    rw [e, this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

lemma basis_apply (j : ℕ) : basis j = vec j := by rw [basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

lemma T_basis (j : ℕ) : T (basis j) = (ev j : ℂ) • basis j := by rw [basis_apply, T_vec]

/-! ### The product and the series -/

/-- The series `∑ z^k / (2k)!`. -/
def S (z : ℂ) : ℂ := ∑' k : ℕ, z ^ k / ((2 * k).factorial : ℂ)

/-- The coefficients as a power series. -/
def ser : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k => 1 / ((2 * k).factorial : ℂ)

lemma ser_radius : ser.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  rw [ser, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_one, Complex.norm_natCast,
    one_div_mul_eq_div]
  gcongr
  omega

lemma S_series : HasFPowerSeriesOnBall S ser 0 ⊤ := by
  have h := ser.hasFPowerSeriesOnBall (by rw [ser_radius]; exact ENNReal.zero_lt_top)
  rw [ser_radius] at h
  convert h using 1
  ext z
  rw [S, ser, FormalMultilinearSeries.sum]
  refine tsum_congr fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div_mul_eq_div]

/-- The series is an entire function. -/
lemma S_entire : AnalyticOnNhd ℂ S univ := by
  have h := S_series.analyticOnNhd
  rwa [Metric.eball_top] at h

/-- The coefficient of `z` is `1/2`. -/
lemma S_deriv : HasDerivAt S (1 / 2) 0 := by
  have h := S_series.hasFPowerSeriesAt.hasDerivAt
  rw [ser, FormalMultilinearSeries.ofScalars_apply_eq] at h
  simpa [Nat.factorial] using h

/-- For `z = -w²` the series is `cos w`. -/
lemma S_cos (w : ℝ) : S (-(w : ℂ) ^ 2) = (Real.cos w : ℝ) := by
  have h := Complex.hasSum_ofReal.mpr (Real.hasSum_cos w)
  rw [S, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  push_cast
  rw [neg_pow, ← pow_mul]

/-- For `z = r²` the series is `cosh r`. -/
lemma S_cosh (r : ℝ) : S ((r : ℂ) ^ 2) = (Real.cosh r : ℝ) := by
  have h := Complex.hasSum_ofReal.mpr (Real.hasSum_cosh r)
  rw [S, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  push_cast
  rw [← pow_mul]

/-- The factors with `n = 2m` of the product for `sin 2w` are those of the product for `sin w`,
and those with `n = 2j - 1` are `1 - w² / ((j - 1/2)² π²)`. -/
lemma cancel (w : ℝ) (N : ℕ) :
    ∏ n ∈ Finset.range (2 * N), (1 - (2 * w / Real.pi) ^ 2 / ((n : ℝ) + 1) ^ 2) =
      (∏ m ∈ Finset.range N, (1 - (w / Real.pi) ^ 2 / ((m : ℝ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range N, (1 - w ^ 2 * ev j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : 1 - (2 * w / Real.pi) ^ 2 / (((2 * N : ℕ) : ℝ) + 1) ^ 2 = 1 - w ^ 2 * ev N := by
      rw [ev]; push_cast; field_simp
    have e2 : 1 - (2 * w / Real.pi) ^ 2 / (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 2 =
        1 - (w / Real.pi) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
      push_cast; field_simp; ring
    rw [e1, e2]; ring

/-- `cos w = sin 2w / (2 sin w)` as a product, by ana.gamma.sine. -/
lemma cos_product {w : ℝ} (h0 : 0 < w) (h1 : w < Real.pi / 2) :
    Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - w ^ 2 * ev j)) atTop (𝓝 (Real.cos w)) := by
  have ps : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have a := (Real.tendsto_euler_sin_prod (2 * w / Real.pi)).comp
    (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
  have b := Real.tendsto_euler_sin_prod (w / Real.pi)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at a b
  have q := (a.div b ps.ne').div_const 2
  have v : Real.sin (2 * w) / Real.sin w / 2 = Real.cos w := by
    rw [Real.sin_two_mul]; field_simp
  rw [v] at q
  refine q.congr' ?_
  filter_upwards [b.eventually_ne ps.ne'] with N hN
  simp only [Pi.div_apply, Function.comp_apply, id]
  rw [cancel]
  have hN' := (mul_ne_zero_iff.mp hN).2
  have := h0.ne'
  generalize ∏ j ∈ Finset.range N, (1 - (w / Real.pi) ^ 2 / ((j : ℝ) + 1) ^ 2) = p at hN'
  field_simp

/-- An entire function that is given by the product is the series: both agree for
`-π²/4 < z < 0`, and so everywhere by ana.complex.identity. -/
theorem product_eq {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hp : ∀ z, Tendsto (fun N => ∏ j ∈ Finset.range N, (1 + z * (ev j : ℂ))) atTop (𝓝 (D z))) :
    D = S := by
  have agree {w : ℝ} (h0 : 0 < w) (h1 : w < Real.pi / 2) :
      D (-(w : ℂ) ^ 2) = S (-(w : ℂ) ^ 2) := by
    rw [S_cos]
    refine tendsto_nhds_unique (hp _)
      (((Complex.continuous_ofReal.tendsto _).comp (cos_product h0 h1)).congr fun N => ?_)
    rw [Function.comp_apply, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  refine hD.differentiableOn.analyticOnNhd isOpen_univ |>.eq_of_frequently_eq
    (z₀ := -(1 : ℂ)) S_entire ?_
  have t0 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h.const_sub 1
  have pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have t : Tendsto (fun n : ℕ => -(((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) ^ 2) atTop
      (𝓝[≠] (-(1 : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa using (((Complex.continuous_ofReal.tendsto _).comp t0).pow 2).neg
    · have h' : -(1 - 1 / ((n : ℝ) + 2)) ^ 2 = -1 :=
        Complex.ofReal_injective (by simpa using h)
      nlinarith [pos n]
  exact t.frequently (Frequently.of_forall fun n =>
    agree (by linarith [pos n]) (by linarith [pos n, Real.pi_gt_three]))

/-- `∫₀¹ min(s,s) ds = 1/2`. -/
lemma diagonal : ∫ s in Icc (0 : ℝ) 1, min s s = 1 / 2 := by
  simp only [min_self]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- The sum of the eigenvalues is the trace. -/
lemma trace_sum_ev : HasSum (fun j => (ev j : ℂ)) (trace T) := by
  have h := (trace_hasSum basis T_traceClass).2
  refine h.congr_fun fun j => ?_
  rw [T_basis, inner_smul_right, inner_self_eq_norm_sq_to_K, basis.orthonormal.1]
  simp

/-! ### The determinant and the trace -/

lemma S_hasSum (z : ℂ) : HasSum (fun k : ℕ => z ^ k / ((2 * k).factorial : ℂ)) (S z) := by
  refine (Summable.of_norm ?_).hasSum
  refine (Real.summable_pow_div_factorial ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  gcongr
  omega

/-- By ana.fredholm.determinant-function (a) and (c) the function `D(z) = det(1+zT)` is entire
and given by the product. -/
theorem det_eq : Function.D T = S :=
  product_eq (Function.holomorphic T_traceClass).1 fun z =>
    ((Function.product basis T_traceClass T_basis).2 z).tendsto_prod_nat

/-- The coefficient of `z` is the trace. -/
theorem trace_eq_half : trace T = 1 / 2 := by
  rw [← (Function.holomorphic T_traceClass).2.2, det_eq, S_deriv.deriv]

/-- ana.fredholm.eg-string, all parts. Here `det (z • T)` is `det(1+zT)`, and the numbers
`(j - 1/2)` with `j ≥ 1` are `j + 1/2` with `j ≥ 0`. -/
theorem string :
    -- a trace class operator
    ((∀ f : E, T f =ᵐ[unit] fun s => ∫ t in Icc (0 : ℝ) 1, ((min s t : ℝ) : ℂ) * f t) ∧
      (∀ f : E, V f =ᵐ[unit] fun s => ∫ t in (0 : ℝ)..s, f t) ∧
      (∀ f : E, V⋆ f =ᵐ[unit] fun u => ∫ t in u..1, f t) ∧
      IsHS V ∧ T = V * V⋆ ∧ T⋆ = T ∧ TraceClass T) ∧
    -- the kernel
    (∀ f : E, T f = 0 → f = 0) ∧
    -- the eigenvalues and the eigenvectors
    ((∀ μ : ℂ, Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ ↔
        ∃ j : ℕ, μ = ((1 / (((j : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) : ℝ) : ℂ)) ∧
      (∀ j : ℕ, Module.finrank ℂ (Module.End.eigenspace (T : E →ₗ[ℂ] E)
        ((1 / (((j : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) : ℝ) : ℂ)) = 1) ∧
      ∃ e : HilbertBasis ℕ ℂ E, ∀ j : ℕ,
        (e j =ᵐ[unit] fun s : ℝ => ((√2 * Real.sin (((j : ℝ) + 1 / 2) * Real.pi * s) : ℝ) : ℂ)) ∧
        T (e j) = ((1 / (((j : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2) : ℝ) : ℂ) • e j) ∧
    -- the determinant
    ((∀ z : ℂ,
        HasProd (fun j : ℕ => 1 + z / (((j : ℂ) + 1 / 2) ^ 2 * (Real.pi : ℂ) ^ 2)) (det (z • T)) ∧
        HasSum (fun k : ℕ => z ^ k / ((2 * k).factorial : ℂ)) (det (z • T))) ∧
      ∀ x : ℝ, 0 < x → det ((x : ℂ) • T) = (Real.cosh √x : ℝ)) ∧
    -- the trace
    (trace T = 1 / 2 ∧ HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1 / 2) ^ 2 * Real.pi ^ 2)) (1 / 2) ∧
      ∫ s in Icc (0 : ℝ) 1, min s s = 1 / 2) := by
  refine ⟨⟨T_apply, V_apply, Vadj_apply, v.isHS, T_eq, T_selfAdjoint, T_traceClass⟩,
    fun f => T_injective, ⟨eigenvalues, eigenspace_dim, basis, fun j => ⟨?_, T_basis j⟩⟩,
    ⟨fun z => ⟨?_, ?_⟩, fun x hx => ?_⟩, trace_eq_half, ?_, diagonal⟩
  · rw [basis_apply]
    filter_upwards [Lp.coeFn_smul ((√2 : ℝ) : ℂ) (sinE (om j)), sinE_ae (om j)] with s h1 h2
    rw [vec, h1, Pi.smul_apply, h2, smul_eq_mul, ← Complex.ofReal_mul, om]
  · refine ((Function.product basis T_traceClass T_basis).2 z).congr_fun fun j => ?_
    rw [ev]; push_cast; ring
  · have h := S_hasSum z
    rw [← det_eq] at h
    exact h
  · have h := S_cosh √x
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le, ← det_eq] at h
    exact h
  · have h := trace_sum_ev
    rw [trace_eq_half] at h
    exact Complex.hasSum_ofReal.mp (by simpa [ev] using h)

end Arche.Lessons.FredholmDeterminant.String
