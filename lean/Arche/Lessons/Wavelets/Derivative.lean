import Arche.Lessons.Transform.Plancherel
import Arche.Lessons.Transform.Integrable

open MeasureTheory Filter Real Set
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.Derivative

noncomputable section
open Complex (I)

abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The transform on `L²(ℝ)`: the unique continuous extension from the Schwartz functions
that `Transform/Plancherel.lean` constructs. -/
def F : L2 →L[ℂ] L2 := Transform.Plancherel.extension.choose

/-- The transform of a square integrable function, as a function. -/
@[irreducible] def hat {f : ℝ → ℂ} (hf : MemLp f 2 volume) : ℝ → ℂ := F (hf.toLp f)

lemma hat_def {f : ℝ → ℂ} (hf : MemLp f 2 volume) : hat hf = ⇑(F (hf.toLp f)) := by unfold hat; rfl

lemma hat_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (hat hf) 2 := by
  rw [hat_def]; exact Lp.memLp _

lemma F_schwartz (g : 𝓢(ℝ, ℂ)) : F (g.toLp 2 volume) = (𝓕 g).toLp 2 volume :=
  Transform.Plancherel.extension.choose_spec.1 g

lemma F_bij : Function.Bijective F := Transform.Plancherel.extension.choose_spec.2.2.1

lemma F_norm (u : L2) : ‖F u‖ = ‖u‖ := Transform.Plancherel.extension.choose_spec.2.2.2.1 u

lemma F_int {f : ℝ → ℂ} (hi : Integrable f) (h : MemLp f 2 volume) :
    ⇑(F (h.toLp f)) =ᵐ[volume] 𝓕 f :=
  Transform.Plancherel.extension.choose_spec.2.2.2.2 f hi h

lemma F_inner (u v : L2) : inner ℂ (F u) (F v) = inner ℂ u v :=
  LinearIsometry.inner_map_map (⟨F.toLinearMap, F_norm⟩ : L2 →ₗᵢ[ℂ] L2) u v

lemma schwartz_dense : DenseRange (fun g : 𝓢(ℝ, ℂ) => g.toLp 2 (volume : Measure ℝ)) :=
  Transform.Plancherel.denseSmooth

lemma sq_norm (u : L2) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow]
  have h := (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

lemma sq_norm_toLp {f : ℝ → ℂ} (h : MemLp f 2 volume) : ‖h.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [sq_norm]
  exact integral_congr_ae (by filter_upwards [h.coeFn_toLp] with x hx; rw [hx])

/-- The square of the transform is the reflection. -/
lemma F_F (u : L2) : ⇑(F (F u)) =ᵐ[volume] fun x => u (-x) := by
  let hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  let R : L2 →ₗᵢ[ℂ] L2 := Lp.compMeasurePreservingₗᵢ ℂ _ hm
  have e : (fun u => F (F u)) = R := by
    apply schwartz_dense.equalizer (F.continuous.comp F.continuous) R.continuous
    funext g
    simp only [Function.comp_apply, F_schwartz]
    apply Lp.ext
    have hr : ⇑(R (g.toLp 2 volume)) =ᵐ[volume] ⇑(g.toLp 2 volume) ∘ Neg.neg :=
      Lp.coeFn_compMeasurePreserving _ hm
    filter_upwards [(𝓕 (𝓕 g)).coeFn_toLp (p := 2) (by norm_num) volume, hr,
      hm.quasiMeasurePreserving.ae (g.coeFn_toLp (p := 2) (by norm_num) volume)] with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3]
    have h : (𝓕⁻ (𝓕 g)) (-x) = g (-x) :=
      congrArg (fun q : 𝓢(ℝ, ℂ) => q (-x)) (FourierTransform.fourierInv_fourier_eq g)
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at h
    exact h
  rw [show F (F u) = R u from congrFun e u]
  exact Lp.coeFn_compMeasurePreserving _ hm

/-- The integral of `(x-b)²|φ|²` is finite if and only if `(x-b)φ` is square integrable. -/
lemma memLp_mul_iff {φ : ℝ → ℂ} (h : AEStronglyMeasurable φ) (b : ℝ) :
    MemLp (fun x : ℝ => ((x - b : ℝ) : ℂ) * φ x) 2 ↔
      (∫⁻ x, ENNReal.ofReal ((x-b)^2 * ‖φ x‖^2)) < ⊤ := by
  have m : AEStronglyMeasurable (fun x : ℝ => ((x - b : ℝ) : ℂ) * φ x) :=
    (show Continuous fun x : ℝ => ((x - b : ℝ) : ℂ) by fun_prop).aestronglyMeasurable.mul h
  rw [memLp_two_iff_integrable_sq_norm m, Integrable, hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => by positivity)]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact ⟨fun h => h.2, fun h' => ⟨by
    refine (m.norm.pow 2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.pow_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], h'⟩⟩

/-- Step 1, the inequality of Cauchy and Schwarz: the transform is integrable. -/
lemma integrable_of_moment {φ : ℝ → ℂ} (h : MemLp φ 2 volume)
    (hx : MemLp (fun x : ℝ => (x : ℂ) * φ x) 2) : Integrable φ := by
  let w : ℝ → ℝ := fun x => √(1 + x^2)
  have wp (x : ℝ) : 0 < w x := Real.sqrt_pos.mpr (by positivity)
  have wc : Continuous w := by unfold w; fun_prop
  have h1 : MemLp (fun x => ((w x : ℝ) : ℂ) * φ x) 2 := by
    refine (h.norm.add hx.norm).mono'
      ((Complex.continuous_ofReal.comp wc).aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wp x)]
    have : w x ≤ 1 + |x| := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg x, sq_abs x]
    nlinarith [norm_nonneg (φ x)]
  have h2 : MemLp (fun x => (((w x)⁻¹ : ℝ) : ℂ)) 2 := by
    have c : Continuous fun x => (((w x)⁻¹ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (wc.inv₀ fun x => (wp x).ne')
    rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
    refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, w]
    rw [Real.sq_sqrt (by positivity)]
  refine (h2.integrable_mul h1).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (wp x).ne', Complex.ofReal_one, one_mul]

/-- The conjugate of the transform of an interval. -/
lemma wave_integral (x y ξ : ℝ) (h : ξ ≠ 0) :
    (∫ t in x..y, Complex.exp (2 * π * I * ξ * t)) * (2 * π * I * ξ) =
      Complex.exp (2 * π * I * y * ξ) - Complex.exp (2 * π * I * x * ξ) := by
  have c : (2 * π * I * ξ : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
  rw [integral_exp_mul_complex c, div_mul_cancel₀ _ c]
  ring_nf

/-- The integral of a wave times an integrable function: the inverse transform. -/
def back (φ : ℝ → ℂ) (x : ℝ) : ℂ := 𝓕 φ (-x)

lemma back_eq (φ : ℝ → ℂ) (x : ℝ) :
    back φ x = ∫ ξ, φ ξ * Complex.exp (2 * π * I * x * ξ) := by
  simp only [back, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  congr 1; funext ξ; rw [mul_comm]; push_cast; ring_nf

/-- Step 1, the last claim: `f₀ = f` almost everywhere. -/
lemma back_ae {f : ℝ → ℂ} (hf : MemLp f 2 volume) (p1 : Integrable (hat hf)) :
    back (hat hf) =ᵐ[volume] f := by
  have p2 : MemLp (hat hf) 2 := hat_memLp hf
  have h1 := F_int p1 p2
  rw [show p2.toLp (hat hf) = F (hf.toLp f) by
    simp only [hat_def]; exact Lp.toLp_coeFn _ _] at h1
  have h2 := (h1.symm.trans (F_F (hf.toLp f)))
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hm.ae h2, hf.coeFn_toLp] with x hx hy
  rw [back, hx, neg_neg, hy]

/-- The function that is one on an interval. -/
def box (x y : ℝ) : ℝ → ℂ := (Ioc x y).indicator fun _ => 1

lemma box2 (x y : ℝ) : MemLp (box x y) 2 :=
  memLp_indicator_const (μ := volume) 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr (by simp))

lemma box1 (x y : ℝ) : Integrable (box x y) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (by simp)

lemma box_hat {x y : ℝ} (hxy : x ≤ y) (ξ : ℝ) :
    conj (𝓕 (box x y) ξ) = ∫ t in x..y, Complex.exp (2 * π * I * ξ * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
    intervalIntegral.integral_of_le hxy, ← integral_indicator measurableSet_Ioc]
  congr 1; funext t
  by_cases ht : t ∈ Ioc x y
  · simp only [box, indicator_of_mem ht, smul_eq_mul, mul_one, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · simp [box, ht]

lemma box_inner {x y : ℝ} (hxy : x ≤ y) (k : L2) :
    inner ℂ ((box2 x y).toLp _) k = ∫ t in x..y, k t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hxy, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(box2 x y).coeFn_toLp] with t ht
  rw [ht, RCLike.inner_apply]
  by_cases h : t ∈ Ioc x y <;> simp [box, h]

lemma wave_unit (z ξ : ℝ) : ‖Complex.exp (2 * π * I * z * ξ)‖ = 1 := by
  rw [show (2 * π * I * z * ξ : ℂ) = ((2 * π * z * ξ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Step 2: transform the interval. -/
lemma increments {φ : ℝ → ℂ} (p1 : Integrable φ)
    (q2 : MemLp (fun ξ : ℝ => (2 * π * I * ξ : ℂ) * φ ξ) 2) {k : L2} (hk : F k = q2.toLp _)
    {x y : ℝ} (hxy : x ≤ y) : back φ y - back φ x = ∫ t in x..y, k t := by
  have J (z : ℝ) : Integrable fun ξ : ℝ => φ ξ * Complex.exp (2 * π * I * z * ξ) := by
    refine p1.norm.mono' (p1.aestronglyMeasurable.mul (by fun_prop))
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, wave_unit, mul_one]
  rw [back_eq, back_eq, ← integral_sub (J y) (J x), ← box_inner hxy, ← F_inner, hk, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F_int (box1 x y) (box2 x y), q2.coeFn_toLp, Measure.ae_ne volume (0:ℝ)]
    with ξ h1 h2 h3
  rw [h1, h2, RCLike.inner_apply, box_hat hxy, ← mul_sub, ← wave_integral x y ξ h3]
  ring

/-- ana.wavelets.derivative.proof. The two steps of the text: the integrable transform gives the
continuous representative, and the function with the transform `2πiξ f̂(ξ)` is integrated over an
interval by Plancherel's theorem. -/
theorem derivative (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    (hx : (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ^2 * ‖hat hf ξ‖^2)) < ⊤) :
    ∃ f₀ k : ℝ → ℂ, Continuous f₀ ∧ f₀ =ᵐ[volume] f ∧ MemLp k 2 ∧
      (∀ x y, x ≤ y → f₀ y - f₀ x = ∫ t in x..y, k t) ∧
      (∫ t, ‖k t‖^2 = 4 * π^2 * ∫ ξ : ℝ, ξ^2 * ‖hat hf ξ‖^2) ∧
      Tendsto f₀ (cocompact ℝ) (𝓝 0) := by
  have p2 : MemLp (hat hf) 2 := hat_memLp hf
  generalize hφ : hat hf = φ at *
  have m2 : MemLp (fun x : ℝ => (x : ℂ) * φ x) 2 := by
    simpa using (memLp_mul_iff p2.aestronglyMeasurable 0).mpr (by simpa using hx)
  have p1 : Integrable φ := integrable_of_moment p2 m2
  obtain ⟨cont, lim⟩ := Transform.Integrable.decay p1
  have q2 : MemLp (fun ξ : ℝ => (2 * π * I * ξ : ℂ) * φ ξ) 2 := by
    simpa only [mul_assoc] using m2.const_mul (2 * π * I)
  obtain ⟨k, hk⟩ := F_bij.2 (q2.toLp _)
  refine ⟨back φ, k, cont.comp continuous_neg, ?_, Lp.memLp k,
    fun x y => increments p1 q2 hk, ?_, ?_⟩
  · subst hφ
    exact back_ae hf p1
  · rw [← sq_norm, ← F_norm, hk, sq_norm_toLp, ← integral_const_mul]
    congr 1; funext ξ
    simp only [norm_mul, mul_pow, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, sq_abs,
      Complex.norm_ofNat]
    ring
  · exact lim.comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact

/-! ### Integration by parts for integrals of integrable functions, used by later proofs -/

lemma ii {k : ℝ → ℂ} (hk : LocallyIntegrable k) (a b : ℝ) : IntervalIntegrable k volume a b :=
  intervalIntegrable_iff.mpr ((hk.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma ac_integral {k : ℝ → ℂ} (hk : LocallyIntegrable k) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in a..x, k v) a b := by
  have hr (c d : ℝ) : IntervalIntegrable (fun x => (k x).re) volume c d :=
    ⟨(ii hk c d).1.re, (ii hk c d).2.re⟩
  have hi (c d : ℝ) : IntervalIntegrable (fun x => (k x).im) volume c d :=
    ⟨(ii hk c d).1.im, (ii hk c d).2.im⟩
  have l : LipschitzWith 1 (Complex.ofReal) := Complex.isometry_ofReal.lipschitzWith
  have r := l.comp_absolutelyContinuousOnInterval
    ((hr a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have i := l.comp_absolutelyContinuousOnInterval
    ((hi a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have e (x : ℝ) : (∫ v in a..x, k v) =
      ((∫ v in a..x, (k v).re : ℝ) : ℂ) + I * ((∫ v in a..x, (k v).im : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [show (∫ v in a..x, k v).re = ∫ v in a..x, (k v).re from
        (Complex.reCLM.intervalIntegral_comp_comm (ii hk a x)).symm]
      simp
    · rw [show (∫ v in a..x, k v).im = ∫ v in a..x, (k v).im from
        (Complex.imCLM.intervalIntegral_comp_comm (ii hk a x)).symm]
      simp
  rw [funext e]
  exact r.add (i.const_smul I)

/-- `u` is an integral of the locally integrable function `u'`. -/
def Primitive (u u' : ℝ → ℂ) : Prop :=
  LocallyIntegrable u' ∧ ∀ x y, x ≤ y → u y - u x = ∫ t in x..y, u' t

lemma Primitive.eq {u u' : ℝ → ℂ} (h : Primitive u u') (a x : ℝ) :
    u x = u a + ∫ t in a..x, u' t := by
  rcases le_total a x with l | l
  · rw [← h.2 a x l]; ring
  · rw [intervalIntegral.integral_symm, ← h.2 x a l]; ring

lemma Primitive.ac {u u' : ℝ → ℂ} (h : Primitive u u') (a b : ℝ) :
    AbsolutelyContinuousOnInterval u a b := by
  rw [show u = (fun _ => u a) + fun x => ∫ t in a..x, u' t from funext (h.eq a)]
  exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add (ac_integral h.1 a b)

lemma Primitive.continuous {u u' : ℝ → ℂ} (h : Primitive u u') : Continuous u := by
  rw [show u = fun x => u 0 + ∫ t in (0:ℝ)..x, u' t from funext (h.eq 0)]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun c d => ii h.1 c d) 0)

lemma Primitive.deriv {u u' : ℝ → ℂ} (h : Primitive u u') : ∀ᵐ x, HasDerivAt u (u' x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral h.1] with x hx
  rw [show u = fun x => u 0 + ∫ t in (0:ℝ)..x, u' t from funext (h.eq 0)]
  exact (hx 0).const_add _

lemma Primitive.star {u u' : ℝ → ℂ} (h : Primitive u u') :
    Primitive (fun x => conj (u x)) (fun x => conj (u' x)) := by
  refine ⟨fun x => ?_, fun x y l => ?_⟩
  · obtain ⟨s, hs, i⟩ := h.1 x
    exact ⟨s, hs, Complex.conjCLE.toContinuousLinearMap.integrable_comp i⟩
  · rw [← map_sub, h.2 x y l, intervalIntegral.integral_of_le l, intervalIntegral.integral_of_le l,
      integral_conj]

lemma primitive_of_deriv {u u' : ℝ → ℂ} (h : ∀ x, HasDerivAt u (u' x) x) (c : Continuous u') :
    Primitive u u' :=
  ⟨c.locallyIntegrable, fun x y _ => (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (c.intervalIntegrable x y)).symm⟩

/-- The product of two integrals is an integral: integration by parts. -/
lemma Primitive.mul {u u' v v' : ℝ → ℂ} (hu : Primitive u u') (hv : Primitive v v') :
    Primitive (fun x => u x * v x) (fun x => u' x * v x + u x * v' x) := by
  have li : LocallyIntegrable (fun x => u' x * v x + u x * v' x) := by
    refine LocallyIntegrable.add ?_ ?_
    · have := hu.1.continuous_mul hv.continuous
      simpa only [mul_comm] using this
    · exact hv.1.continuous_mul hu.continuous
  refine ⟨li, fun a b l => ?_⟩
  have ac := ((hu.ac a b).smul (hv.ac a b)).sub (ac_integral li a b)
  obtain ⟨C, hC⟩ := ac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hu.deriv, hv.deriv, LocallyIntegrable.ae_hasDerivAt_integral li] with x h1 h2 h3 _
    convert (h1.mul h2).sub (h3 a) using 1
    ring)
  have h1 := hC a left_mem_uIcc
  have h2 := hC b right_mem_uIcc
  simp only [Pi.sub_apply, smul_eq_mul, Pi.mul_apply, intervalIntegral.integral_same,
    sub_zero] at h1 h2
  change u b * v b - u a * v a = _
  rw [h1, ← h2]; ring

end
end Arche.Lessons.Wavelets.Derivative
