import Arche.Lessons.FourierSeries.Fejer
import Arche.Lessons.Wavelets.Zak

/-! Step 1 of `ana.wavelets.zak-frames.proof`: an integrable function on the square whose
coefficients vanish is zero, and the waves `E_{m,n}` are an orthonormal basis of `L²(Q)`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate ENNReal

namespace Arche.Lessons.Wavelets.ZakWaves

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.Zak
open Arche.Lessons.FourierSeries (Bessel.F Bessel.T Bessel.e Bessel.poly)

lemma e_coe (n : ℤ) (x : ℝ) : Bessel.e n (x : Bessel.T) = w n x := by
  rw [Bessel.e, AddCircle.fourier_coe_apply, w]; simp

/-- Dominated convergence for a factor of an integrable function. -/
lemma limit_zero {H : ℝ × ℝ → ℂ} (hH : Integrable H Q) {p : ℕ → ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℂ}
    (K : ℝ) (m : ∀ n, AEStronglyMeasurable (p n) Q) (b : ∀ᶠ n in atTop, ∀ r, ‖p n r‖ ≤ K)
    (l : ∀ r, Tendsto (fun n => p n r) atTop (𝓝 (q r))) (z : ∀ n, ∫ r, H r * p n r ∂Q = 0) :
    ∫ r, H r * q r ∂Q = 0 := by
  have t : Tendsto (fun n => ∫ r, H r * p n r ∂Q) atTop (𝓝 (∫ r, H r * q r ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖H r‖ * K)
      (Eventually.of_forall fun n => hH.aestronglyMeasurable.mul (m n)) ?_ (hH.norm.mul_const K)
      (Eventually.of_forall fun r => (l r).const_mul _)
    filter_upwards [b] with n hn
    refine Eventually.of_forall fun r => ?_
    rw [norm_mul]; gcongr; exact hn r
  simp only [z] at t
  exact tendsto_nhds_unique t tendsto_const_nhds |>.symm ▸ rfl

lemma coe_cont (f : Bessel.F) : Continuous fun x : ℝ => f (x : Bessel.T) :=
  f.continuous.comp (AddCircle.continuous_mk' 1)

/-- Finite sums of waves, then by the theorem of Fejér all continuous functions, in one variable. -/
lemma fejer_step {H : ℝ × ℝ → ℂ} (hH : Integrable H Q) (u : ℝ × ℝ → ℝ) (hu : Continuous u)
    (c : ℝ × ℝ → ℂ) (hc : Continuous c) {K : ℝ} (bc : ∀ r, ‖c r‖ ≤ K)
    (z : ∀ n : ℤ, ∫ r, H r * (Bessel.e n (u r : Bessel.T) * c r) ∂Q = 0) (f : Bessel.F) :
    ∫ r, H r * (f (u r : Bessel.T) * c r) ∂Q = 0 := by
  have fj := FourierSeries.Fejer.fejer f
  have ct (g : Bessel.F) : Continuous fun r => g (u r : Bessel.T) * c r :=
    ((coe_cont g).comp hu).mul hc
  refine limit_zero hH (p := fun N r => FourierSeries.Fejer.sigma f N (u r : Bessel.T) * c r)
    ((‖f‖ + 1) * K) (fun n => (ct _).aestronglyMeasurable) ?_ (fun r => ?_) fun N => ?_
  · filter_upwards [fj.norm.eventually_lt_const (lt_add_one ‖f‖)] with n hn r
    rw [norm_mul]
    exact mul_le_mul ((ContinuousMap.norm_coe_le_norm _ _).trans hn.le) (bc r) (norm_nonneg _)
      (by positivity)
  · have := (ContinuousMap.tendsto_iff_tendstoUniformly.mp fj).tendsto_at (u r : Bessel.T)
    exact this.mul_const _
  · have i (n : ℤ) : Integrable (fun r => H r * (Bessel.e n (u r : Bessel.T) * c r)) Q :=
      hH.mul_bdd (c := ‖Bessel.e n‖ * K) (ct _).aestronglyMeasurable (Eventually.of_forall fun r => by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (bc r) (norm_nonneg _) (norm_nonneg _))
    have e (r : ℝ × ℝ) : H r * (FourierSeries.Fejer.sigma f N (u r : Bessel.T) * c r) =
        ∑ n ∈ FourierSeries.Fejer.band N, (FourierSeries.Fejer.w N n * AddCircle.fourierCoeff f n) *
          (H r * (Bessel.e n (u r : Bessel.T) * c r)) := by
      simp only [FourierSeries.Fejer.sigma, Bessel.poly, sum_apply,
        smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun n _ => (i n).const_mul _]
    simp only [integral_const_mul, z, mul_zero, Finset.sum_const_zero]

/-- The interval `(0,a) ∩ (0,1)` on the circle. -/
def arc (a : ℝ) : Set Bessel.T := (fun x : ℝ => (x : Bessel.T)) '' (Ioo 0 1 ∩ Iio a)

lemma arc_open (a : ℝ) : IsOpen (arc a) :=
  QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo.inter isOpen_Iio)

lemma mem_arc {a x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : (x : Bessel.T) ∈ arc a ↔ x < a := by
  constructor
  · rintro ⟨y, ⟨hy, ha⟩, e⟩
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      ⟨hy.1.le, by simpa using hy.2⟩ ⟨hx.1.le, by simpa using hx.2⟩).mp e
    rw [← h]; exact ha
  · exact fun h => ⟨x, ⟨hx, h⟩, rfl⟩

lemma arc_ne (a : ℝ) : (arc a)ᶜ.Nonempty := by
  refine ⟨((0:ℝ) : Bessel.T), ?_⟩
  rintro ⟨y, ⟨hy, ha⟩, e⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      ⟨hy.1.le, by simpa using hy.2⟩ ⟨le_rfl, by simp⟩).mp e
  exact hy.1.ne' h

/-- Continuous functions with values in `[0,1]` that tend to the function which is one on the
interval and zero elsewhere. -/
def tent (a : ℝ) (n : ℕ) : Bessel.F :=
  ⟨fun t => ((min 1 (n * Metric.infDist t (arc a)ᶜ) : ℝ) : ℂ), by fun_prop⟩

lemma tent_le (a : ℝ) (n : ℕ) (t : Bessel.T) : ‖tent a n t‖ ≤ 1 := by
  have h : 0 ≤ min 1 (n * Metric.infDist t (arc a)ᶜ) :=
    le_min zero_le_one (mul_nonneg n.cast_nonneg Metric.infDist_nonneg)
  simp only [tent, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg h]
  exact min_le_left _ _

lemma tent_lim (a : ℝ) (t : Bessel.T) :
    Tendsto (fun n => tent a n t) atTop (𝓝 ((arc a).indicator (fun _ => (1:ℂ)) t)) := by
  by_cases h : t ∈ arc a
  · rw [indicator_of_mem h]
    have p : 0 < Metric.infDist t (arc a)ᶜ :=
      ((arc_open a).isClosed_compl.notMem_iff_infDist_pos (arc_ne a)).mp (by simpa using h)
    refine tendsto_const_nhds.congr' ?_
    have g := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const p
    filter_upwards [g.eventually_ge_atTop 1] with n hn
    simp [tent, min_eq_left hn]
  · rw [indicator_of_notMem h]
    refine tendsto_const_nhds.congr fun n => ?_
    have z : Metric.infDist t (arc a)ᶜ = 0 := Metric.infDist_zero_of_mem h
    simp [tent, z]

lemma ae_Ioo : ∀ᵐ r ∂Q, r.1 ∈ Ioo (0:ℝ) 1 ∧ r.2 ∈ Ioo (0:ℝ) 1 := by
  have h : J = volume.restrict (Ioo 0 1) := (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rw [Q_prod, h, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- The integral over each rectangle is zero. -/
lemma rectangle {H : ℝ × ℝ → ℂ} (hH : Integrable H Q)
    (z : ∀ f g : Bessel.F, ∫ r, H r * (f (r.1 : Bessel.T) * g (r.2 : Bessel.T)) ∂Q = 0) (a b : ℝ) :
    ∫ r in Iio a ×ˢ Iio b, H r ∂Q = 0 := by
  have h := limit_zero hH (p := fun n r => tent a n (r.1 : Bessel.T) * tent b n (r.2 : Bessel.T)) 1
    (fun n => (((coe_cont _).comp continuous_fst).mul
      ((coe_cont _).comp continuous_snd)).aestronglyMeasurable)
    (Eventually.of_forall fun n r => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (tent_le _ _ _)).trans (tent_le _ _ _))
    (fun r => (tent_lim a _).mul (tent_lim b _)) (fun n => z _ _)
  rw [← integral_indicator (measurableSet_Iio.prod measurableSet_Iio), ← h]
  apply integral_congr_ae
  filter_upwards [ae_Ioo] with r hr
  by_cases h1 : r.1 < a <;> by_cases h2 : r.2 < b <;>
    simp [indicator, mem_arc hr.1, mem_arc hr.2, h1, h2]

/-- The measures with the densities `max(h,0)` and `max(-h,0)` agree on rectangles. -/
lemma real_zero {h : ℝ × ℝ → ℝ} (hh : Integrable h Q) (t : ∫ r, h r ∂Q = 0)
    (z : ∀ a b : ℝ, ∫ r in Iio a ×ˢ Iio b, h r ∂Q = 0) : h =ᵐ[Q] 0 := by
  have f1 : ∫⁻ r, ENNReal.ofReal (h r) ∂Q ≠ ⊤ := hh.lintegral_lt_top.ne
  have f2 : ∫⁻ r, ENNReal.ofReal (-h r) ∂Q ≠ ⊤ := hh.neg.lintegral_lt_top.ne
  have key {s : Set (ℝ × ℝ)} (hs : ∫ r in s, h r ∂Q = 0) :
      ∫⁻ r in s, ENNReal.ofReal (h r) ∂Q = ∫⁻ r in s, ENNReal.ofReal (-h r) ∂Q := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh.integrableOn, sub_eq_zero] at hs
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top f1 (setLIntegral_le_lintegral _ _))
      (ne_top_of_le_ne_top f2 (setLIntegral_le_lintegral _ _))).mp hs
  have span : IsCountablySpanning (range (Iio : ℝ → Set ℝ)) :=
    ⟨fun n => Iio (n:ℝ), fun n => ⟨_, rfl⟩, by
      rw [eq_univ_iff_forall]; intro x
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hn⟩⟩
  have gen : MeasurableSpace.generateFrom (range (Iio : ℝ → Set ℝ)) = borel ℝ :=
    (borel_eq_generateFrom_Iio ℝ).symm
  have gen : MeasurableSpace.generateFrom (range (Iio : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) := gen.trans BorelSpace.measurable_eq.symm
  have : IsFiniteMeasure (Q.withDensity fun r => ENNReal.ofReal (h r)) := isFiniteMeasure_withDensity f1
  have eq : (Q.withDensity fun r => ENNReal.ofReal (h r)) =
      Q.withDensity fun r => ENNReal.ofReal (-h r) := by
    refine ext_of_generate_finite _ (generateFrom_eq_prod gen gen span span).symm
      (isPiSystem_Iio.prod isPiSystem_Iio) ?_ ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have m : MeasurableSet (Iio a ×ˢ Iio b) := measurableSet_Iio.prod measurableSet_Iio
      rw [withDensity_apply _ m, withDensity_apply _ m]
      exact key (z a b)
    · rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
      exact key (by rw [setIntegral_univ]; exact t)
  have ae := (withDensity_eq_iff hh.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hh.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal f1).mp eq
  filter_upwards [ae] with r hr
  simp only [Pi.neg_apply] at hr
  rcases le_total 0 (h r) with p | p
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -h r ≤ 0), ENNReal.ofReal_eq_zero] at hr
    exact le_antisymm hr p
  · rw [ENNReal.ofReal_of_nonpos p, eq_comm, ENNReal.ofReal_eq_zero] at hr
    exact le_antisymm p (by simpa using hr)

/-- Step 1, the first claim. -/
theorem vanish {H : ℝ × ℝ → ℂ} (hH : Integrable H Q)
    (h : ∀ q : ℤ × ℤ, ∫ r, H r * conj (E q r) ∂Q = 0) : H =ᵐ[Q] 0 := by
  have z1 (m : ℤ) (f : Bessel.F) :
      ∫ r, H r * (f (r.1 : Bessel.T) * w m r.2) ∂Q = 0 := by
    refine fejer_step hH Prod.fst continuous_fst (fun r => w m r.2)
      ((w_cont m).comp continuous_snd) (K := 1) (fun r => (w_norm _ _).le) (fun n => ?_) f
    rw [← h (-n, m)]
    congr 1; funext r
    rw [e_coe, E_eq, map_mul, w_conj, w_conj, neg_neg, neg_neg]
  have z2 (f g : Bessel.F) : ∫ r, H r * (f (r.1 : Bessel.T) * g (r.2 : Bessel.T)) ∂Q = 0 := by
    have := fejer_step hH Prod.snd continuous_snd (fun r => f (r.1 : Bessel.T))
      ((coe_cont f).comp continuous_fst) (K := ‖f‖) (fun r => ContinuousMap.norm_coe_le_norm _ _)
      (fun n => by simp only [e_coe]; simpa only [mul_comm] using z1 n f) g
    simpa only [mul_comm] using this
  have t : ∫ r, H r ∂Q = 0 := by simpa using z2 1 1
  have re := real_zero hH.re (by rw [integral_re hH, t]; simp)
    fun a b => by rw [integral_re hH.integrableOn, rectangle hH z2]; simp
  have im := real_zero hH.im (by rw [integral_im hH, t]; simp)
    fun a b => by rw [integral_im hH.integrableOn, rectangle hH z2]; simp
  filter_upwards [re, im] with r h1 h2
  exact Complex.ext h1 h2

lemma E_norm (q : ℤ × ℤ) (r : ℝ × ℝ) : ‖E q r‖ = 1 := by rw [E_eq, norm_mul, w_norm, w_norm, one_mul]

lemma E_mem (q : ℤ × ℤ) : MemLp (E q) 2 Q :=
  MemLp.of_bound (E_cont q).aestronglyMeasurable 1 (Eventually.of_forall fun r => (E_norm q r).le)

lemma E_orth (q q' : ℤ × ℤ) : (∫ r, E q r * conj (E q' r) ∂Q) = if q = q' then 1 else 0 := by
  have e (r : ℝ × ℝ) : E q r * conj (E q' r) = w (q.1 - q'.1) r.1 * w (-(q.2 - q'.2)) r.2 := by
    rw [E_eq, E_eq, map_mul, w_conj, w_conj, sub_eq_add_neg, w_add,
      show -(q.2 - q'.2) = -q.2 + - -q'.2 by ring, w_add]; ring
  simp only [e]
  rw [Q_prod, integral_prod_mul (w (q.1 - q'.1)) (w (-(q.2 - q'.2))), w_integral, w_integral]
  by_cases h1 : q.1 = q'.1 <;> by_cases h2 : q.2 = q'.2 <;>
    simp [Prod.ext_iff, h1, h2, sub_eq_zero, eq_comm]

/-- Step 1, the second claim: the waves are an orthonormal basis of `L²(Q)`. -/
def waveBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 Q) :=
  HilbertBasis.mk (v := fun q => (E_mem q).toLp _) (by
    rw [orthonormal_iff_ite]
    intro q q'
    rw [L2.inner_def]
    refine Eq.trans ?_ ((E_orth q' q).trans (by simp only [eq_comm]))
    apply integral_congr_ae
    filter_upwards [(E_mem q).coeFn_toLp, (E_mem q').coeFn_toLp] with r h1 h2
    rw [h1, h2, RCLike.inner_apply]) (by
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    have h := vanish ((Lp.memLp u).integrable (by norm_num)) fun q => by
      have p : inner ℂ ((E_mem q).toLp _) u = 0 :=
        (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨q, rfl⟩)
      rw [L2.inner_def] at p
      rw [← p]
      apply integral_congr_ae
      filter_upwards [(E_mem q).coeFn_toLp] with r h1
      rw [h1, RCLike.inner_apply]
    exact Lp.ext (h.trans (Lp.coeFn_zero ℂ 2 Q).symm))

lemma waveBasis_ae (q : ℤ × ℤ) : ⇑(waveBasis q) =ᵐ[Q] E q := by
  rw [waveBasis, HilbertBasis.coe_mk]; exact (E_mem q).coeFn_toLp

end
end Arche.Lessons.Wavelets.ZakWaves
