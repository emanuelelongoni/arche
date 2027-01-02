import Mathlib

namespace Arche.Lessons.Astra.AnaFourierContraction1.Moments

open Set Filter MeasureTheory Complex
open scoped Topology ENNReal ComplexConjugate

noncomputable section

local notation "τ" => (2 * Real.pi)
abbrev Angles := AddCircle τ
local instance : Fact (0 < τ) := ⟨by positivity⟩

def param : Angles ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity)

lemma param_coe (t : ℝ) : param t = Circle.exp t := by
  rw [param, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_self (by positivity : τ ≠ 0), one_mul]

def wave (k : ℤ) : C(Circle, ℂ) :=
  (AddCircle.fourier (T := τ) k).comp param.symm.toContinuousMap

lemma wave_param (k : ℤ) (t : Angles) :
    wave k (param t) = AddCircle.fourier k t := by simp [wave]

lemma wave_nat (k : ℕ) (z : Circle) : wave k z = (z : ℂ) ^ k := by
  obtain ⟨t, rfl⟩ := param.surjective z
  rw [wave_param, AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul,
    Circle.coe_pow, param, AddCircle.homeomorphCircle_apply]

lemma wave_neg (k : ℤ) (z : Circle) : wave (-k) z = conj (wave k z) := by
  obtain ⟨t, rfl⟩ := param.surjective z
  rw [wave_param, wave_param, AddCircle.fourier_neg]

def moment (μ : ProbabilityMeasure Circle) (k : ℕ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ k ∂(μ : Measure Circle)

def average (μ : ProbabilityMeasure Circle) (f : C(Circle, ℂ)) : ℂ :=
  ∫ z, f z ∂(μ : Measure Circle)

lemma int (μ : ProbabilityMeasure Circle) (f : C(Circle, ℂ)) :
    Integrable f (μ : Measure Circle) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma average_add (μ : ProbabilityMeasure Circle) (f g : C(Circle, ℂ)) :
    average μ (f + g) = average μ f + average μ g :=
  integral_add (int μ f) (int μ g)

lemma average_smul (μ : ProbabilityMeasure Circle) (c : ℂ) (f : C(Circle, ℂ)) :
    average μ (c • f) = c • average μ f :=
  integral_smul c f

lemma average_zero (μ : ProbabilityMeasure Circle) : average μ 0 = 0 := by
  simp [average]

lemma average_dist (μ : ProbabilityMeasure Circle) (f g : C(Circle, ℂ)) :
    dist (average μ f) (average μ g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, average, average, ← integral_sub (int μ f) (int μ g)]
  refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖) ?_).trans_eq ?_
  · exact ae_of_all _ fun z => ContinuousMap.norm_coe_le_norm (f - g) z
  · simp [Measure.real_def]

lemma nearWaves (f : C(Circle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℂ (range wave), dist f g < ε := by
  let f' := f.comp param.toContinuousMap
  have hc : f' ∈ closure (↑(Submodule.span ℂ (range (AddCircle.fourier (T := τ)))) :
      Set C(Angles, ℂ)) := by
    change f' ∈ (Submodule.span ℂ (range (AddCircle.fourier (T := τ)))).topologicalClosure
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  let pull : C(Angles, ℂ) →ₗ[ℂ] C(Circle, ℂ) :=
    { toFun := fun g => g.comp param.symm.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg' : pull g ∈ Submodule.span ℂ (range wave) := by
    clear hd
    change g ∈ Submodule.span ℂ (range (AddCircle.fourier (T := τ))) at hg
    induction hg using Submodule.span_induction with
    | mem g hm =>
      obtain ⟨k, rfl⟩ := hm
      exact Submodule.subset_span (mem_range_self k)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  refine ⟨pull g, hg', lt_of_le_of_lt ?_ hd⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (ContinuousMap.norm_le (f - pull g) (norm_nonneg _)).mpr fun z => by
    simpa [f', pull] using ContinuousMap.norm_coe_le_norm (f' - g) (param.symm z)

lemma waves_tendsto (μ : ProbabilityMeasure Circle) (ν : ℕ → ProbabilityMeasure Circle)
    (h : ∀ k ≥ 1, Tendsto (fun n => moment (ν n) k) atTop (𝓝 (moment μ k))) (k : ℤ) :
    Tendsto (fun n => average (ν n) (wave k)) atTop (𝓝 (average μ (wave k))) := by
  have nonneg (k : ℕ) : Tendsto (fun n => average (ν n) (wave k)) atTop (𝓝 (average μ (wave k))) := by
    rcases k with _ | k
    · have hzero (P : ProbabilityMeasure Circle) : average P (wave 0) = 1 := by
        rw [average]
        simp [wave]
      simpa only [Nat.cast_zero, hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    · simpa only [average, moment, wave_nat] using h (k + 1) (by omega)
  rcases k with k | k
  · exact nonneg k
  · change Tendsto (fun n => average (ν n) (wave (-(k + 1 : ℕ)))) atTop
      (𝓝 (average μ (wave (-(k + 1 : ℕ)))))
    have eq (P : ProbabilityMeasure Circle) :
        average P (wave (-(k + 1 : ℕ))) = conj (average P (wave (k + 1 : ℕ))) := by
      simp only [average, wave_neg, integral_conj]
    simpa only [eq, Function.comp_def] using (continuous_conj.tendsto _).comp (nonneg (k + 1))

theorem moments_tendsto (μ : ProbabilityMeasure Circle) (ν : ℕ → ProbabilityMeasure Circle)
    (h : ∀ k ≥ 1, Tendsto (fun n => moment (ν n) k) atTop (𝓝 (moment μ k)))
    (f : C(Circle, ℂ)) :
    Tendsto (fun n => average (ν n) f) atTop (𝓝 (average μ f)) := by
  have span (g : C(Circle, ℂ)) (hg : g ∈ Submodule.span ℂ (range wave)) :
      Tendsto (fun n => average (ν n) g) atTop (𝓝 (average μ g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact waves_tendsto μ ν h k
    | zero => simp [average_zero]
    | add f g _ _ hf hg => simpa only [average_add] using hf.add hg
    | smul c g _ hg => simpa only [average_smul] using hg.const_smul c
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨g, hg, hdist⟩ := nearWaves f (by linarith : 0 < ε / 3)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (span g hg) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have ha := (average_dist (ν n) f g).trans_lt hdist
  have hb := hN n hn
  have hc := (average_dist μ g f).trans_lt (by rwa [dist_comm])
  have ht := (dist_triangle (average (ν n) f) (average (ν n) g) (average μ f)).trans
    (add_le_add_right (dist_triangle (average (ν n) g) (average μ g) (average μ f)) _)
  linarith

theorem moments_equal (μ ν : ProbabilityMeasure Circle)
    (h : ∀ k ≥ 1, moment μ k = moment ν k) : μ = ν := by
  have eq (f : C(Circle, ℂ)) : average μ f = average ν f :=
    tendsto_nhds_unique tendsto_const_nhds (moments_tendsto ν (fun _ => μ)
      (fun k hk => h k hk ▸ tendsto_const_nhds) f)
  apply Subtype.ext
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure Circle)) (ν := (ν : Measure Circle))
  intro f
  let g : C(Circle, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hi := eq g
  have realAverage (P : ProbabilityMeasure Circle) :
      (average P g).re = ∫ z, f z ∂(P : Measure Circle) := by
    simpa [average, g] using (integral_re (int P g)).symm
  exact (realAverage μ).symm.trans ((congrArg Complex.re hi).trans (realAverage ν))

def uniform : ProbabilityMeasure Circle :=
  (AddCircle.haarAddCircle (T := τ)).toProbabilityMeasure.map param

lemma uniform_zero (k : ℕ) (hk : 1 ≤ k) : moment uniform k = 0 := by
  have hk' : (k : ℤ) ≠ 0 := by omega
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := τ) (k : ℤ)) 0
  have hw : (∫ t : Angles, AddCircle.fourier (k : ℤ) t ∂AddCircle.haarAddCircle) = 0 := by
    simpa [AddCircle.fourierCoeff, Pi.single_apply, hk'.symm] using h
  have eq (t : Angles) : (param t : ℂ) ^ k = AddCircle.fourier (k : ℤ) t :=
    (wave_nat k (param t)).symm.trans (wave_param _ _)
  unfold moment uniform
  rw [ProbabilityMeasure.toMeasure_map, integral_map param.continuous.measurable.aemeasurable
    (by fun_prop : Continuous fun z : Circle => (z : ℂ) ^ k).aestronglyMeasurable]
  change (∫ t : Angles, (param t : ℂ) ^ k ∂AddCircle.haarAddCircle) = 0
  simpa only [eq] using hw

/-- An oriented arc of length at most one full turn, with the initial endpoint omitted. -/
def arc (a b : ℝ) : Set Circle := Circle.exp '' Ioc a b

lemma uniform_arc (a b : ℝ) (_hab : a ≤ b) (hlen : b ≤ a + τ) :
    (uniform : Measure Circle) (arc a b) = ENNReal.ofReal ((b - a) / τ) := by
  let I := Ioc a (a + τ)
  let e := (AddCircle.measurableEquivIoc τ a).symm.trans param.toMeasurableEquiv
  let s : Set I := Subtype.val ⁻¹' Ioc a b
  have hs : MeasurableSet s := measurable_subtypeVal measurableSet_Ioc
  have he (t : I) : e t = Circle.exp t := param_coe t
  have himg : e '' s = arc a b := by
    unfold arc
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (show t.1 ∈ Ioc a b from ht), (he t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht.1, ht.2.trans hlen⟩⟩, ht, he _⟩
  have hpre : param ⁻¹' arc a b = AddCircle.equivIoc τ a ⁻¹' s := by
    rw [← himg]
    ext t
    change (∃ x, x ∈ s ∧ e x = param t) ↔ AddCircle.equivIoc τ a t ∈ s
    constructor
    · rintro ⟨x, hx, ex⟩
      have ex' : (AddCircle.equivIoc τ a).symm x = t := param.injective ex
      rwa [← ex', Equiv.apply_symm_apply]
    · intro ht
      refine ⟨_, ht, ?_⟩
      change param ((AddCircle.equivIoc τ a).symm ((AddCircle.equivIoc τ a) t)) = param t
      rw [Equiv.symm_apply_apply]
  have ma : MeasurableSet (arc a b) := himg ▸ e.measurableEmbedding.measurableSet_image' hs
  have hvol : (volume : Measure Angles) (param ⁻¹' arc a b) = ENNReal.ofReal (b - a) := by
    rw [hpre, (AddCircle.measurePreserving_equivIoc (T := τ) (a := a)).measure_preimage hs.nullMeasurableSet]
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply]
    have hset : Subtype.val '' s = Ioc a b := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro ht
        exact ⟨⟨t, ⟨ht.1, ht.2.trans hlen⟩⟩, ht, rfl⟩
    rw [hset, Real.volume_Ioc]
  rw [uniform, ProbabilityMeasure.map_apply' _ param.continuous.measurable.aemeasurable ma]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hvol
  change AddCircle.haarAddCircle (param ⁻¹' arc a b) = _
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < τ), ← hvol]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity)
    ENNReal.ofReal_ne_top, one_mul]

lemma uniform_singleton (z : Circle) : (uniform : Measure Circle) {z} = 0 := by
  let t := param.symm z
  let e := AddCircle.equivIoc τ 0
  have he : param ⁻¹' ({z} : Set Circle) = {t} := by
    ext x
    simp [t, param.eq_symm_apply]
  have hv : (volume : Measure Angles) {t} = 0 := by
    have ep : e ⁻¹' ({e t} : Set (Ioc (0 : ℝ) (0 + τ))) = {t} := by
      ext x
      simp [e]
    rw [← ep, (AddCircle.measurePreserving_equivIoc (T := τ) (a := 0)).measure_preimage
       (measurableSet_singleton (e t)).nullMeasurableSet,
       (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply, image_singleton, measure_singleton]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hv
  have h0 := (mul_eq_zero.mp hv).resolve_left (by positivity)
  rw [uniform, ProbabilityMeasure.map_apply' _ param.continuous.measurable.aemeasurable
    (measurableSet_singleton z), he]
  exact h0

lemma uniform_closedArc (a b : ℝ) (hab : a ≤ b) (hlen : b ≤ a + τ) :
    (uniform : Measure Circle) (Circle.exp '' Icc a b) = ENNReal.ofReal ((b - a) / τ) := by
  have hset : Icc a b = insert a (Ioc a b) := by
    ext x
    simp only [mem_Icc, mem_insert_iff, mem_Ioc]
    constructor
    · rintro ⟨hl, hr⟩
      rcases eq_or_lt_of_le hl with e | e
      · exact Or.inl e.symm
      · exact Or.inr ⟨e, hr⟩
    · rintro (rfl | ⟨hl, hr⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hl.le, hr⟩
  rw [hset, insert_eq, image_union, image_singleton, ← uniform_arc a b hab hlen]
  apply le_antisymm
  · exact (measure_union_le _ _).trans_eq (by rw [uniform_singleton, zero_add]; rfl)
  · exact measure_mono subset_union_right

/-- ana.fourier.powers-determine.proof. Equality, weak convergence, and the uniform law. -/
theorem certificate :
    (∀ μ ν : ProbabilityMeasure Circle, (∀ k ≥ 1, moment μ k = moment ν k) → μ = ν) ∧
    (∀ μ (ν : ℕ → ProbabilityMeasure Circle),
      (∀ k ≥ 1, Tendsto (fun n => moment (ν n) k) atTop (𝓝 (moment μ k))) →
      ∀ f : C(Circle, ℂ), Tendsto (fun n => average (ν n) f) atTop (𝓝 (average μ f))) ∧
    (∀ μ : ProbabilityMeasure Circle, (∀ k ≥ 1, moment μ k = 0) →
      μ = uniform ∧ ∀ a b : ℝ, a ≤ b → b ≤ a + τ →
        (μ : Measure Circle) (arc a b) = ENNReal.ofReal ((b - a) / τ) ∧
        (μ : Measure Circle) (Circle.exp '' Icc a b) = ENNReal.ofReal ((b - a) / τ)) := by
  refine ⟨moments_equal, moments_tendsto, fun μ h => ?_⟩
  have he : μ = uniform := moments_equal μ uniform fun k hk => (h k hk).trans (uniform_zero k hk).symm
  refine ⟨he, fun a b hab hlen => ?_⟩
  rw [he]
  exact ⟨uniform_arc a b hab hlen, uniform_closedArc a b hab hlen⟩

end

end Arche.Lessons.Astra.AnaFourierContraction1.Moments
