import Arche.Lessons.Interpolation.HausdorffYoungBound

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.HausdorffYoung

/-! ### Truncation -/

/-- `f 1_{(-R, R]}`. -/
def cut (f : ℝ → ℂ) (R : ℝ) : ℝ → ℂ := (Ioc (-R) R).indicator f

variable {p p' : ℝ≥0∞}

lemma cut_memLp {f : ℝ → ℂ} (hf : MemLp f p volume) (R : ℝ) : MemLp (cut f R) p volume :=
  hf.indicator measurableSet_Ioc.nullMeasurableSet

lemma cut_integrable (hp1 : 1 ≤ p) {f : ℝ → ℂ} (hf : MemLp f p volume) (R : ℝ) :
    Integrable (cut f R) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (-R) R)) := ⟨by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioc).mpr ((hf.restrict _).integrable hp1)

/-- `g_R(ξ) = ∫_{-R}^R f(x) e^{-2πi x ξ} dx` is the transform of the truncation. -/
lemma hat_cut (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R) (ξ : ℝ) :
    hat (cut f R) ξ = ∫ x in (-R)..R, f x * exp (-2 * Real.pi * I * x * ξ) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ Ioc (-R) R <;> simp [cut, h]

/-- The truncations converge in `L^p`, by dominated convergence. -/
lemma cut_tendsto (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {f : ℝ → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ => eLpNorm (cut f R - f) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hle : ∀ R x, ‖(cut f R - f) x‖ ≤ ‖f x‖ := fun R x => by
    by_cases h : x ∈ Ioc (-R) R <;> simp [cut, h]
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ≠ ∞ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable] at this
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp this).ne
  have hm : ∀ R, AEStronglyMeasurable (cut f R - f) volume := fun R =>
    (cut_memLp hf R).aestronglyMeasurable.sub hf.aestronglyMeasurable
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := atTop)
    (F := fun (R : ℝ) x => ‖(cut f R - f) x‖ₑ ^ p.toReal) (f := fun _ => 0)
    (fun x => ‖f x‖ₑ ^ p.toReal)
    (Eventually.of_forall fun R => (hm R).eNorm.pow_const _)
    (Eventually.of_forall fun R => ae_of_all _ fun x => by
      refine ENNReal.rpow_le_rpow ?_ hr.le
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle R x))
    hfin (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |x|] with R hR
      have hx := abs_lt.mp hR
      have : x ∈ Ioc (-R) R := ⟨hx.1, hx.2.le⟩
      simp [cut, this, hr])
  rw [lintegral_zero] at h
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _ |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun R => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hm R)]; rfl

/-! ### Step 2: the extension -/

/-- The subspace `L¹ ∩ L^p` of `L^p`. -/
def core (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ (Lp ℂ p (volume : Measure ℝ)) where
  carrier := {f | Integrable f}
  add_mem' {f g} hf hg := (Integrable.add hf hg).congr (Lp.coeFn_add f g).symm
  zero_mem' := (integrable_zero ℝ ℂ volume).congr (Lp.coeFn_zero ℂ p volume).symm
  smul_mem' c f hf := (Integrable.smul c hf).congr (Lp.coeFn_smul c f).symm

lemma core_integrable [Fact (1 ≤ p)] (f : core p) : Integrable ⇑(f : Lp ℂ p (volume : Measure ℝ)) := f.2

/-- The property that characterises `F_p`: it is the Fourier integral on `L¹ ∩ L^p`. -/
def Extends [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ)) : Prop :=
  ∀ (f : ℝ → ℂ) (_ : Integrable f) (hf : MemLp f p volume), F (hf.toLp f) =ᵐ[volume] 𝓕 f

lemma core_dense [Fact (1 ≤ p)] (hpt : p ≠ ∞) : DenseRange (core p).subtypeL := by
  intro u
  have hu := Lp.memLp u
  have hp1 : 1 ≤ p := Fact.out
  let v : ℕ → Lp ℂ p (volume : Measure ℝ) := fun j => (cut_memLp hu j).toLp _
  have hv : ∀ j, v j ∈ core p := fun j =>
    (cut_integrable hp1 hu j).congr (cut_memLp hu j).coeFn_toLp.symm
  have hlim : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((cut_tendsto hp1 hpt hu).comp tendsto_natCast_atTop_atTop)
    refine h.congr fun j => ?_
    rw [Lp.norm_def]
    simp only [Function.comp]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v j) u, (cut_memLp hu j).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun j => ⟨⟨v j, hv j⟩, rfl⟩)

lemma core_bound [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] (hp2 : p ≤ 2)
    (f : core p) : eLpNorm (hat ⇑(f : Lp ℂ p (volume : Measure ℝ))) p' volume ≤
      eLpNorm ⇑(f : Lp ℂ p (volume : Measure ℝ)) p volume :=
  step1 (p := p) (p' := p') Fact.out hp2 (core_integrable f)

lemma memLp_of_lt [Fact (1 ≤ p')] {g : ℝ → ℂ} (h : eLpNorm g p' volume < ∞) :
    MemLp g p' volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne').mpr h

lemma core_memLp [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] (hp2 : p ≤ 2)
    (f : core p) : MemLp (hat ⇑(f : Lp ℂ p (volume : Measure ℝ))) p' volume :=
  memLp_of_lt ((core_bound hp2 f).trans_lt (Lp.eLpNorm_lt_top _))

/-- The Fourier integral as a linear map on the subspace, with the bound of Step 1. -/
lemma exists_core_map [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] (hp2 : p ≤ 2) :
    ∃ A : core p →ₗ[ℂ] Lp ℂ p' (volume : Measure ℝ),
      (∀ f : core p, A f =ᵐ[volume] hat ⇑(f : Lp ℂ p (volume : Measure ℝ))) ∧
      ∀ f, ‖A f‖ ≤ 1 * ‖f‖ := by
  obtain ⟨a, ha⟩ : ∃ a : core p → Lp ℂ p' (volume : Measure ℝ),
      ∀ f, a f =ᵐ[volume] hat ⇑(f : Lp ℂ p (volume : Measure ℝ)) :=
    ⟨fun f => (core_memLp hp2 f).toLp _, fun f => (core_memLp hp2 f).coeFn_toLp⟩
  have hadd : ∀ f g, a (f + g) = a f + a g := by
    intro f g
    refine Lp.ext ((ha _).trans ?_)
    have h : hat ⇑((f + g : core p) : Lp ℂ p (volume : Measure ℝ)) = _ :=
      (hat_congr (Lp.coeFn_add (f : Lp ℂ p (volume : Measure ℝ)) g)).trans
        (hat_add (core_integrable f) (core_integrable g))
    rw [h]
    filter_upwards [ha f, ha g, Lp.coeFn_add (a f) (a g)] with ξ h1 h2 h3
    rw [h3, Pi.add_apply, Pi.add_apply, h1, h2]
  have hsmul : ∀ (c : ℂ) f, a (c • f) = c • a f := by
    intro c f
    refine Lp.ext ((ha _).trans ?_)
    have h : hat ⇑((c • f : core p) : Lp ℂ p (volume : Measure ℝ)) = _ :=
      (hat_congr (Lp.coeFn_smul c (f : Lp ℂ p (volume : Measure ℝ)))).trans (hat_smul c _)
    rw [h]
    filter_upwards [ha f, Lp.coeFn_smul c (a f)] with ξ h1 h3
    rw [h3, Pi.smul_apply, Pi.smul_apply, h1]
  refine ⟨⟨⟨a, hadd⟩, hsmul⟩, ha, fun f => ?_⟩
  rw [one_mul]
  change ‖a f‖ ≤ ‖(f : Lp ℂ p (volume : Measure ℝ))‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ha f)]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne (core_bound hp2 f)

/-- A bounded linear map on a dense subspace, with values in a complete space, extends with the
same bound. -/
lemma extend_dense {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (D : Submodule ℂ E) (hd : DenseRange D.subtypeL)
    (A : D →ₗ[ℂ] H) (hA : ∀ f, ‖A f‖ ≤ 1 * ‖f‖) :
    ∃ F : E →L[ℂ] H, (∀ f : D, F f = A f) ∧ ∀ u, ‖F u‖ ≤ ‖u‖ := by
  have hi : IsUniformInducing D.subtypeL := isUniformEmbedding_subtypeVal.isUniformInducing
  obtain ⟨F, hF⟩ : ∃ F : E →L[ℂ] H, ∀ f : D, F f = A f :=
    ⟨(A.mkContinuous 1 hA).extend D.subtypeL, fun f => ContinuousLinearMap.extend_eq _ hd hi f⟩
  refine ⟨F, hF, fun u => hd.induction_on (p := fun u => ‖F u‖ ≤ ‖u‖) u
    (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_⟩
  have := hA f
  rw [one_mul, ← hF f] at this
  exact this

/-- Step 2, existence with the bound. -/
lemma exists_extension [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] (hp2 : p ≤ 2) :
    ∃ F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ),
      Extends F ∧ ∀ u, ‖F u‖ ≤ ‖u‖ := by
  obtain ⟨A, hA, hAn⟩ := exists_core_map (p := p) (p' := p') hp2
  obtain ⟨F, hF, hn⟩ := extend_dense (core p)
    (core_dense (hp2.trans_lt ENNReal.ofNat_lt_top).ne) A hAn
  refine ⟨F, fun f hf1 hf => ?_, hn⟩
  have hc : hf.toLp f ∈ core p := hf1.congr hf.coeFn_toLp.symm
  rw [hF ⟨_, hc⟩, hat_eq]
  exact (hA ⟨_, hc⟩).trans (ae_of_all _ (congrFun (hat_congr hf.coeFn_toLp)))

/-- Step 2, uniqueness. -/
lemma unique_extension [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hpt : p ≠ ∞)
    {F G : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ)}
    (hF : Extends F) (hG : Extends G) : F = G := by
  refine ContinuousLinearMap.coeFn_injective
    ((core_dense hpt).equalizer F.continuous G.continuous (funext fun f => ?_))
  have h1 := hF f f.2 (Lp.memLp _)
  have h2 := hG f f.2 (Lp.memLp _)
  rw [Lp.toLp_coeFn] at h1 h2
  exact Lp.ext (h1.trans h2.symm)

/-! ### Step 3 -/

/-- Step 3: `g_R → F_p f` in `L^{p'}`. -/
lemma truncation [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] (hp2 : p ≤ 2)
    {F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ)}
    (hF : Extends F) {f : ℝ → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ => eLpNorm (hat (cut f R) - ⇑(F (hf.toLp f))) p' volume) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := Fact.out
  have hpt : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  obtain ⟨G, hG, hGn⟩ := exists_extension (p := p) (p' := p') hp2
  obtain rfl := unique_extension hpt hF hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (cut_tendsto hp1 hpt hf)
    (fun _ => zero_le) fun R => ?_
  have hc := cut_memLp hf R
  have h1 := hF (cut f R) (cut_integrable hp1 hf R) hc
  rw [hat_eq] at h1
  have h2 := hGn (hc.toLp _ - hf.toLp f)
  rw [map_sub, Lp.norm_def, Lp.norm_def] at h2
  have h3 := (ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_lt_top.ne
    (Lp.memLp _).eLpNorm_lt_top.ne).mp h2
  calc _ = eLpNorm (F (hc.toLp _) - F (hf.toLp f) : Lp ℂ p' volume) p' volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [h1, Lp.coeFn_sub (F (hc.toLp _)) (F (hf.toLp f))] with x a b
        rw [b, Pi.sub_apply, Pi.sub_apply, a]
    _ ≤ _ := h3
    _ = _ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hc.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_sub (hc.toLp _) (hf.toLp f)]
          with x a b c
        rw [c, Pi.sub_apply, Pi.sub_apply, a, b]

/-! ### Step 4 -/

/-- Step 4: along a sequence `R_j → ∞` the functions `g_R` converge almost everywhere to both. -/
lemma agree {s s' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ s)] [Fact (1 ≤ s')]
    [p.HolderConjugate p'] [s.HolderConjugate s'] (hp2 : p ≤ 2) (hs2 : s ≤ 2)
    {F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ)}
    {G : Lp ℂ s (volume : Measure ℝ) →L[ℂ] Lp ℂ s' (volume : Measure ℝ)}
    (hF : Extends F) (hG : Extends G) {f : ℝ → ℂ} (hf : MemLp f p volume) (hf' : MemLp f s volume) :
    F (hf.toLp f) =ᵐ[volume] G (hf'.toLp f) := by
  have hp1 : 1 ≤ p := Fact.out
  have hm : ∀ n : ℕ, AEStronglyMeasurable (hat (cut f n)) volume := fun n =>
    (hat_continuous (cut_integrable hp1 hf n)).aestronglyMeasurable
  have l1 := (truncation hp2 hF hf).comp tendsto_natCast_atTop_atTop
  have l2 := (truncation hs2 hG hf').comp tendsto_natCast_atTop_atTop
  have m1 : TendstoInMeasure volume (fun n : ℕ => hat (cut f n)) atTop (F (hf.toLp f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne' l1
  obtain ⟨ns, hns, a1⟩ := m1.exists_seq_tendsto_ae
  have m2 : TendstoInMeasure volume (fun j : ℕ => hat (cut f (ns j))) atTop (G (hf'.toLp f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : 1 ≤ s')).ne'
      (l2.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, a2⟩ := m2.exists_seq_tendsto_ae
  filter_upwards [a1, a2] with x h1 h2
  exact tendsto_nhds_unique (h1.comp hms.tendsto_atTop) h2

/-- **ana.interpolation.hausdorff-young.proof** (Hausdorff, Young) -/
theorem hausdorffYoung :
    -- the transform in the text is the Fourier integral of Mathlib
    (∀ (f : ℝ → ℂ) (ξ : ℝ), 𝓕 f ξ = ∫ x, f x * exp (-2 * Real.pi * I * x * ξ)) ∧
    -- (a)
    (∀ (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'], p ≤ 2 →
      ∃ F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ),
        Extends F ∧ (∀ G, Extends G → G = F) ∧ (∀ u, ‖F u‖ ≤ ‖u‖) ∧
        -- (b)
        ∀ (f : ℝ → ℂ) (hf : MemLp f p volume),
          Tendsto (fun R : ℝ => eLpNorm
            ((fun ξ : ℝ => ∫ x in (-R)..R, f x * exp (-2 * Real.pi * I * x * ξ)) - ⇑(F (hf.toLp f)))
            p' volume) atTop (𝓝 0)) ∧
    -- (c)
    (∀ (p p' s s' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ s)] [Fact (1 ≤ s')]
      [p.HolderConjugate p'] [s.HolderConjugate s'], p ≤ 2 → s ≤ 2 →
      ∀ (F : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p' (volume : Measure ℝ))
        (G : Lp ℂ s (volume : Measure ℝ) →L[ℂ] Lp ℂ s' (volume : Measure ℝ)),
        Extends F → Extends G → ∀ (f : ℝ → ℂ) (hf : MemLp f p volume) (hf' : MemLp f s volume),
          F (hf.toLp f) =ᵐ[volume] G (hf'.toLp f)) := by
  refine ⟨fun f ξ => congrFun (hat_eq f) ξ, fun p p' _ _ _ hp2 => ?_,
    fun p p' s s' _ _ _ _ _ _ hp2 hs2 F G hF hG f hf hf' => agree hp2 hs2 hF hG hf hf'⟩
  have hpt : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  obtain ⟨F, hF, hn⟩ := exists_extension (p := p) (p' := p') hp2
  refine ⟨F, hF, fun G hG => unique_extension hpt hG hF, hn, fun f hf => ?_⟩
  refine (truncation hp2 hF hf).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [funext (hat_cut f hR)]

end Arche.Lessons.Interpolation.HausdorffYoung
