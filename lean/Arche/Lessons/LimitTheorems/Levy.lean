import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.Helly
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Levy

open scoped NNReal Real
open Complex

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- prob.limits.levy.proof, part (a). -/
theorem basic (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Continuous (charFun ρ) ∧ charFun ρ 0 = 1 ∧ ∀ t, ‖charFun ρ t‖ ≤ 1 := by
  refine ⟨continuous_iff_continuousAt.mpr fun t => ?_,by simp,fun _ => norm_charFun_le_one _⟩
  change Tendsto _ _ _
  simp_rw [show charFun ρ = fun u : ℝ => ∫ x, exp (u*x*I) ∂ρ from funext charFun_apply_real]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ => by fun_prop
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [norm_exp]
  · exact integrable_const _
  · exact Eventually.of_forall fun x => (show Continuous (fun u : ℝ => exp (u*x*I)) by fun_prop).tendsto _

/-- prob.limits.levy.proof, multiplication in part (a). -/
theorem product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y) (h : IndepFun X Y P) :
    charFun (P.map (X+Y)) = charFun (P.map X)*charFun (P.map Y) := by
  funext t
  rw [Pi.mul_apply,charFun_apply_real,charFun_apply_real,charFun_apply_real,integral_map (mx.add my).aemeasurable (by fun_prop),
    integral_map mx.aemeasurable (by fun_prop),integral_map my.aemeasurable (by fun_prop)]
  simp only [Pi.add_apply,ofReal_add,mul_add,add_mul,exp_add]
  let f (z : ℝ) := exp (t*z*I)
  exact (h.comp (show Measurable f by unfold f; fun_prop) (show Measurable f by unfold f; fun_prop)
    ).integral_fun_mul_eq_mul_integral (by unfold f; fun_prop) (by unfold f; fun_prop)

lemma blur (h : charFun μ = charFun ν) (v : ℝ≥0) (y : ℝ) :
    (∫ x, gaussianPDFReal x v y ∂μ) = ∫ x, gaussianPDFReal x v y ∂ν := by
  let G := gaussianReal 0 v⁻¹
  have formula (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (∫ x, (gaussianPDFReal x v y : ℂ) ∂ρ) =
        ((√(2*Real.pi*v) : ℝ):ℂ)⁻¹ * ∫ t, exp (y*t*I) * charFun ρ (-t) ∂G := by
    have bell (x : ℝ) : (gaussianPDFReal x v y : ℂ) =
        ((√(2*Real.pi*v) : ℝ):ℂ)⁻¹ * charFun G (y-x) := by
      unfold G
      rw [gaussianPDFReal_def,charFun_gaussianReal]
      simp only [ofReal_mul,ofReal_inv,ofReal_exp,ofReal_div,ofReal_neg,ofReal_pow,
        ofReal_sub,ofReal_zero,ofReal_ofNat,NNReal.coe_inv]
      congr 2
      ring
    simp_rw [bell,charFun_apply_real]
    rw [integral_const_mul,integral_integral_swap]
    · congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← exp_add,ofReal_sub,ofReal_neg]
      ring_nf
    · apply Integrable.of_bound (by unfold Function.uncurry; fun_prop) 1
      filter_upwards with p
      simp [Function.uncurry,norm_exp]
  have e := formula μ
  rw [h,← formula ν, integral_complex_ofReal, integral_complex_ofReal] at e
  exact ofReal_injective e

lemma smoothMean (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (g : ℝ → ℝ)
    (hg : Continuous g) (c : ℝ) (hc : ∀ x, ‖g x‖ ≤ c) (s : ℝ) (hs : 0 < s) :
    (∫ x, ∫ z, g (x+s*z) ∂gaussianReal 0 1 ∂ρ) =
    ∫ y, (∫ x, gaussianPDFReal x ⟨s^2,sq_nonneg s⟩ y ∂ρ) * g y := by
  let v : ℝ≥0 := ⟨s^2,sq_nonneg s⟩
  have hv : v ≠ 0 := by exact_mod_cast (show (v:ℝ) ≠ 0 from (sq_pos_of_pos hs).ne')
  have e (x : ℝ) : (∫ z, g (x+s*z) ∂gaussianReal 0 1) =
      ∫ y, gaussianPDFReal x v y * g y := by
    rw [← integral_map (f := g) (φ := fun z => x+s*z) (by fun_prop) (by fun_prop),
      show (fun z => x+s*z) = (x+·) ∘ (s*·) from rfl,← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul,gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
    exact integral_gaussianReal_eq_integral_smul hv
  simp_rw [e,← integral_mul_const]
  apply integral_integral_swap
  have i : Integrable (fun p : ℝ × ℝ => gaussianPDFReal p.1 v p.2) (ρ.prod volume) := by
    apply (integrable_prod_iff (by fun_prop)).mpr
    refine ⟨Eventually.of_forall (fun _ => integrable_gaussianPDFReal _ _),?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      integral_gaussianPDFReal_eq_one _ hv]
    exact integrable_const _
  exact i.mul_bdd (by fun_prop) (Eventually.of_forall (fun p => hc p.2))

lemma sharpen (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (g : ℝ → ℝ)
    (hg : Continuous g) (c : ℝ) (hc : ∀ x, ‖g x‖ ≤ c) :
    Tendsto (fun s : ℝ => ∫ x, ∫ z, g (x+s*z) ∂gaussianReal 0 1 ∂ρ) (𝓝[>] 0)
      (𝓝 (∫ x, g x ∂ρ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => c)
  · exact Eventually.of_forall fun s =>
      (StronglyMeasurable.integral_prod_right (f := fun x z => g (x+s*z))
        (by apply Continuous.stronglyMeasurable; unfold Function.uncurry; fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const c) (Eventually.of_forall fun _ => hc _)).trans (by simp)
  · exact integrable_const _
  · refine Eventually.of_forall fun x => ?_
    have hl : Tendsto (fun s : ℝ => ∫ z, g (x+s*z) ∂gaussianReal 0 1) (𝓝[>] 0)
        (𝓝 (∫ _ : ℝ, g x ∂gaussianReal 0 1)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => c)
      · exact Eventually.of_forall fun _ => by fun_prop
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hc _
      · exact integrable_const _
      · refine Eventually.of_forall fun z => ?_
        simpa using ((show Continuous (fun s : ℝ => g (x+s*z)) by fun_prop).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using hl

/-- prob.limits.levy.proof, part (b). -/
theorem uniqueness (h : charFun μ = charFun ν) : cdf μ = cdf ν := by
  have same (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) (hc : ∀ x, ‖g x‖ ≤ c) :
      (∫ x, g x ∂μ) = ∫ x, g x ∂ν := by
    apply tendsto_nhds_unique (sharpen μ g hg c hc)
    apply (sharpen ν g hg c hc).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [smoothMean μ g hg c hc s hs,smoothMean ν g hg c hc s hs]
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg (· * g y) (blur h _ y).symm
  have intervals (a b : ℝ) : μ.real (Ioc a b) = ν.real (Ioc a b) := by
    let g (n : ℕ) (x : ℝ) := Real.smoothTransition (n*(x-a)) - Real.smoothTransition (n*(x-b))
    have cont (n : ℕ) : Continuous (g n) := by
      unfold g; exact (Real.smoothTransition.continuous.comp (by fun_prop :
        Continuous (fun x : ℝ => n*(x-a)))).sub (Real.smoothTransition.continuous.comp
          (by fun_prop : Continuous (fun x : ℝ => n*(x-b))))
    have bound (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_le]
      unfold g
      constructor <;> linarith [Real.smoothTransition.le_one (n*(x-a)),
        Real.smoothTransition.nonneg (n*(x-a)),Real.smoothTransition.le_one (n*(x-b)),
        Real.smoothTransition.nonneg (n*(x-b))]
    by_cases hab : a < b
    · have lim (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          Tendsto (fun n => ∫ x, g n x ∂ρ) atTop (𝓝 (ρ.real (Ioc a b))) := by
        rw [← integral_indicator_one measurableSet_Ioc]
        apply tendsto_integral_of_dominated_convergence (fun _ => 1)
        · exact fun n => (cont n).aestronglyMeasurable
        · exact integrable_const _
        · exact fun n => Eventually.of_forall (bound n)
        apply Eventually.of_forall
        intro x
        have ev (t : ℝ) : ∀ᶠ n : ℕ in atTop,
            Real.smoothTransition (n*(x-t)) = if t < x then 1 else 0 := by
          split
          next ht =>
            filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ht)).eventually
              (eventually_ge_atTop 1)] with n hn
            exact Real.smoothTransition.one_of_one_le hn
          next ht => exact Eventually.of_forall fun n => Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt ht)))
        apply tendsto_const_nhds.congr'
        filter_upwards [ev a,ev b] with n ha hb
        unfold g
        rw [ha,hb]
        simp only [indicator,mem_Ioc,Pi.one_apply]
        split_ifs <;> first | norm_num; done | exfalso; grind
      apply tendsto_nhds_unique (lim μ)
      exact (lim ν).congr' (Eventually.of_forall fun n => (same _ (cont n) 1 (bound n)).symm)
    · simp [Ioc_eq_empty hab]
  ext t
  by_contra hn
  obtain ⟨a,ha,hat⟩ := (((tendsto_cdf_atBot μ).sub (tendsto_cdf_atBot ν)).eventually
    (eventually_ne_nhds (show (0:ℝ)-0 ≠ cdf μ t - cdf ν t by intro e; apply hn; linarith)) |>.and
      (eventually_le_atBot t)).exists
  have e := intervals a t
  rw [Weak.mass μ hat,Weak.mass ν hat] at e
  apply ha
  linarith

lemma tight (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    {f : ℝ → ℂ} (lim : ∀ t, Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (f t)))
    (cont : ContinuousAt f 0) (ε : ℝ) (he : 0 < ε) :
    ∃ c, ∀ n, (ρ n).real {x | c < |x|} ≤ ε := by
  have zero : f 0 = 1 := tendsto_nhds_unique (lim 0) (by simp)
  obtain ⟨d,hd,small⟩ := Metric.continuousAt_iff.mp cont _ (show 0 < ε/4 by positivity)
  let r := 4/d
  have hr : 0 < r := by unfold r; positivity
  let a := 2*r⁻¹
  have ap : 0 < a := by unfold a; positivity
  have ad : a = d/2 := by unfold a r; field_simp; ring
  let J := Ioc (-a) a
  have : IsFiniteMeasure (volume.restrict J) := by unfold J; infer_instance
  have lc : Tendsto (fun n => ∫ t in J, 1-charFun (ρ n) t) atTop (𝓝 (∫ t in J, 1-f t)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2)
    · exact fun n => (continuous_const.sub (basic (ρ n)).1).aestronglyMeasurable
    · exact integrable_const _
    · refine fun n => Eventually.of_forall fun t => (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [norm_charFun_le_one (μ := ρ n) t]
    · exact Eventually.of_forall fun t => tendsto_const_nhds.sub (lim t)
  have bound : 2⁻¹*r*‖∫ t in J, 1-f t‖ < ε := by
    have h := norm_setIntegral_le_of_norm_le_const (f := fun t => 1-f t)
      (C := ε/4) (show volume J < ⊤ by unfold J; rw [Real.volume_Ioc]; finiteness) (by
        intro x hx
        have hx' : |x| < d := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [← dist_eq_norm,dist_comm,← zero]
        exact (small (by simpa using hx')).le)
    unfold J at h ⊢
    rw [Real.volume_real_Ioc,max_eq_left (by linarith)] at h
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [ad]; unfold r; field_simp; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((lc.norm.const_mul (2⁻¹*r)).eventually (gt_mem_nhds bound))
  have initial (k : ℕ) : ∃ c : ℝ, r ≤ c ∧ ∀ n < k, (ρ n).real {x | c < |x|} ≤ ε := by
    induction k with
    | zero => exact ⟨r,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc,old⟩ := ih
      obtain ⟨b,hb,hb',hbc⟩ := ((((tendsto_cdf_atTop (ρ k)).sub
        ((tendsto_cdf_atBot (ρ k)).comp tendsto_neg_atTop_atBot)).eventually
        (lt_mem_nhds (show 1-ε < 1-(0:ℝ) by linarith))).and
        ((eventually_ge_atTop c).and (eventually_ge_atTop 0))).exists
      refine ⟨b,hc.trans hb',fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|rfl
      · exact le_trans (measureReal_mono (fun x hx => hb'.trans_lt hx)) (old n h)
      · have sub : {x : ℝ | b < |x|} ⊆ (Ioc (-b) b)ᶜ := by
          intro x hx h'
          exact (not_lt.mpr (abs_le.mpr ⟨h'.1.le,h'.2⟩)) hx
        apply (measureReal_mono (μ := ρ n) sub).trans
        rw [probReal_compl_eq_one_sub measurableSet_Ioc,Weak.mass _ (by linarith)]
        simp only [Function.comp_apply] at hb
        linarith
  obtain ⟨c,hc,old⟩ := initial N
  refine ⟨c,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact old n hn
  apply le_trans (measureReal_mono (μ := ρ n) (show {x : ℝ | c < |x|} ⊆ {x | r < |x|} from fun x hx => hc.trans_lt hx))
  apply (measureReal_abs_gt_le_integral_charFun hr).trans
  rw [neg_mul,intervalIntegral.integral_of_le (neg_le_self ap.le)]
  exact (hN n hn).le

lemma identify (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (w : Weak.CdfConv ρ μ) (t : ℝ) :
    Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (charFun μ t)) := by
  let g (x : ℝ) := exp (t*x*I)
  have cg : Continuous g := by unfold g; fun_prop
  have b (x : ℝ) : ‖g x‖ = 1 := by simp [g,norm_exp]
  have e (σ : Measure ℝ) [IsProbabilityMeasure σ] :
      ((∫ x, (g x).re ∂σ : ℝ):ℂ) + ((∫ x, (g x).im ∂σ : ℝ):ℂ)*I = charFun σ t := by
    rw [charFun_apply_real]
    exact integral_re_add_im (Integrable.of_bound cg.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (b x).le))
  have re := Weak.toTests ρ μ w _ cg.re ⟨1,fun x => (abs_re_le_norm _).trans (b x).le⟩
  have im := Weak.toTests ρ μ w _ cg.im ⟨1,fun x => (abs_im_le_norm _).trans (b x).le⟩
  have h := (continuous_ofReal.tendsto _ |>.comp re).add
    ((continuous_ofReal.tendsto _ |>.comp im).mul_const I)
  rw [← e μ]
  exact h.congr' (Eventually.of_forall fun n => e (ρ n))

/-- prob.limits.levy.proof, part (c). -/
theorem continuity (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    {f : ℝ → ℂ} (lim : ∀ t, Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (f t)))
    (cont : ContinuousAt f 0) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ charFun σ = f ∧ Weak.CdfConv ρ σ := by
  have sub (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
      ∃ q : ℕ → ℕ, ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ charFun σ = f ∧
        Weak.CdfConv (fun n => ρ (p (q n))) σ := by
    obtain ⟨q,hq,X,hX,hw⟩ := Helly.selection (fun n => ρ (p n)) (by
      intro ε he
      obtain ⟨c,hc⟩ := tight ρ lim cont ε he
      exact ⟨c,fun n => hc (p n)⟩)
    let σ := Helly.uniform.map X
    have pr : IsProbabilityMeasure σ := ⟨by unfold σ; rw [Measure.map_apply hX MeasurableSet.univ]; simp⟩
    refine ⟨q,σ,pr,?_,hw⟩
    funext t
    exact tendsto_nhds_unique (identify (fun n => ρ (p (q n))) (μ := σ) hw t)
      ((lim t).comp (hp.comp hq.tendsto_atTop))
  obtain ⟨_,σ,pr,eq,_⟩ := sub id tendsto_id
  refine ⟨σ,pr,eq,fun t ht => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨q,τ,pt,e,hw⟩ := sub p hp
  have same := uniqueness (eq.trans e.symm)
  rw [same] at ht ⊢
  exact ⟨q,hw t ht⟩


/-- prob.limits.levy.proof. Properties, uniqueness, and convergence to a real law. -/
theorem levy :
    (∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      Continuous (charFun ρ) ∧ charFun ρ 0 = 1 ∧ ∀ t, ‖charFun ρ t‖ ≤ 1) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X Y : Ω → ℝ}, Measurable X → Measurable Y → IndepFun X Y P →
        charFun (P.map (X+Y)) = charFun (P.map X)*charFun (P.map Y)) ∧
    (∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      charFun μ = charFun ν → cdf μ = cdf ν) ∧
    (∀ ρ : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ρ n)) →
      ∀ f : ℝ → ℂ, (∀ t, Tendsto (fun n => charFun (ρ n) t) atTop (𝓝 (f t))) →
      ContinuousAt f 0 → ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ charFun σ = f ∧
        Weak.CdfConv ρ σ) :=
  ⟨fun ρ _ => basic ρ,@product,fun _ _ _ _ => uniqueness,
    fun ρ _ _ => continuity ρ⟩

end Arche.Lessons.LimitTheorems.Levy
