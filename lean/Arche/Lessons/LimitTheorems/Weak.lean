import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Weak

variable (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
  [IsProbabilityMeasure ν]

def CdfConv := ∀ t, ContinuousAt (cdf ν) t →
  Tendsto (fun n => cdf (μ n) t) atTop (𝓝 (cdf ν t))
def Tests (p : (ℝ → ℝ) → Prop) := ∀ g : ℝ → ℝ, p g → (∃ c, ∀ x, ‖g x‖ ≤ c) →
  Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν))
def Smooth (g : ℝ → ℝ) := ContDiff ℝ 3 g ∧
  ∀ k : ℕ, k ≤ 3 → ∃ c, ∀ x, ‖iteratedDeriv k g x‖ ≤ c

lemma mass (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x y : ℝ} (h : x ≤ y) :
    ρ.real (Ioc x y) = cdf ρ y - cdf ρ x := by
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,
    cdf_eq_real,cdf_eq_real]

omit [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] in
lemma partition (hc : CdfConv μ ν) (g : ℝ → ℝ) (hg : Continuous g)
    {a b ε : ℝ} (ha : ContinuousAt (cdf ν) a) (hb : ContinuousAt (cdf ν) b)
    (hab : a < b) (he : 0 < ε) :
    ∃ A : Measure ℝ → ℝ, Tendsto (fun n => A (μ n)) atTop (𝓝 (A ν)) ∧
      ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable g ρ →
        |(∫ x in Ioc a b, g x ∂ρ) - A ρ| ≤ ε * ρ.real (Ioc a b) := by
  obtain ⟨d,hd,osc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hg.continuousOn) ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(d/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  suffices ∀ k : ℕ, ∀ x : ℝ, a ≤ x → x < b → ContinuousAt (cdf ν) x →
      b-x < k*(d/2) → ∃ A : Measure ℝ → ℝ, Tendsto (fun n => A (μ n)) atTop (𝓝 (A ν)) ∧
      ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable g ρ →
        |(∫ y in Ioc x b, g y ∂ρ) - A ρ| ≤ ε * ρ.real (Ioc x b) from
    this n a le_rfl hab ha hn
  have piece (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) (hd' : y-x < d)
      (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Integrable g ρ) :
      |(∫ z in Ioc x y, g z ∂ρ) - (cdf ρ y - cdf ρ x)*g y| ≤ ε * ρ.real (Ioc x y) := by
    rw [← mass ρ hxy.le,← smul_eq_mul,← setIntegral_const,← integral_sub i.integrableOn
      (integrable_const _),← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro z hz
    rw [← dist_eq_norm]
    exact (osc z ⟨hx.trans hz.1.le,hz.2.trans hy⟩ y ⟨hx.trans hxy.le,hy⟩
      (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz.2)]
          linarith [hz.1])).le

  intro k
  induction k with
  | zero => intro x _ h _ h'; simp at h'; linarith
  | succ k ih =>
    intro x hax hxb cx len
    by_cases small : b-x < d
    · exact ⟨fun ρ => (cdf ρ b-cdf ρ x)*g b, ((hc b hb).sub (hc x cx)).mul_const _,
        fun ρ _ i => piece x b hax le_rfl hxb small ρ i⟩
    obtain ⟨y,cy,hy⟩ := ((monotone_cdf ν).countable_not_continuousAt.dense_compl ℝ
      ).exists_between (show x+d/2 < x+d by linarith)
    have xy : x < y := by linarith [hy.1]
    have yb : y < b := by linarith [hy.2]
    have cy' : ContinuousAt (cdf ν) y := not_not.mp cy
    obtain ⟨A,hA,herr⟩ := ih y (hax.trans xy.le) yb cy' (by push_cast at len; linarith [hy.1])
    refine ⟨fun ρ => (cdf ρ y - cdf ρ x)*g y + A ρ,
      (((hc y cy').sub (hc x cx)).mul_const _).add hA,fun ρ _ i => ?_⟩
    have e := abs_le.mp (piece x y hax yb.le xy (by linarith [hy.2]) ρ i)
    have f := abs_le.mp (herr ρ inferInstance i)
    rw [mass ρ xy.le,← Iic_sdiff_Iic,setIntegral_sdiff measurableSet_Iic i.integrableOn
      (Iic_subset_Iic.mpr xy.le)] at e
    rw [mass ρ yb.le,← Iic_sdiff_Iic,setIntegral_sdiff measurableSet_Iic i.integrableOn
      (Iic_subset_Iic.mpr yb.le)] at f
    rw [mass ρ hxb.le,← Iic_sdiff_Iic,setIntegral_sdiff measurableSet_Iic i.integrableOn
      (Iic_subset_Iic.mpr hxb.le)]
    apply abs_le.mpr; constructor <;> linarith

lemma toTests (hc : CdfConv μ ν) : Tests μ ν Continuous := by
  rintro g hg ⟨c,hc'⟩
  have cp := (norm_nonneg _).trans (hc' 0)
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let ε := r/(4+4*c)
  have he : 0 < ε := by unfold ε; positivity
  have er : ε*(4+4*c) = r := div_mul_cancel₀ _ (by positivity)
  have dense := (monotone_cdf ν).countable_not_continuousAt.dense_compl ℝ
  obtain ⟨l,hl⟩ := eventually_atBot.mp ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨a,ca,ha⟩ := dense.exists_between (show l-1 < l by linarith)
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((tendsto_cdf_atTop ν).eventually
    (lt_mem_nhds (show 1-ε/2 < 1 by linarith)))
  obtain ⟨b,cb,hb⟩ := dense.exists_between (show max u a < max u a+1 by linarith)
  have ab := (le_max_right u a).trans_lt hb.1
  have tail : 1-ε < cdf ν b - cdf ν a := by
    linarith [hl a ha.2.le,hu b ((le_max_left u a).trans hb.1.le)]
  obtain ⟨A,hA,herr⟩ := partition μ ν hc g hg (not_not.mp ca) (not_not.mp cb) ab he
  have est (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : 1-2*ε < cdf ρ b - cdf ρ a) :
      |(∫ x, g x ∂ρ) - A ρ| ≤ ε+2*c*ε := by
    have i : Integrable g ρ := Integrable.of_bound hg.aestronglyMeasurable c (Eventually.of_forall hc')
    have p := abs_le.mp ((herr ρ inferInstance i).trans (mul_le_of_le_one_right he.le measureReal_le_one))
    have q := norm_setIntegral_le_of_norm_le_const
      (measure_lt_top ρ (Ioc a b)ᶜ) (fun x _ => hc' x)
    rw [setIntegral_compl measurableSet_Ioc i,Real.norm_eq_abs,probReal_compl_eq_one_sub
      measurableSet_Ioc,mass ρ ab.le,abs_le] at q
    apply abs_le.mpr; constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.le cp]
  filter_upwards [((hc b (not_not.mp cb)).sub (hc a (not_not.mp ca))).eventually
    (lt_mem_nhds (show 1-2*ε < cdf ν b - cdf ν a by linarith)),Metric.tendsto_nhds.mp hA ε he]
    with n hn h'
  rw [Real.dist_eq,abs_lt] at h' ⊢
  constructor <;> linarith [abs_le.mp (est (μ n) hn),abs_le.mp (est ν (by linarith))]

def step (a b x : ℝ) := 1 - Real.smoothTransition ((x-a)/(b-a))

lemma sandwich {a b : ℝ} (h : a < b) :
    Smooth (step a b) ∧ (∃ c, ∀ x, ‖step a b x‖ ≤ c) ∧
    ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      cdf ρ a ≤ (∫ x, step a b x ∂ρ) ∧ (∫ x, step a b x ∂ρ) ≤ cdf ρ b := by
  have sm : ContDiff ℝ 3 (step a b) := by
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have L (x : ℝ) (hx : x ≤ a) : step a b x = 1 := by
    rw [step,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le)),sub_zero]
  have R (x : ℝ) (hx : b ≤ x) : step a b x = 0 := by
    rw [step,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr
      (by linarith)),sub_self]
  have B (x : ℝ) : step a b x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have bound (x : ℝ) : ‖step a b x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (B x).1]; exact (B x).2
  refine ⟨⟨sm, fun k hk => ?_⟩,⟨1,bound⟩,fun ρ _ => ?_⟩
  · obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (sm.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
    refine ⟨max C 1,fun x => ?_⟩
    by_cases hz : k = 0
    · simpa [hz] using (bound x).trans (le_max_right C 1)
    by_cases hl : x < a
    · have eq : step a b =ᶠ[𝓝 x] fun _ => 1 :=
        (gt_mem_nhds hl : Iio a ∈ 𝓝 x) |>.mono fun y hy => L y (le_of_lt hy)
      rw [eq.iteratedDeriv_eq,iteratedDeriv_const,ite_eq_right hz,norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
    by_cases hr : b < x
    · have eq : step a b =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hr] with y hy; exact R y hy.le
      rw [eq.iteratedDeriv_eq,iteratedDeriv_const,ite_eq_right hz,norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
    exact (hC x ⟨le_of_not_gt hl,le_of_not_gt hr⟩).trans (le_max_left _ _)
  · have i : Integrable (step a b) ρ := Integrable.of_bound sm.continuous.aestronglyMeasurable
      1 (Eventually.of_forall bound)
    rw [cdf_eq_real,cdf_eq_real,← integral_indicator_one measurableSet_Iic,
      ← integral_indicator_one measurableSet_Iic]
    constructor
    · apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Iic) i
      intro x
      by_cases hx : x ≤ a
      · simp [hx,L x hx]
      · simpa [hx] using (B x).1
    · apply integral_mono i ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
      intro x
      by_cases hx : x ≤ b
      · simpa [hx] using (B x).2
      · simp [hx,R x (le_of_not_ge hx)]

/-- prob.limits.weak.proof. The three implications for arbitrary real laws. -/
theorem weak : (CdfConv μ ν → Tests μ ν Continuous) ∧
    (Tests μ ν Continuous → Tests μ ν Smooth) ∧ (Tests μ ν Smooth → CdfConv μ ν) := by
  refine ⟨toTests μ ν,fun h g hg => h g hg.1.continuous,?_⟩
  intro h t ht
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a,ha,ha'⟩ := ((ht.tendsto.eventually (lt_mem_nhds hl)).filter_mono
      (nhdsWithin_le_nhds (s := Iio t)) |>.and self_mem_nhdsWithin).exists
    obtain ⟨sm,b,e⟩ := sandwich (show a < t from ha')
    filter_upwards [(h _ sm b).eventually (lt_mem_nhds (lt_of_lt_of_le ha (e ν inferInstance).1))]
      with n hn
    exact hn.trans_le (e (μ n) inferInstance).2
  · intro u hu
    obtain ⟨a,ha,ha'⟩ := ((ht.tendsto.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t)) |>.and self_mem_nhdsWithin).exists
    obtain ⟨sm,b,e⟩ := sandwich (show t < a from ha')
    filter_upwards [(h _ sm b).eventually (gt_mem_nhds (lt_of_le_of_lt (e ν inferInstance).2 ha))]
      with n hn
    exact lt_of_le_of_lt (e (μ n) inferInstance).1 hn

end Arche.Lessons.LimitTheorems.Weak
