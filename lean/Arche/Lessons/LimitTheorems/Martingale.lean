import Mathlib
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Martingale

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ M} {X : ℕ → Ω → ℝ} {a b : ℝ}

def gain (X : ℕ → Ω → ℝ) (D : ℕ → Set Ω) (N : ℕ) (ω : Ω) :=
  ∑ i ∈ range N, (D i).indicator (X (i+1) - X i) ω

lemma fair (h : MeasureTheory.Martingale X F μ) (D : ℕ → Set Ω)
    (hd : ∀ i, MeasurableSet[F i] (D i)) (N : ℕ) :
    Integrable (gain X D N) μ ∧ (∫ ω, gain X D N ω ∂μ) = 0 := by
  have hi (i : ℕ) := ((h.integrable (i+1)).sub (h.integrable i)).indicator (F.le i _ (hd i))
  unfold gain
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply sum_eq_zero
  intro i _
  rw [integral_indicator (F.le i _ (hd i)), integral_sub'
    (h.integrable (i+1)).integrableOn (h.integrable i).integrableOn,
    h.setIntegral_eq (Nat.le_succ i) (hd i), sub_self]

lemma stopped (h : MeasureTheory.Martingale X F μ) {N : ℕ} (τ : Ω → ℕ)
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℕ))) (hb : ∀ ω, τ ω ≤ N) :
    Integrable (fun ω => X (τ ω) ω - X 0 ω) μ ∧
    (∫ ω, X (τ ω) ω - X 0 ω ∂μ) = 0 := by
  let D := fun i => {ω | i < τ ω}
  have hd (i) : MeasurableSet[F i] (D i) := by
    simpa [D, Set.compl_ofPred] using (ht i).compl
  have he : gain X D N = fun ω => X (τ ω) ω - X 0 ω := by
    funext ω
    have hh (i : ℕ) : (D i).indicator (X (i+1) - X i) ω =
        if i < τ ω then X (i+1) ω - X i ω else 0 := by
      by_cases hi : i < τ ω <;> simp [D,hi]
    unfold gain
    simp_rw [hh]
    rw [← sum_filter, show (range N).filter (· < τ ω) = range (τ ω) by
      ext i; simp; have := hb ω; omega, sum_range_sub (fun i => X i ω)]
  rw [← he]
  exact fair h D hd N

def trade (X : ℕ → Ω → ℝ) (a b : ℝ) (N k : ℕ) (ω : Ω) :=
  X (upperCrossingTime a b X N (k+1) ω) ω - X (lowerCrossingTime a b X N k ω) ω

lemma tradeFair (h : MeasureTheory.Martingale X F μ) (N k : ℕ) :
    Integrable (trade X a b N k) μ ∧ (∫ ω, trade X a b N k ω ∂μ) = 0 := by
  have u := stopped h (N := N) (upperCrossingTime a b X N (k+1))
    h.stronglyAdapted.isStoppingTime_upperCrossingTime (fun _ => upperCrossingTime_le)
  have l := stopped h (N := N) (lowerCrossingTime a b X N k)
    h.stronglyAdapted.isStoppingTime_lowerCrossingTime (fun _ => lowerCrossingTime_le)
  have he := integral_sub u.1 l.1
  rw [u.2,l.2,sub_self] at he
  unfold trade
  simpa [Pi.sub_def] using And.intro (u.1.sub l.1) he

omit M in
lemma path (hab : a < b) (N : ℕ) (ω : Ω) :
    (b-a)*upcrossingsBefore a b X N ω ≤
    (∑ k ∈ range N, trade X a b N k ω) + (|a| + |X N ω|) := by
  let U := upcrossingsBefore a b X N ω
  let L := |a| + |X N ω|
  have hU : U ≤ N := upcrossingsBefore_le X ω hab
  have h : ∑ k ∈ range N, (if k < U then b-a else 0) ≤
      ∑ k ∈ range N, (trade X a b N k ω + if k = U then L else 0) := by
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    rcases lt_trichotomy k U with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.ne, add_zero]
      exact le_sub_of_le_upcrossingsBefore (by omega : 0 < N) hab h
    · subst k
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      unfold trade
      rw [upperCrossingTime_eq_of_upcrossingsBefore_lt hab (Nat.lt_succ_self _)]
      by_cases he : lowerCrossingTime a b X N U ω = N
      · rw [he, sub_self, zero_add]
        unfold L
        positivity
      have hh : X (lowerCrossingTime a b X N U ω) ω ≤ a := stoppedValue_lowerCrossingTime he
      unfold L
      linarith [le_abs_self a,neg_le_abs (X N ω)]
    · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', add_zero]
      exact le_of_eq (sub_eq_zero_of_upcrossingsBefore_lt hab h).symm
  rw [← sum_filter, show (range N).filter (· < U) = range U by ext; simp; omega,
    sum_const, card_range, nsmul_eq_mul, mul_comm, sum_add_distrib, sum_ite_eq'] at h
  exact h.trans (add_le_add le_rfl (by split; exact le_rfl; positivity))


lemma crossingBound (h : MeasureTheory.Martingale X F μ) (hab : a < b) (N : ℕ) :
    (b-a)*(∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ) ≤
      |a| + ∫ ω, |X N ω| ∂μ := by
  have ht := tradeFair (a := a) (b := b) h N
  have hi := integrable_finsetSum (range N) fun i _ => (ht i).1
  have hl := (integrable_const (μ := μ) |a|).add (h.integrable N).abs
  have hu := h.stronglyAdapted.integrable_upcrossingsBefore (μ := μ) (N := N) hab
  have he := integral_mono (hu.const_mul (b-a)) (hi.add hl) (path hab N)
  rw [integral_add' hi hl, integral_add' (integrable_const _) (h.integrable N).abs] at he
  simp only [integral_const_mul,
    integral_finsetSum _ (fun i _ => (ht i).1), (show ∀ i, ∫ ω, trade X a b N i ω ∂μ = 0
      from fun i => (ht i).2), sum_const_zero, zero_add] at he
  simpa using he

lemma finite (h : MeasureTheory.Martingale X F μ) (hab : a < b)
    {c : ℝ} (hc : ∀ n, (∫ ω, |X n ω| ∂μ) ≤ c) :
    ∀ᵐ ω ∂μ, upcrossings a b X ω < ∞ := by
  have bound : ENNReal.ofReal (b-a) * (∫⁻ ω, upcrossings a b X ω ∂μ) ≤
      ENNReal.ofReal (|a|+c) := by
    unfold upcrossings
    rw [lintegral_iSup', ENNReal.mul_iSup]
    · apply iSup_le
      intro N
      rw [(by simp : (∫⁻ ω, upcrossingsBefore a b X N ω ∂μ) =
        ∫⁻ ω, ↑(upcrossingsBefore a b X N ω : ℝ≥0) ∂μ),
        lintegral_coe_eq_integral, ← ENNReal.ofReal_mul (sub_pos.mpr hab).le]
      · simp only [NNReal.coe_natCast]
        exact ENNReal.ofReal_le_ofReal ((crossingBound h hab N).trans (by gcongr; exact hc N))
      · simp only [NNReal.coe_natCast,h.stronglyAdapted.integrable_upcrossingsBefore hab]
    · exact fun n => measurable_from_top.comp_aemeasurable
        (h.stronglyAdapted.measurable_upcrossingsBefore hab).aemeasurable
    · filter_upwards with ω i j hij
      rw [Nat.cast_le]
      exact upcrossingsBefore_mono hab hij ω
  apply ae_lt_top (h.stronglyAdapted.measurable_upcrossings hab)
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'] at bound
  exact ENNReal.ofReal_ne_top (top_unique bound)

omit [IsProbabilityMeasure μ] in
lemma fatou {Y : Ω → ℝ} (hi : ∀ n, Integrable (X n) μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {c : ℝ} (hc : ∀ n, (∫ ω, |X n ω| ∂μ) ≤ c) :
    Integrable Y μ ∧ (∫ ω, |Y ω| ∂μ) ≤ c := by
  have hb : (∫⁻ ω, ‖Y ω‖ₑ ∂μ) ≤ ENNReal.ofReal c := by
    have he : (∫⁻ ω, ‖Y ω‖ₑ ∂μ) = ∫⁻ ω, liminf (fun n => ‖X n ω‖ₑ) atTop ∂μ :=
      lintegral_congr_ae (ht.mono fun ω hw => hw.eNorm.liminf_eq.symm)
    rw [he]
    apply (lintegral_liminf_le' (f := fun n ω => ‖X n ω‖ₑ)
      (fun n => (hi n).aemeasurable.eNorm)).trans
    apply liminf_le_of_le
    · isBoundedDefault
    · intro b h
      obtain ⟨n,hn⟩ := h.exists
      apply hn.trans
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
      exact ENNReal.ofReal_le_ofReal (hc n)
  have hy : Integrable Y μ := ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) ht, hb.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hy] at hb
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff
    ((integral_nonneg (fun _ => abs_nonneg _)).trans (hc 0))).mp hb⟩


lemma almost (h : MeasureTheory.Martingale X F μ)
    {c : ℝ} (hc : ∀ n, (∫ ω, |X n ω| ∂μ) ≤ c) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧ (∫ ω, |Y ω| ∂μ) ≤ c ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  have hall : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b → upcrossings a b X ω < ∞ := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    exact fun a b hab => finite h (Rat.cast_lt.mpr hab) hc
  have hb : ⨆ n, eLpNorm (X n) 1 μ < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := c))
    rw [eLpNorm_one_eq_lintegral_eNorm (h.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable n)]
    exact ENNReal.ofReal_le_ofReal (hc n)
  have ex : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => X n ω) atTop (𝓝 l) := by
    filter_upwards [hall, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hb] with ω hw hf
    exact tendsto_of_upcrossings_lt_top hf hw
  classical
  let Y := fun ω => if e : ∃ l, Tendsto (fun n => X n ω) atTop (𝓝 l) then e.choose else 0
  have hy : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [ex] with ω hw
    simpa [Y,hw] using hw.choose_spec
  have hy' := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.integrable n).aestronglyMeasurable) hy
  have conv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (hy'.mk Y ω)) := by
    filter_upwards [hy,hy'.ae_eq_mk] with ω hw he
    rwa [← he]
  exact ⟨_,hy'.stronglyMeasurable_mk.measurable,(fatou h.integrable conv hc).1,
    (fatou h.integrable conv hc).2,conv⟩

def clip (r x : ℝ) := max (-r) (min r x)
def tailMean (μ : Measure Ω) (r : ℝ) (f : Ω → ℝ) :=
  ∫ ω in {ω | r < |f ω|}, |f ω| ∂μ

def UI (μ : Measure Ω) (X : ℕ → Ω → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ n, tailMean μ r (X n) ≤ ε

lemma clipBound {r : ℝ} (hr : 0 < r) (x : ℝ) : |clip r x| ≤ r := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clipInt {Y : Ω → ℝ} (hy : Measurable Y) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω => clip r (Y ω)) μ :=
  (integrable_const r).mono' (by unfold clip; fun_prop)
    (ae_of_all _ fun ω => clipBound hr _)

lemma errorBound {Y : Ω → ℝ} (hy : Measurable Y) (hi : Integrable Y μ)
    {r : ℝ} (hr : 0 < r) :
    (∫ ω, |Y ω - clip r (Y ω)| ∂μ) ≤ tailMean μ r Y := by
  have hm := measurableSet_lt (measurable_const (a := r)) hy.abs
  unfold tailMean
  rw [← integral_indicator hm]
  apply integral_mono (hi.sub (clipInt hy hr)).abs (hi.abs.indicator hm)
  intro ω
  simp only [Pi.sub_apply, Set.indicator, Set.mem_ofPred, clip]
  split_ifs <;> simp only [abs_eq_max_neg] at * <;> grind

lemma boundUI (h : MeasureTheory.Martingale X F μ) (hu : UI μ X) :
    ∃ c : ℝ, ∀ n, (∫ ω, |X n ω| ∂μ) ≤ c := by
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop 0).and (hu 1 one_pos)).exists
  refine ⟨1+r, fun n => ?_⟩
  have hm := (h.stronglyMeasurable n).measurable.mono (F.le n) le_rfl
  have hi := h.integrable n
  have he := (errorBound hm hi hr).trans (hb n)
  have hc := (hi.sub (clipInt (μ := μ) hm hr)).abs
  have ha := integral_mono hi.abs (hc.add (integrable_const r)) (by
    intro ω
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith [abs_sub_abs_le_abs_sub (X n ω) (clip r (X n ω)),clipBound hr (X n ω)])
  rw [integral_add' hc (integrable_const r)] at ha
  simpa using ha.trans (add_le_add he le_rfl)

lemma mean (h : MeasureTheory.Martingale X F μ) (hu : UI μ X)
    {Y : Ω → ℝ} (hy : Measurable Y) (hi : Integrable Y μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop 0).and (hu (ε/3) (by linarith))).exists
  have hm (n) := (h.stronglyMeasurable n).measurable.mono (F.le n) le_rfl
  have he (n) := (errorBound (hm n) (h.integrable n) hr).trans (hb n)
  have hc (n) := clipInt (μ := μ) (hm n) hr
  have hd := clipInt (μ := μ) hy hr
  have cv : Continuous (clip r) := by unfold clip; fun_prop
  have hlim := (fatou (X := fun n ω => X n ω - clip r (X n ω))
    (Y := fun ω => Y ω - clip r (Y ω)) (fun n => (h.integrable n).sub (hc n))
    (ht.mono fun ω hw => hw.sub ((cv.tendsto _).comp hw)) he).2
  have dct : Tendsto (fun n => ∫ ω, |clip r (X n ω) - clip r (Y ω)| ∂μ)
      atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*r)
      (fun n => ((hc n).sub hd).abs.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_abs,Pi.sub_apply]
      linarith [abs_sub (clip r (X n ω)) (clip r (Y ω)),clipBound hr (X n ω),clipBound hr (Y ω)]
    · filter_upwards [ht] with ω hw
      simpa [Function.comp_def] using (((cv.tendsto _).comp hw).sub
        (tendsto_const_nhds (x := clip r (Y ω)))).abs
  rw [integral_zero] at dct
  filter_upwards [dct.eventually (gt_mem_nhds (by linarith : 0 < ε/3))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have i₁ := ((h.integrable n).sub (hc n)).abs
  have i₂ := ((hc n).sub hd).abs
  have i₃ := (hi.sub hd).abs
  have le := integral_mono ((h.integrable n).sub hi).abs ((i₁.add i₂).add i₃) (by
    intro ω
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [abs_sub_le (X n ω) (clip r (X n ω)) (Y ω),
      abs_sub_le (clip r (X n ω)) (clip r (Y ω)) (Y ω),abs_sub_comm (Y ω) (clip r (Y ω))])
  rw [integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂] at le
  simp only [Pi.sub_apply] at le
  linarith [he n]

/-- prob.limits.martingale.proof. Bounded first moments and the uniform-tail variant. -/
theorem convergence (h : MeasureTheory.Martingale X F μ) :
    (∀ c : ℝ, (∀ n, (∫ ω, |X n ω| ∂μ) ≤ c) →
      ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧ (∫ ω, |Y ω| ∂μ) ≤ c ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ∧
    (UI μ X → ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ∧
      Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂μ) atTop (𝓝 0)) := by
  refine ⟨fun _ hc => almost h hc, fun hu => ?_⟩
  obtain ⟨c,hc⟩ := boundUI h hu
  obtain ⟨Y,hy,hi,_,ht⟩ := almost h hc
  exact ⟨Y,hy,hi,ht,mean h hu hy hi ht⟩

end Arche.Lessons.LimitTheorems.Martingale