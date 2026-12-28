import Arche.Lessons.Astra.ProbEvidence1.Asymptotic
import Arche.Lessons.Astra.ProbEvidence1.Maximizer
import Mathlib
import Arche.Lessons.Statistics.Defs
open MeasureTheory ProbabilityTheory Filter Set Topology
open Arche.Lessons.Statistics.Defs
namespace Arche.Lessons.Astra.ProbEvidence1.Likelihood
noncomputable section
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ Q : Measure S} {X : ℕ → Ω → S}

def grad (f : ℝ → S → ℝ) (t : ℝ) (x : S) := deriv (fun s => f s x) t

lemma grad_meas {f : ℝ → S → ℝ} {Θ : Set ℝ} (ho : IsOpen Θ)
    (hm : ∀ t ∈ Θ, Measurable (f t))
    (hd : ∀ x, ∀ t ∈ Θ, DifferentiableAt ℝ (fun s => f s x) t) (t : ℝ) (ht : t ∈ Θ) :
    Measurable (grad f t) := by
  classical
  refine measurable_of_tendsto_metrizable' (𝓝[≠] t)
    (f := fun u x => if u ∈ Θ then slope (fun s => f s x) t u else 0) (fun u => ?_) ?_
  · by_cases hu : u ∈ Θ
    · simp only [hu, ite_true, slope_def_field]
      exact ((hm u hu).sub (hm t ht)).div_const _
    · simp only [hu, ite_false]; exact measurable_const
  · rw [tendsto_pi_nhds]
    intro x
    refine ((hasDerivAt_iff_tendsto_slope.1 (hd x t ht).hasDerivAt)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht)] with u hu
    simp [hu]

lemma full {E : ℕ → Set Ω} (h : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ E n) :
    Tendsto (fun n => P (E n)) atTop (𝓝 1) := by
  let F := fun n => ⋂ k ≥ n, E k
  have hm : Monotone F := fun i j hij w hw => mem_iInter₂.mpr fun k hk =>
    mem_iInter₂.mp hw k (hij.trans hk)
  have he : (⋃ n, F n) =ᵐ[P] univ := by
    filter_upwards [h] with w hw
    obtain ⟨n, hn⟩ := eventually_atTop.1 hw
    exact ⟨fun _ => trivial, fun _ => (show w ∈ ⋃ n, F n from mem_iUnion.mpr ⟨n,mem_iInter₂.mpr hn⟩)⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hm
  rw [measure_congr he, measure_univ] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => measure_mono (iInter₂_subset n le_rfl)) (fun _ => prob_le_one)

def Likely (P : Measure Ω) (E : ℕ → Ω → Prop) : Prop :=
  Tendsto (fun n => P {w | ¬ E n w}) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
lemma Likely.and {E F : ℕ → Ω → Prop} (h : Likely P E) (g : Likely P F) :
    Likely P (fun n w => E n w ∧ F n w) := by
  unfold Likely at *
  have ht := h.add g
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  exact (measure_mono (show {w | ¬ (E n w ∧ F n w)} ⊆ {w | ¬ E n w} ∪ {w | ¬ F n w}
    from fun w hw => by simp only [mem_union,mem_ofPred_eq]; tauto)).trans (measure_union_le _ _)


lemma of_full {E : ℕ → Ω → Prop} (hm : ∀ n, MeasurableSet {w | E n w})
    (h : Tendsto (fun n => P {w | E n w}) atTop (𝓝 1)) : Likely P E := by
  have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) h (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at ht
  exact ht.congr (fun n => (prob_compl_eq_one_sub (hm n)).symm)

lemma near {f : ℕ → Ω → ℝ} {a : ℝ} (hm : ∀ n, Measurable (f n))
    (h : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 a)) {r : ℝ} (hr : 0 < r) :
    Likely P (fun n w => |f n w - a| < r) := by
  apply of_full (fun n => measurableSet_lt ((hm n).sub_const a).abs measurable_const)
  apply full
  filter_upwards [h] with w hw
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hw r hr)

open Taylor

omit [IsProbabilityMeasure P] in
lemma avgLaw (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = Q) {g : S → ℝ} (mg : Measurable g) (ig : Integrable g Q) :
    ∀ᵐ w ∂P, Tendsto (average g (fun i => X i w)) atTop (𝓝 (∫ x, g x ∂Q)) := by
  have idd (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable,(hm 0).aemeasurable, (hl i).trans (hl 0).symm⟩
  have ig' : Integrable (g ∘ X 0) P :=
    (integrable_map_measure mg.aestronglyMeasurable (hm 0).aemeasurable).mp (by rwa [hl])
  have hi' := hi.comp (fun _ => g) (fun _ => mg)
  rw [← hl 0, integral_map (hm 0).aemeasurable mg.aestronglyMeasurable]
  exact strong_law_ae_real (fun i => g ∘ X i) ig' (fun _ _ h => hi'.indepFun h)
    (fun i => (idd i).comp mg)

lemma slope_factor {a b d k M I ε : ℝ} (hm : 0 < M) (he : 0 < ε)
    (hb : |b - -I| < ε/2) (hk : k ≤ M) (hd : |d| < ε/M)
    (ha : |0 - a - d*b| ≤ d^2/2*k) : ∃ c, |c-I| < ε ∧ a = d*c := by
  by_cases hz : d = 0
  · rw [hz] at ha
    simp at ha
    exact ⟨I, by simpa, by simp [hz,ha]⟩
  refine ⟨a/d, ?_, by field_simp⟩
  have h₁ : |a/d + b| < ε/2 := by
    rw [show a/d + b = (a + b*d)/d by field_simp, abs_div, div_lt_iff₀ (abs_pos.mpr hz)]
    have h' := mul_lt_mul_of_pos_right ((lt_div_iff₀ hm).mp hd) (abs_pos.mpr hz)
    rw [show |a + b*d| = |0 - a - d*b| by rw [← abs_neg (a + b*d)]; congr 1; ring]
    refine ha.trans_lt ?_
    have h'' : |d| * M * |d| = d^2 * M := by rw [mul_right_comm, ← sq, sq_abs]
    rw [h''] at h'
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg d)]
  have h₂ := abs_add_le (a/d + b) (-(b - -I))
  rw [abs_neg, show a/d + b + -(b - -I) = a/d - I by ring] at h₂
  linarith


def logD (p : ℝ → S → ℝ) (t : ℝ) (x : S) := Real.log (p t x)
def second (p : ℝ → S → ℝ) (θ : ℝ) (x : S) :=
  iteratedDeriv 2 (fun t => logD p t x) θ

structure Regular (μ : Measure S) (L : ℝ → Measure S) (p : ℝ → S → ℝ)
    (Θ : Set ℝ) (θ I δ : ℝ) (K : S → ℝ) : Prop where
  isOpen : IsOpen Θ
  interval : OrdConnected Θ
  mem : θ ∈ Θ
  prob : ∀ t ∈ Θ, IsProbabilityMeasure (L t)
  density : ∀ t ∈ Θ, HasDensity μ (L t) (p t)
  supp : ∀ t ∈ Θ, ∀ x, 0 < p t x ↔ 0 < p θ x
  smooth : ∀ x, 0 < p θ x → ∀ t ∈ Θ, ContDiffAt ℝ 3 (fun s => logD p s x) t
  ig : Integrable (grad (logD p) θ) (L θ)
  center : ∫ x, grad (logD p) θ x ∂L θ = 0
  i2 : Integrable (fun x => grad (logD p) θ x ^ 2) (L θ)
  info : ∫ x, grad (logD p) θ x ^ 2 ∂L θ = I
  positive : 0 < I
  isec : Integrable (second p θ) (L θ)
  curvature : ∫ x, second p θ x ∂L θ = -I
  delta : 0 < δ
  nonneg : ∀ x, 0 ≤ K x
  meas : Measurable K
  int : Integrable K (L θ)
  bound : ∀ x, 0 < p θ x → ∀ t ∈ Θ, |t-θ| ≤ δ →
    |iteratedDeriv 3 (fun s => logD p s x) t| ≤ K x

variable {L : ℝ → Measure S} {p : ℝ → S → ℝ} {Θ : Set ℝ} {θ I δ : ℝ} {K : S → ℝ}

lemma Regular.all_smooth (h : Regular μ L p Θ θ I δ K) (x : S) (t : ℝ) (ht : t ∈ Θ) :
    ContDiffAt ℝ 3 (fun s => logD p s x) t := by
  by_cases hx : 0 < p θ x
  · exact h.smooth x hx t ht
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [h.isOpen.mem_nhds ht] with s hs
  have he : p s x = 0 := le_antisymm (le_of_not_gt (mt (h.supp s hs x).mp hx))
    ((h.density s hs).nonneg x)
  simp [logD, he]

lemma Regular.mg (h : Regular μ L p Θ θ I δ K) (t : ℝ) (ht : t ∈ Θ) :
    Measurable (grad (logD p) t) :=
  grad_meas h.isOpen (fun s hs => (h.density s hs).measurable.log)
    (fun x u hu => (h.all_smooth x u hu).differentiableAt (by norm_num)) t ht

lemma Regular.ms (h : Regular μ L p Θ θ I δ K) : Measurable (second p θ) := by
  have he : second p θ = grad (grad (logD p)) θ := by
    ext x
    simp [second, grad, iteratedDeriv_succ]
  rw [he]
  apply grad_meas h.isOpen h.mg _ θ h.mem
  exact fun x u hu => ((h.all_smooth x u hu).derivWithin (m:=2) (by norm_num)).differentiableAt
    (by norm_num)

lemma Regular.random_score (h : Regular μ L p Θ θ I δ K) (hm : ∀ i, Measurable (X i))
    {T : Ω → ℝ} (mt : Measurable T) (ht : ∀ w, T w ∈ Θ) (n : ℕ) :
    Measurable (fun w => score (logD p) (fun i => X i w) n (T w)) := by
  have joint : Measurable (Function.uncurry (fun t : Θ => grad (logD p) t.val)) := by
    apply measurable_uncurry_of_continuous_of_measurable _ (fun t => h.mg _ t.property)
    intro x
    rw [continuous_iff_continuousAt]
    intro t
    exact ((h.all_smooth x _ t.property).derivWithin (m:=2) (by norm_num)).continuousAt.comp
      continuous_subtypeVal.continuousAt
  exact Finset.measurable_fun_sum _ fun i _ =>
    joint.comp ((mt.subtype_mk (h:=ht)).prodMk (hm i))

lemma Regular.radius (h : Regular μ L p Θ θ I δ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ Icc (θ-r) (θ+r) ⊆ Θ := by
  obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.isOpen.mem_nhds h.mem)
  refine ⟨min d δ, lt_min hd h.delta, min_le_right _ _, ?_⟩
  rw [Real.closedBall_eq_Icc] at hsub
  exact (Icc_subset_Icc (sub_le_sub_left (min_le_left _ _) _) (add_le_add_right (min_le_left _ _) _)).trans hsub


lemma Regular.slope (h : Regular μ L p Θ θ I δ K) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = L θ)
    (T : ℕ → Ω → ℝ) (mt : ∀ n, Measurable (T n)) (ht : ∀ n w, T n w ∈ Θ)
    (hr : Tendsto (fun n => P {w | score (logD p) (fun i => X i w) n (T n w) = 0}) atTop (𝓝 1))
    (hc : ∀ η : ℝ, 0 < η → Tendsto (fun n => P {w | |T n w - θ| < η}) atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ => P {w | ¬ ∃ c : ℝ, |c - I| < ε ∧
      (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, grad (logD p) θ (X i w)) =
        Real.sqrt n * (T n w - θ) * c}) atTop (𝓝 0) := by
  let k := ∫ x, K x ∂L θ
  let M := |k| + 1
  have pos : 0 < M := by unfold M; positivity
  obtain ⟨r,rp,rd,rs⟩ := h.radius
  let B := fun n w => average (second p θ) (fun i => X i w) n
  let C := fun n w => average K (fun i => X i w) n
  have mb (n : ℕ) : Measurable (B n) := (Finset.measurable_fun_sum _ fun i _ =>
    h.ms.comp (hm i)).div_const _
  have mc (n : ℕ) : Measurable (C n) := (Finset.measurable_fun_sum _ fun i _ =>
    h.meas.comp (hm i)).div_const _
  have hB := avgLaw hm hi hl h.ms h.isec
  rw [h.curvature] at hB
  have b := near mb hB (show 0 < ε/2 by positivity)
  have c := near mc (avgLaw hm hi hl h.meas h.int) (show (0:ℝ) < 1 by norm_num)
  have d := of_full (fun n => measurableSet_lt ((mt n).sub_const θ).abs measurable_const)
    (hc (min r (ε/M)) (by positivity))
  have a := of_full (fun n => measurableSet_eq_fun
    (h.random_score hm (mt n) (ht n) n) measurable_const) hr
  have ok := a.and (d.and (b.and c))
  unfold Likely at ok
  have supp : ∀ᵐ w ∂P, ∀ i, 0 < p θ (X i w) := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (p:=fun x => 0 < p θ x) (hm i).aemeasurable ?_
    rw [hl]
    exact (h.density θ h.mem).ae_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ok
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply measure_mono_ae
  filter_upwards [supp] with w hw
  intro hn' good
  obtain ⟨root, small, hb, hk⟩ := good
  obtain ⟨dr, de⟩ := lt_min_iff.mp small
  have hk' : C n w ≤ M := by
    change |C n w - k| < 1 at hk
    unfold M
    linarith [(abs_lt.mp hk).2, le_abs_self k]
  have rem := taylor (ℓ:=logD p) (X:=fun i => X i w) (θ₀:=θ) (δ:=r) (K:=K)
    (fun i t ht' => h.smooth _ (hw i) t (rs ht'))
    (fun i t ht' => h.bound _ (hw i) t (rs ht') (abs_le.mpr
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)) hn dr.le
  rw [root,zero_div] at rem
  obtain ⟨z,hz,eq⟩ := slope_factor pos he hb hk' de rem
  apply hn'
  refine ⟨z,hz,?_⟩
  change (∑ i ∈ Finset.range n, grad (logD p) θ (X i w)) / (n:ℝ) = (T n w - θ) * z at eq
  rw [mul_assoc, ← eq, ← div_eq_inv_mul]
  have hnr : 0 < (n:ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt hnr.le]


/-- Under the four regularity conditions, maximizers satisfy the score equation
almost surely. Nearby roots exist with probability approaching one. Every
consistent sequence of approximate selections (exact roots with probability
approaching one) has the stated normal limit. -/
theorem likelihood_limit (h : Regular μ L p Θ θ I δ K) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = L θ) :
    (∀ᵐ w ∂P, ∀ n : ℕ, ∀ t ∈ Θ, (∀ s ∈ Θ, (∏ i ∈ Finset.range n, p s (X i w)) ≤
      ∏ i ∈ Finset.range n, p t (X i w)) → score (logD p) (fun i => X i w) n t = 0) ∧
    (∀ η : ℝ, 0 < η → Tendsto (fun n => P {w | ∃ t ∈ Θ, |t - θ| < η ∧
      score (logD p) (fun i => X i w) n t = 0}) atTop (𝓝 1)) ∧
    (∀ T : ℕ → Ω → ℝ, (∀ n, Measurable (T n)) → (∀ n w, T n w ∈ Θ) →
      Tendsto (fun n => P {w | score (logD p) (fun i => X i w) n (T n w) = 0}) atTop (𝓝 1) →
      (∀ η : ℝ, 0 < η → Tendsto (fun n => P {w | |T n w - θ| < η}) atTop (𝓝 1)) →
      TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * (T n w - θ)) atTop id
        (fun _ => P) (gaussianReal 0 (1 / I).toNNReal)) := by
  have supp : ∀ᵐ w ∂P, ∀ i, 0 < p θ (X i w) := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (p:=fun x => 0 < p θ x) (hm i).aemeasurable ?_
    rw [hl]
    exact (h.density θ h.mem).ae_pos
  have mg := h.mg θ h.mem
  refine ⟨?_,?_,?_⟩
  · filter_upwards [supp] with w hw
    exact Maximizer.maximizer h.isOpen (fun i => X i w)
      (fun i t ht => (h.supp t ht _).mpr (hw i)) (fun i => h.smooth _ (hw i))
  · intro η hη
    obtain ⟨r,rp,rd,rs⟩ := h.radius
    have hA := avgLaw hm hi hl mg h.ig
    have hB := avgLaw hm hi hl h.ms h.isec
    rw [h.center] at hA
    rw [h.curvature] at hB
    apply full
    filter_upwards [supp, hA, hB, avgLaw hm hi hl h.meas h.int] with w hw ha hb hc
    have ev := roots (ℓ:=logD p) (X:=fun i => X i w) (θ₀:=θ) (δ:=r) (K:=K)
      (fun i t ht => h.smooth _ (hw i) t (rs ht))
      (fun i t ht => h.bound _ (hw i) t (rs ht) (abs_le.mpr
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)) rp h.positive ha hb hc hη
    filter_upwards [ev] with n hn
    obtain ⟨t,ht,he⟩ := hn
    exact ⟨t,rs ht,he⟩
  · intro T mt ht hr hc
    have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hl i).trans (hl 0).symm⟩
    have msq : Measurable (fun x => grad (logD p) θ x ^ 2) := mg.pow_const _
    refine Asymptotic.asymptotic h.positive (fun i => grad (logD p) θ ∘ X i) _
      (fun i => mg.comp (hm i)) (fun n => measurable_const.mul ((mt n).sub_const θ))
      (hi.comp _ (fun _ => mg)) (fun i => (hd i).comp mg) ?_ ?_ ?_
      (h.slope hm hi hl T mt ht hr hc)
    · apply (integrable_map_measure msq.aestronglyMeasurable (hm 0).aemeasurable).mp
      rw [hl]
      exact h.i2
    · exact (integral_map (hm 0).aemeasurable mg.aestronglyMeasurable).symm.trans
        (by rw [hl]; exact h.center)
    · exact (integral_map (hm 0).aemeasurable msq.aestronglyMeasurable).symm.trans
        (by rw [hl]; exact h.info)


lemma zero_event {U : Set ℝ} (ho : IsOpen U) (f : ℝ → Ω → ℝ)
    (mc : ∀ w, ContinuousOn (fun t => f t w) U) (mm : ∀ t ∈ U, Measurable (f t)) :
    MeasurableSet {w | ∃ t ∈ U, f t w = 0} := by
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  obtain ⟨A,hA,hU⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s:=U)).mpr inferInstance
  have eq : {w | ∃ t ∈ U, f t w = 0} = ⋃ n, {w | ∃ t ∈ A n, f t w = 0} := by
    ext w
    simp only [← hU, mem_ofPred_eq,mem_iUnion]
    aesop
  rw [eq]
  refine .iUnion fun n => ?_
  have sub : A n ⊆ U := hU ▸ subset_iUnion A n
  rcases (A n).eq_empty_or_nonempty with emp|ne
  · simp [emp]
  have : Nonempty (A n) := ne.to_subtype
  let d := TopologicalSpace.denseSeq (A n)
  let F (w : Ω) (t : A n) := f t.val w
  have e : {w | ∃ t ∈ A n, f t w = 0} =
      ⋂ j : ℕ, ⋃ i : ℕ, {w | dist 0 (f (d i).val w) < 1 / ((j : ℝ) + 1)} := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    change _ ↔ ∀ j : ℕ, ∃ i : ℕ, dist 0 ((F w ∘ d) i) < 1 / ((j:ℝ)+1)
    rw [← Metric.mem_closure_range_iff_nat, range_comp]
    have cont : Continuous (F w) := continuousOn_iff_continuous_domRestrict.mp ((mc w).mono sub)
    constructor
    · rintro ⟨t,ht,he⟩
      exact image_closure_subset_closure_image cont
        ⟨⟨t,ht⟩,TopologicalSpace.denseRange_denseSeq _ _,he⟩
    · apply closure_minimal (s := F w '' range d)
        (t := (fun t => f t w) '' A n) _ ((hA n).image_of_continuousOn ((mc w).mono sub)).isClosed
      rintro _ ⟨x,_,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  rw [e]
  exact .iInter fun j => .iUnion fun i => measurableSet_lt
    (measurable_const.dist (mm _ (sub (d i).property))) measurable_const


/-- The probability in part (a) is evaluated on a measurable event,
even if the score has multiple or nonisolated roots. -/
lemma root_event (h : Regular μ L p Θ θ I δ K) (hm : ∀ i, Measurable (X i))
    (n : ℕ) (η : ℝ) :
    MeasurableSet {w | ∃ t ∈ Θ, |t - θ| < η ∧ score (logD p) (fun i => X i w) n t = 0} := by
  let U := Θ ∩ {t | |t - θ| < η}
  have ho : IsOpen U := h.isOpen.inter (isOpen_lt (continuous_id.sub continuous_const).abs
    continuous_const)
  have he : {w | ∃ t ∈ Θ, |t - θ| < η ∧ score (logD p) (fun i => X i w) n t = 0} =
      {w | ∃ t ∈ U, score (logD p) (fun i => X i w) n t = 0} := by
    ext w
    simp [U, and_assoc]
  rw [he]
  refine zero_event ho (fun t w => score (logD p) (fun i => X i w) n t) ?_ ?_
  · intro w
    refine continuousOn_finsetSum _ fun i _ t ht => ?_
    exact ((h.all_smooth (X i w) t ht.1).derivWithin (m:=2)
      (by norm_num)).continuousAt.continuousWithinAt
  · intro t ht
    exact Finset.measurable_fun_sum _ fun i _ => (h.mg t ht.1).comp (hm i)

end
end Arche.Lessons.Astra.ProbEvidence1.Likelihood
