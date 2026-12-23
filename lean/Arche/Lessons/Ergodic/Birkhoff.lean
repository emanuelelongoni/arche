import Mathlib

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.Birkhoff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {f : X → ℝ}

/-- ana.ergodic.birkhoff.proof, step 1. Compare the finite maxima before integrating. -/
theorem maximal (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | 0 < birkhoffSumSup T f x}, f x ∂μ := by
  apply ge_of_tendsto' (tendsto_setIntegral_support_birkhoffMax μ ht.quasiMeasurePreserving hf)
  intro n
  let M := birkhoffMax T f n
  have im : Integrable M μ := integrable_birkhoffMax μ ht hf
  have ic := ht.integrable_comp_of_integrable im
  have hs := im.aestronglyMeasurable.nullMeasurableSet_support
  have point (x : X) : M x - M (T x) ≤ M.support.indicator f x := by
    by_cases h : x ∈ M.support
    · rw [indicator_of_mem h, sub_le_iff_le_add]
      have hp : 0 < M x := birkhoffMax_nonneg.lt_of_ne' h
      have inc : M x ≤ birkhoffMax T f (n+1) x := birkhoffMax_apply_mono n.le_succ
      rw [birkhoffMax_succ' (hp.trans_le inc)] at inc
      exact inc
    · rw [indicator_of_notMem h, notMem_support.mp h]
      exact sub_nonpos.mpr birkhoffMax_nonneg
  have bound := integral_mono (im.sub ic) (hf.indicator₀ hs) point
  have eq : ∫ x, M (T x) ∂μ = ∫ x, M x ∂μ := by
    rw [← integral_map ht.aemeasurable (ht.map_eq.symm ▸ im.aestronglyMeasurable), ht.map_eq]
  simp only [Pi.sub_apply] at bound
  rw [integral_sub im ic, integral_indicator₀ hs] at bound
  change (∫ x, M x ∂μ) - (∫ x, M (T x) ∂μ) ≤ _ at bound
  rwa [eq, sub_self] at bound

def rises (T : X → X) (g : X → ℝ) : Set X :=
  {x | ∀ m : ℕ, ∃ n, (m : ℝ) < birkhoffSum T g n x}

omit [MeasurableSpace X] in
lemma invariant (g : X → ℝ) : T ⁻¹' rises T g = rises T g := by
  ext x
  change (∀ m : ℕ, ∃ n, (m : ℝ) < birkhoffSum T g n (T x)) ↔
    ∀ m : ℕ, ∃ n, (m : ℝ) < birkhoffSum T g n x
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) - g x)
    obtain ⟨n, hn⟩ := h k
    exact ⟨n+1, by rw [birkhoffSum_succ_apply']; linarith⟩
  · intro h m
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) + g x)
    obtain ⟨n, hn⟩ := h k
    cases n with
    | zero => simp at hn; exact absurd hn (not_lt.mpr (Nat.cast_nonneg _))
    | succ n => rw [birkhoffSum_succ_apply'] at hn; exact ⟨n, by linarith⟩

lemma measurableRises (ht : Measurable T) (hf : Measurable f) :
    MeasurableSet (rises T f) := by
  simp only [rises, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (by unfold birkhoffSum; fun_prop)

variable [IsProbabilityMeasure μ]

/-- ana.ergodic.birkhoff.proof, step 2. Two opposing unbounded excursions
at separated levels occur on a null set. -/
theorem excursions (ht : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hfm : Measurable f) (a b : ℝ) (hab : a < b) :
    μ (rises T (fun x => f x - b) ∩ rises T (fun x => a - f x)) = 0 := by
  let D := rises T (fun x => f x - b) ∩ rises T (fun x => a - f x)
  have md : MeasurableSet D :=
    (measurableRises ht.measurable (hfm.sub measurable_const)).inter
      (measurableRises ht.measurable (measurable_const.sub hfm))
  have inv : T ⁻¹' D = D := by unfold D; rw [preimage_inter, invariant, invariant]
  have td := ht.restrict_preimage md
  rw [inv] at td
  have pos (g : X → ℝ) (ig : Integrable g μ) (h : D ⊆ rises T g) :
      0 ≤ ∫ x in D, g x ∂μ := by
    have e : {x | 0 < birkhoffSumSup T g x} =ᵐ[μ.restrict D] univ := by
      filter_upwards [ae_restrict_mem md] with x hx
      obtain ⟨n, hn⟩ := h hx 0
      simp only [Nat.cast_zero] at hn
      exact (iff_of_true (lt_of_lt_of_le (EReal.coe_pos.mpr hn)
        (le_iSup (fun i => (↑(birkhoffSum T g i x) : EReal)) n)) (mem_univ _))
    have p := maximal td ig.integrableOn
    rwa [setIntegral_congr_set e, setIntegral_univ] at p
  have p := pos _ (hf.sub (integrable_const b)) inter_subset_left
  have q := pos _ ((integrable_const a).sub hf) inter_subset_right
  simp only [Pi.sub_apply, integral_sub hf.integrableOn (integrable_const b),
    integral_sub (integrable_const a) hf.integrableOn, setIntegral_const, smul_eq_mul] at p q
  change μ D = 0
  by_contra hn
  have hp : 0 < μ.real D := ENNReal.toReal_pos hn (measure_ne_top μ D)
  nlinarith

def mean (T : X → X) (f : X → ℝ) (x : X) (n : ℕ) := birkhoffSum T f n x / n

omit [MeasurableSpace X] in
lemma large (u : ℕ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hu : ∃ᶠ n in atTop, δ < u n / n) (m : ℕ) : ∃ n, (m : ℝ) < u n := by
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, h, hp⟩ := (hu.and_eventually
    ((t.eventually (eventually_gt_atTop (m / δ))).and (eventually_gt_atTop 0))).exists
  have e := (lt_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mp hn
  exact ⟨n, by linarith [(div_lt_iff₀ hd).mp h]⟩

/-- ana.ergodic.birkhoff.proof, step 2. Rule out extended oscillation using rational gaps. -/
theorem extended (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) (hm : Measurable f) :
    ∀ᵐ x ∂μ, ∃ l : EReal, Tendsto (fun n => (mean T f x n : EReal)) atTop (𝓝 l) := by
  have good : ∀ᵐ x ∂μ, ∀ a b : ℚ, a < b →
      x ∉ rises T (fun y => f y - b) ∩ rises T (fun y => a - f y) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases h : a < b
    · have e := excursions ht hf hm a b (by exact_mod_cast h)
      simpa only [h, true_implies] using (ae_iff.mpr (by simpa using e) :
        ∀ᵐ x ∂μ, x ∉ rises T (fun y => f y - b) ∩ rises T (fun y => a - f y))
    · simp [h]
  filter_upwards [good] with x hx
  let u := fun n => (mean T f x n : EReal)
  refine ⟨limsup u atTop, tendsto_of_liminf_eq_limsup ?_ rfl⟩
  by_contra ne
  have gap := lt_of_le_of_ne (liminf_le_limsup (u := u) (f := atTop)) ne
  obtain ⟨a, ha, hag⟩ := EReal.exists_rat_btwn_of_lt gap
  obtain ⟨b, hab, hb⟩ := EReal.exists_rat_btwn_of_lt hag
  apply hx a b (by exact_mod_cast EReal.coe_lt_coe_iff.mp hab)
  constructor
  · obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real hb
    apply large _ (c-b) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc))
    apply ((frequently_lt_of_lt_limsup (u := u) (h := hc')).and_eventually
      (eventually_gt_atTop 0)).mono
    rintro n ⟨hn, hp⟩
    have e : c < birkhoffSum T f n x / n := EReal.coe_lt_coe_iff.mp hn
    change (_ : ℝ) < birkhoffSum T (f - fun _ : X => (b : ℝ)) n x / (n : ℝ)
    rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul]
    have p : (0:ℝ) < n := by exact_mod_cast hp
    rw [lt_div_iff₀ p] at e ⊢
    linarith
  · obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real ha
    apply large _ (a-c) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc'))
    apply ((frequently_lt_of_liminf_lt (u := u) (h := hc)).and_eventually
      (eventually_gt_atTop 0)).mono
    rintro n ⟨hn, hp⟩
    have e : birkhoffSum T f n x / n < c := EReal.coe_lt_coe_iff.mp hn
    change (_ : ℝ) < birkhoffSum T ((fun _ : X => (a : ℝ)) - f) n x / (n : ℝ)
    rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul]
    have p : (0:ℝ) < n := by exact_mod_cast hp
    rw [div_lt_iff₀ p] at e
    rw [lt_div_iff₀ p]
    linarith

def A (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) := mean T f x n

omit [IsProbabilityMeasure μ] in
lemma intA (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (A T f n) μ := by
  unfold A mean birkhoffSum
  exact (integrable_finsetSum _ fun i _ =>
    (ht.iterate i).integrable_comp_of_integrable hf).div_const _

omit [IsProbabilityMeasure μ] in
lemma mass (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) {n : ℕ} (hn : 0 < n) :
    ∫ x, A T f n x ∂μ = ∫ x, f x ∂μ := by
  unfold A mean birkhoffSum
  have e (i : ℕ) : ∫ x, f (T^[i] x) ∂μ = ∫ x, f x ∂μ := by
    have h := ht.iterate i
    rw [← integral_map h.aemeasurable (h.map_eq.symm ▸ hf.aestronglyMeasurable), h.map_eq]
  rw [integral_div, integral_finsetSum (f := fun i x => f (T^[i] x)) _ (fun i _ =>
    (ht.iterate i).integrable_comp_of_integrable hf)]
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [MeasurableSpace X] in
lemma pointBound (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    ‖A T f n x‖ ≤ A T (fun y => ‖f y‖) n x := by
  unfold A mean birkhoffSum
  rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma contract (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) {n : ℕ} (hn : 0 < n) :
    ∫ x, ‖A T f n x‖ ∂μ ≤ ∫ x, ‖f x‖ ∂μ :=
  (integral_mono (intA ht hf n).norm (intA ht hf.norm n) (pointBound T f n)).trans_eq
    (mass ht hf.norm hn)

omit [IsProbabilityMeasure μ] in
lemma fatou (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∫⁻ x, liminf (fun n => ‖A T f n x‖ₑ) atTop ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine (lintegral_liminf_le' (f := fun n x => ‖A T f n x‖ₑ)
    (fun n => (intA ht hf n).aestronglyMeasurable.eNorm)).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (intA ht hf n),
    ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  exact ENNReal.ofReal_le_ofReal (contract ht hf hn)

lemma finiteLimit (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x)) := by
  let u := hf.aestronglyMeasurable.mk f
  have eu : f =ᵐ[μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have ext := extended ht (hf.congr eu) hf.aestronglyMeasurable.measurable_mk
  have eq := ae_all_iff.mpr (ht.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq eu)
  have fin := (fatou ht hf).trans_lt hf.hasFiniteIntegral
  have aeFin := ae_lt_top' (AEMeasurable.liminf (f := fun n x => ‖A T f n x‖ₑ)
    (fun n => (intA ht hf n).aestronglyMeasurable.eNorm)) fin.ne
  let g (x) := limsup (mean T f x) atTop
  have conv : ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x)) := by
    filter_upwards [ext, eq, aeFin] with x hx ex fx
    obtain ⟨l, hl⟩ := hx
    have e : mean T f x = mean T u x := funext fun n => congrArg (· / (n:ℝ)) (ex n)
    rw [← e] at hl
    have no : ¬ Tendsto (fun n => ‖mean T f x n‖) atTop atTop := by
      intro ht'
      have t := (ENNReal.tendsto_ofReal_atTop.comp ht').liminf_eq
      simp only [comp_def, ofReal_norm] at t
      exact fx.ne t
    have t : Tendsto (mean T f x) atTop (𝓝 l.toReal) := by
      have up : l ≠ ⊤ := by
        rintro rfl
        exact no (tendsto_norm_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.mp hl))
      have dn : l ≠ ⊥ := by
        rintro rfl
        apply no
        simp only [Real.norm_eq_abs]
        exact tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp hl)
      simpa only [comp_def, EReal.toReal_coe] using (EReal.tendsto_toReal up dn).comp hl
    unfold g
    rwa [t.limsup_eq]
  refine ⟨g, ⟨(AEMeasurable.limsup (f := fun n => A T f n)
    (fun n => (intA ht hf n).aemeasurable)).aestronglyMeasurable, ?_⟩, conv⟩
  exact lt_of_eq_of_lt (lintegral_congr_ae (conv.mono fun x hx =>
    hx.eNorm.liminf_eq.symm)) fin

lemma inMean (ht : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {g : X → ℝ} (ig : Integrable g μ)
    (conv : ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖A T f n x - g x‖ ∂μ) atTop (𝓝 0) := by
  let H (m : ℕ) := {x | ‖f x‖ ≤ (m : ℝ)}.indicator f
  have ih (m) : Integrable (H m) μ :=
    hf.indicator₀ (nullMeasurableSet_le hf.norm.aemeasurable aemeasurable_const)
  have tail : Tendsto (fun m => ∫ x, ‖f x - H m x‖ ∂μ) atTop (𝓝 0) := by
    have d := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun m x => ‖f x - H m x‖) (f := fun _ => 0) (fun x => ‖f x‖)
      (fun m => (hf.sub (ih m)).norm.aestronglyMeasurable) hf.norm
      (fun m => ae_of_all _ fun x => by
        by_cases h : ‖f x‖ ≤ (m:ℝ) <;> simp [H, -Real.norm_eq_abs, h]) (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop ‖f x‖)] with m hm
        simp [H, -Real.norm_eq_abs, hm])
    simpa using d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m, hm⟩ := (tail.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
  obtain ⟨k, ik, ck⟩ := finiteLimit ht (ih m)
  have b (x) : ‖H m x‖ ≤ (m:ℝ) := by
    by_cases h : ‖f x‖ ≤ (m:ℝ) <;> simp [H, -Real.norm_eq_abs, h]
  have ba (n x) : ‖A T (H m) n x‖ ≤ (m:ℝ) := by
    refine (pointBound _ _ _ _).trans ?_
    unfold A mean birkhoffSum
    by_cases z : n = 0
    · simp [z]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => b (T^[i] x))
  have bk : ∀ᵐ x ∂μ, ‖k x‖ ≤ (m:ℝ) :=
    ck.mono fun x hx => le_of_tendsto' hx.norm fun n => ba n x
  have dk := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖A T (H m) n x - k x‖) (f := fun _ => 0) (fun _ => (m:ℝ) + m)
    (fun n => ((intA ht (ih m) n).sub ik).norm.aestronglyMeasurable) (integrable_const _)
    (fun n => bk.mono fun x hx => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (ba n x) hx))
    (ck.mono fun x hx => by simpa [A] using (hx.sub_const (k x)).norm)
  rw [integral_zero] at dk
  have dif (n x) : A T (f - H m) n x = A T f n x - A T (H m) n x := by
    unfold A mean
    rw [birkhoffSum_sub_apply, sub_div]
  have lim : ∫ x, ‖g x - k x‖ ∂μ ≤ ∫ x, ‖f x - H m x‖ ∂μ := by
    change (∫ x, ‖(g-k) x‖ ∂μ) ≤ ∫ x, ‖(f-H m) x‖ ∂μ
    rw [integral_norm_eq_lintegral_eNorm (ig.sub ik).aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm (hf.sub (ih m)).aestronglyMeasurable]
    apply ENNReal.toReal_mono (hf.sub (ih m)).hasFiniteIntegral.ne
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (fatou ht (hf.sub (ih m)))
    filter_upwards [conv, ck] with x hx hy
    simp only [dif]
    exact (hx.sub hy).eNorm.liminf_eq.symm
  filter_upwards [dk.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)),
    eventually_gt_atTop 0] with n hn np
  have first := contract ht (hf.sub (ih m)) np
  have p := (intA ht (hf.sub (ih m)) n).norm
  have q := ((intA ht (ih m) n).sub ik).norm
  have r := (ig.sub ik).norm
  have est := integral_mono ((intA ht hf n).sub ig).norm ((p.add q).add r)
    (fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, dif, Real.norm_eq_abs]
      grind)
  rw [integral_add' (p.add q) r, integral_add' p q] at est
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [Pi.sub_apply] at est first
  linarith

lemma constantLimit (ht : MeasurePreserving T μ μ)
    (h : ∀ U : Set X, MeasurableSet U → T ⁻¹' U = U → μ U = 0 ∨ μ U = 1)
    (hf : Integrable f μ) (hi : f ∘ T =ᵐ[μ] f) : ∃ c, f =ᵐ[μ] const X c := by
  let u := hf.aestronglyMeasurable.mk f
  have mu : Measurable u := hf.aestronglyMeasurable.measurable_mk
  have eu : f =ᵐ[μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have inv := (ht.quasiMeasurePreserving.ae_eq_comp eu).symm.trans (hi.trans eu)
  have it (n : ℕ) : u ∘ T^[n] =ᵐ[μ] u := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      rw [iterate_succ, ← comp_assoc]
      exact (ht.quasiMeasurePreserving.ae_eq_comp ih).trans inv
  let g (x : X) := limsup (fun n => u (T^[n] x)) atTop
  have eg : g =ᵐ[μ] u := by
    filter_upwards [ae_all_iff.mpr it] with x hx
    have e : (fun n => u (T^[n] x)) = fun _ : ℕ => u x := funext hx
    unfold g
    rw [e, limsup_const]
  have mg : Measurable g := Measurable.limsup
    (f := fun n x => u (T^[n] x)) (fun n => mu.comp (ht.iterate n).measurable)
  have ig : g ∘ T = g := by
    funext x
    exact limsup_nat_add (fun n => u (T^[n] x)) 1
  suffices ∃ c, g =ᵐ[μ] const X c by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, eu.trans (eg.symm.trans hc)⟩
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hu
  rcases h _ (mg hu) (by rw [← preimage_comp, ig]) with z | o
  · right
    exact ae_iff.mpr (by simpa [preimage] using z)
  · exact Or.inl ((mem_ae_iff_prob_eq_one (mg hu)).mpr o)


/-- ana.ergodic.birkhoff.proof. Real integrable functions on any probability space.
Use the finite maximum, rational oscillations, Fatou, and bounded approximation. -/
theorem birkhoff (ht : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∃ g : X → ℝ, (∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x))) ∧
      Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∫ x, g x ∂μ) = ∫ x, f x ∂μ ∧
      Tendsto (fun n => ∫ x, |A T f n x - g x| ∂μ) atTop (𝓝 0) ∧
      ((∀ U : Set X, MeasurableSet U → T ⁻¹' U = U → μ U = 0 ∨ μ U = 1) →
        ∀ᵐ x ∂μ, g x = ∫ y, f y ∂μ) := by
  obtain ⟨g, ig, conv⟩ := finiteLimit ht hf
  have inv : g ∘ T =ᵐ[μ] g := by
    filter_upwards [conv, ht.quasiMeasurePreserving.ae conv] with x hx hy
    have r := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    have t := (r.mul (hx.comp (tendsto_add_atTop_nat 1))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (f x))
    rw [add_zero, one_mul, sub_zero] at t
    apply tendsto_nhds_unique hy
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [comp_apply, mean, birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have l := inMean ht hf ig conv
  have eq : (∫ x, g x ∂μ) = ∫ x, f x ∂μ := by
    have t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp l
    rw [ENNReal.ofReal_zero] at t
    have d := tendsto_integral_of_L1 g ig.aestronglyMeasurable
      (Eventually.of_forall (intA ht hf)) (l := atTop) (by
        apply t.congr
        intro n
        exact ofReal_integral_norm_eq_lintegral_eNorm ((intA ht hf n).sub ig))
    exact tendsto_nhds_unique d (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn using (mass ht hf hn).symm))
  refine ⟨g, conv, ig, inv, eq, by simpa only [Real.norm_eq_abs] using l, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := constantLimit ht h ig inv
  rw [← eq, integral_congr_ae hc]
  simp [Function.const]
  exact hc
end Arche.Lessons.Ergodic.Birkhoff
