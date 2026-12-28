import Arche.Lessons.Statistics.Defs
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace Arche.Lessons.Astra.ProbEvidence1.Looking

noncomputable section
variable {Ω : Type*}

def Z (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω

/-- Countable expression of limsup ≥ a, allowing also an infinite limsup. -/
def high (Y : ℕ → Ω → ℝ) (a : ℝ) : Set Ω :=
  {ω | ∀ q : ℚ, (q : ℝ) < a → ∃ᶠ n in atTop, (q : ℝ) ≤ Y n ω}

lemma transfer {Y W : ℕ → Ω → ℝ} {a : ℝ} {ω : Ω}
    (h : Tendsto (fun n => Y n ω - W n ω) atTop (𝓝 0)) (hy : ω ∈ high Y a) :
    ω ∈ high W a := by
  intro q hq
  obtain ⟨p,hp,hpa⟩ := exists_rat_btwn hq
  have he := h.eventually (gt_mem_nhds (sub_pos.mpr hp))
  exact ((hy p hpa).and_eventually he).mono fun n ⟨hn,en⟩ => by
    change Y n ω - W n ω < (p : ℝ) - q at en
    linarith

lemma high_measurable [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} (h : ∀ i, Measurable (Y i)) (a : ℝ) :
    MeasurableSet (high Y a) := by
  have e : high Y a = ⋂ q : ℚ, ⋂ (_ : (q : ℝ) < a),
      ⋂ n : ℕ, ⋃ i ≥ n, {ω | (q : ℝ) ≤ Y i ω} := by
    ext ω
    simp [high, frequently_atTop]
  rw [e]
  exact .iInter fun q => .iInter fun _ => .iInter fun n => .iUnion fun i =>
    .iUnion fun _ => measurableSet_le measurable_const (h i)

lemma tail (X : ℕ → Ω → ℝ) (a : ℝ) :
    MeasurableSet[limsup (fun i => (inferInstance : MeasurableSpace ℝ).comap (X i)) atTop]
      (high (Z X) a) := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro m
  let W := fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.Ico m n, X i ω
  have h (ω : Ω) : Tendsto (fun n => Z X n ω - W n ω) atTop (𝓝 0) := by
    have hc := (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    have hc' := hc.mul_const (∑ i ∈ Finset.range m, X i ω)
    rw [zero_mul] at hc'
    refine hc'.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [Pi.inv_apply, Function.comp_apply, Z, W, ← Finset.sum_range_add_sum_Ico (fun i => X i ω) hn]
    ring
  have e : high (Z X) a = high W a := by
    ext ω
    have hn := (h ω).neg
    simp only [neg_sub, neg_zero] at hn
    exact ⟨transfer (h ω), transfer hn⟩
  rw [e]
  let _ : MeasurableSpace Ω := ⨆ i ≥ m, (inferInstance : MeasurableSpace ℝ).comap (X i)
  apply high_measurable
  intro n
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i hi =>
    measurable_iff_comap_le.mpr <| le_iSup_of_le i <|
      le_iSup_of_le (Finset.mem_Ico.mp hi).1 le_rfl)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

lemma clt (h0 : ∫ ω, X 0 ω ∂μ = 0) (h1 : Var[X 0; μ] = 1)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (a : ℝ) :
    Tendsto (fun n => μ {ω | a ≤ Z X n ω}) atTop (𝓝 (gaussianReal 0 1 (Ici a))) := by
  rw [variance_eq_integral (hd 0).aemeasurable_fst, h0] at h1
  simp only [sub_zero] at h1
  have H := tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id h0 h1 hi hd
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have L := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Ici a) H.tendsto (by simp)
  change Tendsto (fun n => μ.map (Z X n) (Ici a)) atTop
    (𝓝 ((gaussianReal 0 1).map id (Ici a))) at L
  rw [Measure.map_id] at L
  exact L.congr fun n => Measure.map_apply_of_aemeasurable (H.forall_aemeasurable n)
    measurableSet_Ici

lemma positive (hm : ∀ i, Measurable (X i))
    (h0 : ∫ ω, X 0 ω ∂μ = 0) (h1 : Var[X 0; μ] = 1)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (a : ℝ) :
    0 < μ (high (Z X) a) := by
  let B := fun n => {ω | a ≤ Z X n ω}
  let U := fun n => ⋃ i ≥ n, B i
  have mb (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const
    (measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun i _ => hm i))
  have mu (n : ℕ) : MeasurableSet (U n) := .iUnion fun i => .iUnion fun _ => mb i
  have ant : Antitone U := fun n m h =>
    iUnion₂_subset fun i hi => subset_iUnion₂ (s := fun i (_ : n ≤ i) => B i) i (h.trans hi)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (mu n).nullMeasurableSet)
    ant ⟨0,measure_ne_top μ _⟩
  have pos : 0 < gaussianReal 0 1 (Ici a) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have v := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp at v
  refine pos.trans_le ((le_of_tendsto_of_tendsto (clt h0 h1 hi hd a) lim
    (Eventually.of_forall fun n => measure_mono ?_)).trans (measure_mono ?_))
  · exact subset_iUnion₂ (s := fun i (_ : n ≤ i) => B i) n le_rfl
  · intro ω hω q hq
    apply frequently_atTop.mpr
    intro n
    obtain ⟨i,hi,hb⟩ := mem_iUnion₂.mp (mem_iInter.mp hω n)
    exact ⟨i,hi,hq.le.trans hb⟩

/-- Step 1. In fact the positive threshold alone is exceeded infinitely often. -/
theorem looking_a (hm : ∀ i, Measurable (X i))
    (h0 : ∫ ω, X 0 ω ∂μ = 0) (h1 : Var[X 0; μ] = 1)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (c : ℝ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, c * Real.sqrt n ≤ |∑ i ∈ Finset.range n, X i ω| := by
  have hz := measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun i => measurable_iff_comap_le.mp (hm i)) hi.iIndep (tail X (c+1))
  have ho := hz.resolve_left (positive hm h0 h1 hi hd (c+1)).ne'
  have mz (n : ℕ) : Measurable (Z X n) :=
    measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun i _ => hm i)
  have ae : high (Z X) (c+1) ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (high_measurable mz _)).mpr ho
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show c < c+1 by linarith)
  filter_upwards [ae] with ω hω
  refine ((hω q hq').and_eventually (eventually_gt_atTop 0)).mono fun n ⟨hn,hpos⟩ => ?_
  have h : c ≤ Z X n ω := hq.le.trans hn
  rw [Z, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h
  exact h.trans (le_abs_self _)

end
end Arche.Lessons.Astra.ProbEvidence1.Looking

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function
noncomputable section
namespace Arche.Lessons.Astra.ProbEvidence1.Looking
open Arche.Lessons.Statistics.Defs

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  {μ P₀ P₁ : Measure S} {P : Measure Ω} {p₀ p₁ : S → ℝ} {α : ℝ}

/-- The index n denotes time n+1. -/
def ratio (p₀ p₁ : S → ℝ) {n : ℕ} (x : Fin (n+1) → S) : ℝ :=
  ∏ i, p₁ (x i) / p₀ (x i)

def first (p₀ p₁ : S → ℝ) (α : ℝ) (n : ℕ) : Set (Fin (n+1) → S) :=
  {x | (∀ i, 0 < p₀ (x i)) ∧ 1 / α ≤ ratio p₀ p₁ x ∧
    ∀ k : Fin n, ratio p₀ p₁ (fun i : Fin (k.val+1) => x ⟨i.val, by omega⟩) < 1 / α}

def block (X : ℕ → Ω → S) (n : ℕ) (w : Ω) : Fin (n+1) → S := fun i => X i.val w

private lemma first_meas (h₀ : Measurable p₀) (h₁ : Measurable p₁) (n : ℕ) :
    MeasurableSet (first p₀ p₁ α n) := by
  have hr {k : ℕ} : Measurable (ratio p₀ p₁ (n := k)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (h₁.comp (measurable_pi_apply i)).div (h₀.comp (measurable_pi_apply i))
  unfold first
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (h₀.comp (measurable_pi_apply i))).inter
    ((measurableSet_le measurable_const hr).inter (MeasurableSet.iInter fun k => ?_))
  exact measurableSet_lt (hr.comp (Measurable.of_eval fun i => measurable_pi_apply _))
    measurable_const

omit [MeasurableSpace S] [MeasurableSpace Ω] in
private lemma disjoint (X : ℕ → Ω → S) :
    Pairwise (Disjoint on fun n => block X n ⁻¹' first p₀ p₁ α n) := by
  have earlier {i j : ℕ} (h : i < j) : Disjoint (block X i ⁻¹' first p₀ p₁ α i)
      (block X j ⁻¹' first p₀ p₁ α j) := by
    exact Set.disjoint_left.mpr fun _ hi hj => (not_lt.mpr hi.2.1) (hj.2.2 ⟨i,h⟩)
  intro i j h
  rcases h.lt_or_gt with h | h
  · exact earlier h
  · exact (earlier h).symm

private lemma block_law (X : ℕ → Ω → S) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = P₀)
    (n : ℕ) {E : Set (Fin (n+1) → S)} (he : MeasurableSet E) :
    P (block X n ⁻¹' E) = (Measure.pi fun _ : Fin (n+1) => P₀) E := by
  have hi' : iIndepFun (fun i : Fin (n+1) => X i.val) P :=
    hi.precomp Fin.val_injective
  have mb : Measurable (block X n) := Measurable.of_eval fun i => hm _
  rw [← Measure.map_apply mb he]
  unfold block
  rw [hi'.map_fun_eq_pi_map (fun i => (hm _).aemeasurable)]
  simp_rw [hl]

private lemma compare [SigmaFinite μ] [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁) (ha : 0 < α) (n : ℕ) :
    (Measure.pi fun _ : Fin (n+1) => P₀) (first p₀ p₁ α n) ≤
    ENNReal.ofReal α * (Measure.pi fun _ : Fin (n+1) => P₁) (first p₀ p₁ α n) := by
  have he := first_meas (α := α) h₀.measurable h₁.measurable n
  rw [(h₀.pi _).law _ he, (h₁.pi _).law _ he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' he fun x hx => ?_
  rw [← ENNReal.ofReal_mul ha.le]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < ∏ i, p₀ (x i) := Finset.prod_pos fun i _ => hx.1 i
  have h := hx.2.1
  rw [ratio, Finset.prod_div_distrib, div_le_div_iff₀ ha hp, one_mul, mul_comm] at h
  exact h

/-- Steps 2 and 3. Observations start at index 0, so a first crossing at n
uses n+1 observations. The two laws need not be mutually absolutely continuous. -/
theorem looking_b [SigmaFinite μ] [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P] (h₀ : HasDensity μ P₀ p₀) (h₁ : HasDensity μ P₁ p₁)
    (X : ℕ → Ω → S) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, P.map (X i) = P₀) :
    (∀ᵐ w ∂P, ∀ i, 0 < p₀ (X i w)) ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
      P {w | ∃ n : ℕ, 1 / α ≤ ∏ i : Fin (n+1), p₁ (X i.val w) / p₀ (X i.val w)} ≤
        ENNReal.ofReal α := by
  classical
  have pos : ∀ᵐ w ∂P, ∀ i, 0 < p₀ (X i w) := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (p := fun x => 0 < p₀ x)
      (hm i).aemeasurable ?_
    rw [hl i]
    exact h₀.ae_pos
  refine ⟨pos, fun α ha _ => ?_⟩
  let Q := Measure.infinitePi fun _ : ℕ => P₁
  let Y : ℕ → (ℕ → S) → S := fun i w => w i
  have my (i : ℕ) : Measurable (Y i) := measurable_pi_apply i
  have iy : iIndepFun Y Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P₁) (X := fun _ x => x) (fun _ => measurable_id)
  have ly (i : ℕ) : Q.map (Y i) = P₁ := Measure.infinitePi_map_eval (fun _ : ℕ => P₁) i
  let E := first p₀ p₁ α
  have me (n : ℕ) : MeasurableSet (E n) := first_meas h₀.measurable h₁.measurable n
  have mh (n : ℕ) : MeasurableSet (block X n ⁻¹' E n) :=
    (me n).preimage (Measurable.of_eval fun i => hm i.val)
  have mq (n : ℕ) : MeasurableSet (block Y n ⁻¹' E n) :=
    (me n).preimage (Measurable.of_eval fun i => my i.val)
  have union : {w | ∃ n, 1 / α ≤ ratio p₀ p₁ (block X n w)} =ᵐ[P]
      ⋃ n, block X n ⁻¹' E n := by
    filter_upwards [pos] with w hw
    rw [mem_iUnion]
    constructor
    · intro h
      change ∃ n, 1 / α ≤ ratio p₀ p₁ (block X n w) at h
      exact ⟨Nat.find h, fun i => hw i.val, Nat.find_spec h,
        fun k => lt_of_not_ge (Nat.find_min h k.isLt)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn.2.1⟩
  have bound (n : ℕ) : P (block X n ⁻¹' E n) ≤ ENNReal.ofReal α * Q (block Y n ⁻¹' E n) := by
    rw [block_law X hm hi hl n (me n), block_law Y my iy ly n (me n)]
    exact compare h₀ h₁ ha n
  change P {w | ∃ n, 1 / α ≤ ratio p₀ p₁ (block X n w)} ≤ _
  rw [measure_congr union, measure_iUnion (disjoint X) mh]
  refine (tsum_le_tsum (f := fun n => P (block X n ⁻¹' E n))
    (g := fun n => ENNReal.ofReal α * Q (block Y n ⁻¹' E n)) bound).trans ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint Y) mq]
  exact mul_le_of_le_one_right bot_le prob_le_one

end Arche.Lessons.Astra.ProbEvidence1.Looking

namespace Arche.Lessons.Astra.ProbEvidence1.Looking
open Arche.Lessons.Statistics.Defs

theorem looking {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    (∀ X : ℕ → Ω → ℝ, (∀ i, Measurable (X i)) → (∫ ω, X 0 ω ∂P) = 0 →
      Var[X 0; P] = 1 → iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
      ∀ c : ℝ, 0 < c → ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
        c * Real.sqrt n ≤ |∑ i ∈ Finset.range n, X i ω|) ∧
    (∀ {μ P₀ P₁ : Measure S} [SigmaFinite μ] [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
      {p₀ p₁ : S → ℝ}, HasDensity μ P₀ p₀ → HasDensity μ P₁ p₁ →
      ∀ X : ℕ → Ω → S, (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = P₀) →
      (∀ᵐ w ∂P, ∀ i, 0 < p₀ (X i w)) ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
        P {w | ∃ n : ℕ, 1 / α ≤ ∏ i : Fin (n+1), p₁ (X i.val w) / p₀ (X i.val w)} ≤
          ENNReal.ofReal α) := by
  constructor
  · exact fun _ hm h0 h1 hi hd c _ => looking_a hm h0 h1 hi hd c
  · intro μ P₀ P₁ _ _ _ p₀ p₁
    exact looking_b
end Arche.Lessons.Astra.ProbEvidence1.Looking
