import Arche.Lessons.Statistics.Uniform
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Moments.Variance

noncomputable section
namespace Arche.Lessons.Astra.ClaimsStatistics1.Staircase

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
open Arche.Lessons.Statistics.Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : Measure ℝ} [IsProbabilityMeasure L] {n K : ℕ}

def share (X : Fin n → Ω → ℝ) (ω : Ω) (A : Set ℝ) : ℝ :=
  ((Finset.univ.filter fun i => X i ω ∈ A).card : ℝ) / n

/-- Distribution of one sample entry selected uniformly. -/
def sample (X : Fin n → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  (uniformOn (univ : Set (Fin n))).map (fun i => X i ω)

omit [MeasurableSpace Ω] in
lemma sample_prob [NeZero n] (X : Fin n → Ω → ℝ) (ω : Ω) :
    IsProbabilityMeasure (sample X ω) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

omit [MeasurableSpace Ω] in
lemma sample_share (X : Fin n → Ω → ℝ) (ω : Ω) {A : Set ℝ} (hA : MeasurableSet A) :
    (sample X ω).real A = share X ω A := by
  rw [sample, map_measureReal_apply Measurable.of_discrete hA, measureReal_def, uniformOn_univ,
    share, ENNReal.toReal_div, Fintype.card_fin, Measure.count_apply_finite _ (toFinite _),
    ENNReal.toReal_natCast]
  congr 3
  ext i
  simp

omit [IsProbabilityMeasure L] in
/-- A Bernoulli test at any one measurable set, including open and closed half-lines. -/
lemma single (hn : 0 < n) (hk : 2 ≤ K) {X : Fin n → Ω → ℝ}
    (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (law : ∀ i, P.map (X i) = L)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω | 1 / (K : ℝ) ≤ |share X ω A - L.real A|} ≤ (K : ℝ)^2 / (4*n) := by
  let f : ℝ → ℝ := A.indicator (fun _ => 1)
  let Y : Fin n → Ω → ℝ := fun i => f ∘ X i
  have mf : Measurable f := measurable_const.indicator hA
  have my (i) : Measurable (Y i) := mf.comp (m i)
  have by' (i) : ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun ω => by
      by_cases h : X i ω ∈ A <;> simp [Y, f, h]
  have lp (i) : MemLp (Y i) 2 P := memLp_of_bounded (by' i) (my i).aestronglyMeasurable 2
  have yi (i) : ∫ ω, Y i ω ∂P = L.real A := by
    change (∫ ω, f (X i ω) ∂P) = _
    rw [← integral_map (f := f) (m i).aemeasurable mf.aestronglyMeasurable, law i,
      integral_indicator_const _ hA, smul_eq_mul, mul_one]
  let S := ∑ i, Y i
  have lpS : MemLp S 2 P := by simpa only [S, ← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => lp i)
  have mean : ∫ ω, S ω ∂P = n * L.real A := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (lp i).integrable (by norm_num))]
    simp [yi]
  have hv : variance S P ≤ (n : ℝ) / 4 := by
    have hi : iIndepFun Y P := ind.comp (fun _ => f) (fun _ => mf)
    rw [show S = ∑ i, Y i from rfl, IndepFun.variance_sum (fun i _ => lp i)
      (fun i _ j _ h => hi.indepFun h)]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      variance_le_sq_of_bounded (by' i) (my i).aemeasurable)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hn' : 0 < (n : ℝ) := by positivity
  have hk' : 0 < (K : ℝ) := by positivity
  have cheb := meas_ge_le_variance_div_sq lpS (show 0 < (n : ℝ) / K by positivity)
  have eq : {ω | 1 / (K : ℝ) ≤ |share X ω A - L.real A|} =
      {ω | (n : ℝ) / K ≤ |S ω - ∫ v, S v ∂P|} := by
    ext ω
    have hs : share X ω A = S ω / n := by
      simp [share, S, Y, f, Finset.sum_apply, Set.indicator_apply]
    simp only [mem_ofPred, hs, mean]
    rw [show S ω / n - L.real A = (S ω - n * L.real A) / n by field_simp,
      abs_div, abs_of_pos hn', le_div_iff₀ hn', one_div, mul_comm, ← div_eq_mul_inv]
  rw [eq, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine cheb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  field_simp


omit [MeasurableSpace Ω] in
/-- The finite maximum makes the bound strict even for the supremum. -/
lemma good (hn : 0 < n) (hk : 2 ≤ K) (X : Fin n → Ω → ℝ) (ω : Ω)
    (h : ∀ i : Fin K, |share X ω (Iic (grid L K i)) - L.real (Iic (grid L K i))| < 1 / K ∧
        |share X ω (Iio (grid L K i)) - L.real (Iio (grid L K i))| < 1 / K) :
    (⨆ t : ℝ, |share X ω (Iic t) - cdf L t|) < 2 / K := by
  have : NeZero n := ⟨hn.ne'⟩
  have : IsProbabilityMeasure (sample X ω) := sample_prob X ω
  let d (i : Fin K) := max
    |share X ω (Iic (grid L K i)) - L.real (Iic (grid L K i))|
    |share X ω (Iio (grid L K i)) - L.real (Iio (grid L K i))|
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K)) d
    ⟨⟨1, hk⟩, Finset.mem_univ _⟩
  have hj0 : 0 ≤ d j := le_max_of_le_left (abs_nonneg _)
  have hjk : d j < 1 / K := max_lt (h j).1 (h j).2
  have hc : ∀ i : ℕ, 1 ≤ i → i < K →
      |cdf (sample X ω) (grid L K i) - cdf L (grid L K i)| ≤ d j ∧
      |left (sample X ω) (grid L K i) - left L (grid L K i)| ≤ d j := by
    intro i _ hi
    simp only [cdf_eq_real, left, sample_share X ω measurableSet_Iic,
      sample_share X ω measurableSet_Iio]
    exact max_le_iff.mp (hj ⟨i, hi⟩ (Finset.mem_univ _))
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (show 1 / (K:ℝ) + d j < 2 / K by linarith [show 2 / (K:ℝ) = 1 / K + 1 / K by ring])
  have ht := between L (sample X ω) hk hj0 hc t
  rwa [cdf_eq_real (sample X ω), sample_share X ω measurableSet_Iic] at ht


omit [IsProbabilityMeasure L] in
/-- The supremum over all thresholds is measurable because one can approach
every threshold from the right along rational numbers. -/
lemma measurable_sup (hn : 0 < n) {X : Fin n → Ω → ℝ} (m : ∀ i, Measurable (X i)) :
    Measurable fun ω => ⨆ t : ℝ, |share X ω (Iic t) - cdf L t| := by
  have : NeZero n := ⟨hn.ne'⟩
  have eq (ω : Ω) : (⨆ t : ℝ, |share X ω (Iic t) - cdf L t|) =
      ⨆ q : ℚ, |share X ω (Iic q) - cdf L q| := by
    have : IsProbabilityMeasure (sample X ω) := sample_prob X ω
    have he (t : ℝ) : share X ω (Iic t) = cdf (sample X ω) t := by
      rw [cdf_eq_real, sample_share X ω measurableSet_Iic]
    simp_rw [he]
    let f (t : ℝ) := |cdf (sample X ω) t - cdf L t|
    have hb : BddAbove (range fun q : ℚ => f q) := by
      refine ⟨Arche.Lessons.Statistics.Uniform.dist (sample X ω) L, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact Arche.Lessons.Statistics.Uniform.le_dist L (sample X ω) q
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      by_contra! h
      have ht : ContinuousWithinAt f (Ici t) t :=
        (((cdf (sample X ω)).right_continuous t).sub ((cdf L).right_continuous t)).abs
      obtain ⟨u, hu, htu⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (ht.eventually_const_lt h)
      obtain ⟨q, hq, hqu⟩ := exists_rat_btwn (show t < u from hu)
      exact (le_ciSup hb q).not_gt (htu ⟨hq.le, hqu⟩)
    · exact ciSup_le fun q => Arche.Lessons.Statistics.Uniform.le_dist L (sample X ω) q
  simp_rw [eq]
  refine Measurable.iSup fun q => continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
  have he : (fun ω => share X ω (Iic q)) = fun ω =>
      (∑ i, (Iic (q : ℝ)).indicator (fun _ => (1 : ℝ)) (X i ω)) / n := by
    funext ω
    simp [share, Set.indicator_apply]
  change Measurable fun ω => share X ω (Iic q)
  rw [he]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_Iic).comp (m i)).div_const _


/-- The extra slot i=0 is harmless. There are exactly K pairs of tests in
this union bound, and the interpolation needs only indices 1 through K−1. -/
theorem staircase_with_a_bound (hn : 0 < n) (hk : 2 ≤ K) {X : Fin n → Ω → ℝ}
    (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (law : ∀ i, P.map (X i) = L) :
    let E := {ω | 2 / (K : ℝ) ≤ ⨆ t : ℝ, |share X ω (Iic t) - cdf L t|}
    MeasurableSet E ∧ P.real E ≤ (K : ℝ)^3 / (2*n) := by
  refine ⟨measurableSet_le measurable_const (measurable_sup (L := L) hn m), ?_⟩
  let bad (A : Set ℝ) := {ω | 1 / (K : ℝ) ≤ |share X ω A - L.real A|}
  let B (i : Fin K) := bad (Iic (grid L K i)) ∪ bad (Iio (grid L K i))
  refine (measureReal_mono (μ := P) (s₂ := ⋃ i, B i) ?_).trans ?_
  · intro ω hω
    by_contra hnB
    refine (good (L := L) hn hk X ω (fun i => ?_)).not_ge hω
    exact ⟨lt_of_not_ge (fun h => hnB (mem_iUnion.mpr ⟨i, Or.inl h⟩)),
      lt_of_not_ge (fun h => hnB (mem_iUnion.mpr ⟨i, Or.inr h⟩))⟩
  · refine (measureReal_iUnion_fintype_le B).trans ?_
    have hb (i : Fin K) : P.real (B i) ≤ (K : ℝ)^2 / (4*n) + (K : ℝ)^2 / (4*n) :=
      (measureReal_union_le _ _).trans (add_le_add
        (single hn hk m ind law measurableSet_Iic) (single hn hk m ind law measurableSet_Iio))
    refine (Finset.sum_le_sum (fun i _ => hb i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Arche.Lessons.Astra.ClaimsStatistics1.Staircase

