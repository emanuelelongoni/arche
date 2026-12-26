import Arche.Lessons.Statistics.Glivenko

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Families

open _root_.MeasureTheory ProbabilityTheory Filter Topology Set
open Arche.Lessons.Statistics SharedB Glivenko
noncomputable section

variable {Ω : Type*}

def law : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Real.volume_Icc]

instance : NullSingletonClass law := by unfold law; infer_instance

def Works (X : ℕ → Ω → ℝ) (ω : Ω) (F : Set (Set ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A ∈ F, |proportion X n ω A - law.real A| < ε

def intervals : Set (Set ℝ) := {A | ∃ a b : ℝ, a ≤ b ∧ A = Icc a b}
def finiteSets : Set (Set ℝ) := {A | A.Finite ∧ A ⊆ Icc 0 1}
def opens : Set (Set ℝ) := {A | ∃ U, IsOpen U ∧ A = U ∩ Icc 0 1}

private lemma closed (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {a b : ℝ} (hab : a ≤ b) :
    ρ.real (Icc a b) = cdf ρ b - Uniform.left ρ a := by
  rw [cdf_eq_real, Uniform.left, ← measureReal_sdiff (Iio_subset_Iic hab) measurableSet_Iio]
  congr 1
  ext
  simp [and_comm]

variable {X : ℕ → Ω → ℝ} {ω : Ω}

private lemma finitePointwise (hi : Works X ω intervals) (A : Set ℝ) (ha : A.Finite) :
    Tendsto (fun n => proportion X n ω A) atTop (𝓝 (law.real A)) := by
  classical
  have hs (x : ℝ) : Tendsto (fun n => proportion X n ω {x}) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hi ε hε] with n hn
    simpa [Real.dist_eq, measureReal_def] using hn {x} ⟨x, x, le_rfl, (Icc_self x).symm⟩
  have hsum := tendsto_finsetSum ha.toFinset (fun x _ => hs x)
  rw [Finset.sum_const_zero] at hsum
  rw [measureReal_def, ha.measure_zero law, ENNReal.toReal_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold proportion; positivity) _ hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := choice_prob X m ω
  have h := measureReal_biUnion_finset_le (μ := choice X m ω) ha.toFinset (fun x => ({x} : Set ℝ))
  rw [← choice_real X m ω ha.measurableSet]
  simpa [choice_real X m ω (measurableSet_singleton _)] using h

private lemma fail (hw : ∀ i, X i ω ∈ Icc (0 : ℝ) 1) :
    ¬ Works X ω finiteSets ∧ ¬ Works X ω opens := by
  classical
  suffices h : ∀ F, (∀ A : Set ℝ, A.Finite → A ⊆ Icc 0 1 →
      ∃ B ∈ F, A ⊆ B ∧ law.real B < 1 / 2) → ¬ Works X ω F by
    constructor
    · exact h _ fun A ha hA => ⟨A, ⟨ha, hA⟩, Subset.rfl, by
        rw [measureReal_def, ha.measure_zero law]; norm_num⟩
    · apply h
      intro A ha hA
      obtain ⟨U, hU, ho, hm⟩ := A.exists_isOpen_lt_of_lt (μ := law) (ENNReal.ofReal (1 / 2))
        (by rw [ha.measure_zero law]; positivity)
      refine ⟨_, ⟨U, ho, rfl⟩, subset_inter hU hA, ?_⟩
      exact (measureReal_mono inter_subset_left).trans_lt
        (by rw [measureReal_def]; exact (ENNReal.lt_ofReal_iff_toReal_lt (by finiteness)).mp hm)
  intro F h hf
  obtain ⟨n, hn, hn'⟩ := ((hf (1 / 2) (by norm_num)).and (eventually_gt_atTop 0)).exists
  obtain ⟨B, hb, hB, hsmall⟩ := h _ ((Finset.range n).finite_toSet.image (fun i => X i ω))
    (image_subset_iff.mpr fun i _ => hw i)
  have he : proportion X n ω B = 1 := by
    rw [proportion, Finset.filter_true_of_mem (fun i hi => hB ⟨i, hi, rfl⟩),
      Finset.card_range, div_self (by positivity)]
  have he' := (abs_lt.mp (hn B hb)).2
  linarith

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma good (hX : Sample P law X) : ∀ᵐ ω ∂P, Works X ω intervals := by
  have pts : ∀ᵐ ω ∂P, ∀ t ∈ Uniform.points law,
      Tendsto (fun n => proportion X n ω (Iic t)) atTop (𝓝 (law.real (Iic t))) ∧
      Tendsto (fun n => proportion X n ω (Iio t)) atTop (𝓝 (law.real (Iio t))) := by
    rw [ae_ball_iff (Uniform.points_countable law)]
    exact fun _ _ => (single hX measurableSet_Iic).and (single hX measurableSet_Iio)
  filter_upwards [pts] with ω h
  have := choice_prob X (ω := ω)
  have u := Uniform.uniform_of_points law (fun n => choice X n ω) fun t ht => by
    simp only [cdf_eq_real, Uniform.left, choice_real X _ ω measurableSet_Iic,
      choice_real X _ ω measurableSet_Iio]
    exact ⟨(h t ht).1.comp (tendsto_add_atTop_nat 1), (h t ht).2.comp (tendsto_add_atTop_nat 1)⟩
  intro ε hε
  have ht := (u.eventually_lt_const (show 0 < ε / 2 by positivity))
  filter_upwards [eventually_gt_atTop 0, (tendsto_sub_atTop_nat 1).eventually ht] with m hm hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rintro _ ⟨a, b, hab, rfl⟩
  let ρ := choice X n ω
  have ha : |Uniform.left ρ a - Uniform.left law a| ≤ Uniform.dist ρ law :=
    le_of_tendsto (((Uniform.left_tendsto ρ a).sub (Uniform.left_tendsto law a)).abs)
      (Eventually.of_forall (Uniform.le_dist law ρ))
  rw [← choice_real X n ω measurableSet_Icc, closed _ hab, closed _ hab]
  have hb := Uniform.le_dist law ρ b
  change Uniform.dist ρ law < ε / 2 at hn
  change |cdf ρ b - Uniform.left ρ a - _| < ε
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]

theorem which_families (hX : Sample P law X) (A : Fin 10 → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) :
    ∀ᵐ ω ∂P, Works X ω intervals ∧ ¬ Works X ω finiteSets ∧
      Works X ω (range A) ∧ ¬ Works X ω opens ∧
      ∀ B : Set ℝ, B.Finite → Tendsto (fun n => proportion X n ω B) atTop (𝓝 (law.real B)) := by
  have support : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    apply ae_of_ae_map (hX.meas i).aemeasurable
    rw [hX.law]
    exact ae_restrict_mem measurableSet_Icc
  have ten : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => proportion X n ω (A i)) atTop
      (𝓝 (law.real (A i))) := ae_all_iff.mpr fun i => single hX (hA i)
  filter_upwards [support, good hX, ten] with ω hw hi ht
  exact ⟨hi, (fail hw).1, fun ε he => by
    have H := eventually_all.mpr fun i => Metric.tendsto_nhds.mp (ht i) ε he
    filter_upwards [H] with n hn
    rintro _ ⟨i, rfl⟩
    simpa [Real.dist_eq] using hn i, (fail hw).2, finitePointwise hi⟩

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Families
