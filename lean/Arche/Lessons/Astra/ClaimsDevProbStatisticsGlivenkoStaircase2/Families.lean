import Arche.Lessons.Statistics.Glivenko

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Families

open MeasureTheory ProbabilityTheory Filter Topology Set
open Arche.Lessons.Statistics SharedB Glivenko
noncomputable section

variable {Ω : Type*}

def law : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure law := by
  constructor
  simp [law, Real.volume_Icc]

instance : NoAtoms law := by unfold law; infer_instance

def Works (X : ℕ → Ω → ℝ) (ω : Ω) (F : Set (Set ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A ∈ F, |proportion X n ω A - law.real A| < ε

def intervals : Set (Set ℝ) := {A | ∃ a b : ℝ, a ≤ b ∧ A = Icc a b}
def finiteSets : Set (Set ℝ) := {A | A.Finite ∧ A ⊆ Icc 0 1}
def opens : Set (Set ℝ) := {A | ∃ U, IsOpen U ∧ A = U ∩ Icc 0 1}

private lemma closed (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {a b : ℝ} (hab : a ≤ b) :
    ρ.real (Icc a b) = cdf ρ b - Uniform.left ρ a := by
  rw [cdf_eq_real, Uniform.left, ← measureReal_sdiff (Iio_subset_Iic.mpr hab) measurableSet_Iio]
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
  letI := choice_prob X m ω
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
