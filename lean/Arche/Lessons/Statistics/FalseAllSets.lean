import Arche.Lessons.Statistics.Glivenko
import Mathlib.Probability.HasLawExists

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Statistics.FalseAllSets
open SharedB Glivenko

/-- The greatest error of the proportions over all Borel sets. -/
def error {Ω : Type*} (X : ℕ → Ω → ℝ) (L : Measure ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ A : {A : Set ℝ // MeasurableSet A}, |proportion X n ω A - L.real A|

/-- The claim: the proportions converge uniformly for all Borel sets. -/
def Claim : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L : Measure ℝ)
    (X : ℕ → Ω → ℝ), Sample P L X → ∀ᵐ ω ∂P, Tendsto (fun n => error X L n ω) atTop (𝓝 0)

/-- The uniform law on `[0,1]`. -/
def U : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

/-- The set of the first `n` observations contains all of them and has probability zero. -/
lemma adapted {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    MeasurableSet ((fun i => X i ω) '' (Finset.range n : Set ℕ)) ∧
    U ((fun i => X i ω) '' (Finset.range n : Set ℕ)) = 0 ∧
    proportion X n ω ((fun i => X i ω) '' (Finset.range n : Set ℕ)) = 1 := by
  classical
  have fin : ((fun i => X i ω) '' (Finset.range n : Set ℕ)).Finite :=
    (Finset.finite_toSet _).image _
  refine ⟨fin.measurableSet, ?_, ?_⟩
  · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (fin.measure_zero _)
  · rw [proportion, Finset.filter_true_of_mem fun i hi => mem_image_of_mem _ hi,
      Finset.card_range, div_self (by positivity)]

lemma proportion_mem {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (A : Set ℝ) :
    proportion X n ω A ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold proportion; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- For every outcome and every positive `n` the greatest error is at least one. -/
lemma large {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : 1 ≤ error X U n ω := by
  obtain ⟨a, b, c⟩ := adapted X hn ω
  have bd : BddAbove (range fun A : {A : Set ℝ // MeasurableSet A} =>
      |proportion X n ω A - U.real A|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    have p := proportion_mem X n ω A
    exact abs_le.mpr ⟨by linarith [p.1, measureReal_le_one (μ := U) (s := (A : Set ℝ))],
      by linarith [p.2, measureReal_nonneg (μ := U) (s := (A : Set ℝ))]⟩
  have := le_ciSup bd ⟨_, a⟩
  simp only [c, measureReal_def, b, ENNReal.toReal_zero, sub_zero, abs_one] at this
  exact this

/-- prob.statistics.false-all-sets.witness. For uniform observations the greatest error is at
least one at every outcome, so the claim is false. The last two parts are the true statements:
convergence for one fixed Borel set, and uniform convergence for half-lines. -/
theorem witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), Sample P U X) ∧
    (∀ {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ), 1 ≤ n → ∀ ω, 1 ≤ error X U n ω) ∧
    ¬ Claim ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L : Measure ℝ)
      [IsProbabilityMeasure L] (X : ℕ → Ω → ℝ), Sample P L X →
      (∀ A, MeasurableSet A →
        ∀ᵐ ω ∂P, Tendsto (fun n => proportion X n ω A) atTop (𝓝 (L.real A))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ t, |proportion X n ω (Iic t) - L.real (Iic t)|)
        atTop (𝓝 0)) := by
  have ex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ), Sample P U X := by
    obtain ⟨Ω, i, P, X, m, l, ind, pr⟩ := exists_iid ℕ U
    exact ⟨Ω, i, P, pr, X, m, ind, fun i => (l i).map_eq⟩
  refine ⟨ex, fun X n hn ω => large X hn ω, fun claim => ?_, fun P _ L _ X hX =>
    ⟨fun A hA => single hX hA, ?_⟩⟩
  · obtain ⟨Ω, i, P, pr, X, hX⟩ := ex
    obtain ⟨ω, h⟩ := (claim P U X hX).exists
    have := ge_of_tendsto h (eventually_atTop.mpr ⟨1, fun n hn => large X hn ω⟩)
    norm_num at this
  · have F (i : ℕ) (t : ℝ) : P.real {ω | X i ω ≤ t} = L.real (Iic t) := by
      rw [← hX.law i, map_measureReal_apply (hX.meas i) measurableSet_Iic]; rfl
    filter_upwards [glivenko hX.meas hX.indep fun i t => by rw [F, F]] with ω h
    refine h.congr fun n => iSup_congr fun t => ?_
    rw [F, proportion, empirical]
    simp only [mem_Iic]

end Arche.Lessons.Statistics.FalseAllSets
