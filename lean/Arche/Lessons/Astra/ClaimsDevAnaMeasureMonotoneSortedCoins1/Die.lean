import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! Sorted coins, m6. Throw indices start at zero and the six is face 5 of Fin 6. -/
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Die

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {Ω : Type*}

private lemma countLayers (E : ℕ → Set Ω) (ω : Ω) (k : ℕ)
    (h : ∀ n, ω ∈ E n ↔ n < k) :
    (∑' n, (E n).indicator (1 : Ω → ℝ≥0∞) ω) = k := by
  rw [tsum_eq_sum (s := range k) fun n hn =>
    Set.indicator_of_notMem (mt (h n).mp (mt mem_range.mpr hn)) _,
    sum_congr rfl fun n hn => Set.indicator_of_mem ((h n).mpr (mem_range.mp hn)) _]
  simp

/-- Need another throw after the first n. -/
def noSix (X : ℕ → Ω → Fin 6) (n : ℕ) : Set Ω :=
  ⋂ i ∈ range n, X i ⁻¹' ({5}ᶜ : Set (Fin 6))

def waiting (X : ℕ → Ω → Fin 6) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (noSix X n).indicator (1 : Ω → ℝ≥0∞) ω

private lemma mem_noSix (X : ℕ → Ω → Fin 6) (ω : Ω) (n : ℕ) :
    ω ∈ noSix X n ↔ ∀ i < n, X i ω ≠ 5 := by
  simp [noSix]

variable [MeasurableSpace Ω]

private lemma layers (μ : Measure Ω) (E : ℕ → Set Ω) (h : ∀ n, MeasurableSet (E n)) :
    (∫⁻ ω, ∑' n, (E n).indicator (1 : Ω → ℝ≥0∞) ω ∂μ) = ∑' n, μ (E n) := by
  rw [lintegral_tsum (fun n => (measurable_one.indicator (h n)).aemeasurable)]
  exact tsum_congr fun n => lintegral_indicator_one (h n)

theorem m6 :
    (∀ (μ : Measure Ω) (f : Ω → ℕ), Measurable f →
      (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) = ∑' n : ℕ, μ {ω | n + 1 ≤ f ω}) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Fin 6),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i j, μ (X i ⁻¹' {j}) = 1 / 6) →
      Measurable (waiting X) ∧
      (∀ ω k, (∀ i < k, X i ω ≠ 5) → X k ω = 5 → waiting X ω = ↑(k + 1)) ∧
      (∀ ω, (∀ i, X i ω ≠ 5) → waiting X ω = ∞) ∧
      (∀ n, μ (noSix X n) = (5 / 6) ^ n) ∧
      (∫⁻ ω, waiting X ω ∂μ) = 6) := by
  constructor
  · intro μ f hf
    let E := fun n : ℕ => {ω | n + 1 ≤ f ω}
    have h : ∀ n, MeasurableSet (E n) := fun n =>
      measurableSet_le measurable_const hf
    refine Eq.trans ?_ (layers μ E h)
    exact lintegral_congr fun ω => (countLayers E ω (f ω) fun _ => Iff.rfl).symm
  intro μ _ X hx hi hf
  have hm : ∀ n, MeasurableSet (noSix X n) := fun n =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurableSet_singleton _).compl.preimage (hx i))
  have miss : (1 : ℝ≥0∞) - 1 / 6 = 5 / 6 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
      ENNReal.toReal_sub_of_le (by simp) (by simp)]
    norm_num
  have hp (n : ℕ) : μ (noSix X n) = (5 / 6) ^ n := by
    unfold noSix
    rw [hi.measure_inter_preimage_eq_mul (range n)
      (sets := fun _ => ({5}ᶜ : Set (Fin 6))) (fun _ _ => (measurableSet_singleton _).compl)]
    simp only [Set.preimage_compl, measure_compl ((measurableSet_singleton _).preimage (hx _))
      (measure_ne_top μ _), hf, measure_univ, miss, prod_const, card_range]
  refine ⟨Measurable.tsum (fun n => measurable_one.indicator (hm n)), ?_, ?_, hp, ?_⟩
  · intro ω k before hit
    apply countLayers
    intro n
    rw [mem_noSix]
    constructor
    · exact fun h => Nat.lt_succ_of_le (le_of_not_gt fun hk => h k hk hit)
    · exact fun h i hi' => before i (lt_of_lt_of_le hi' (Nat.le_of_lt_succ h))
  · intro ω h
    have h' (n : ℕ) := (mem_noSix X ω n).mpr fun i _ => h i
    simp only [waiting, Set.indicator_of_mem (h' _), Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · unfold waiting
    rw [layers μ _ hm]
    simp_rw [hp]
    have sixth : (1 : ℝ≥0∞) - 5 / 6 = 1 / 6 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
        ENNReal.toReal_sub_of_le (ENNReal.div_le_iff (by norm_num) (by simp) |>.mpr
          (by norm_num)) (by simp)]
      norm_num
    rw [ENNReal.tsum_geometric, sixth, one_div, inv_inv]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Die
