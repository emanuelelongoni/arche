import Arche.Lessons.Next.N14Return.Words
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The mean wait (`ana.recurrence.mean-wait`), a theorem of Kac. -/

namespace Arche.Lessons.Next.N14Return.MeanWait

open MeasureTheory Set Filter Words
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- The points outside `A` at the times `0, …, n-1`. -/
def outside (T : X → X) (A : Set X) (n : ℕ) : Set X := {x | ∀ i < n, T^[i] x ∉ A}

/-- `b_n`: the measure of the points outside `A` at the times `0, …, n-1`. -/
noncomputable def b (μ : Measure X) (T : X → X) (A : Set X) (n : ℕ) : ℝ≥0∞ := μ (outside T A n)

/-- `a_n`: the measure of the points of `A` with a return time larger than `n`. -/
noncomputable def a (μ : Measure X) (T : X → X) (A : Set X) (n : ℕ) : ℝ≥0∞ :=
  μ (A ∩ {x | (n : ℕ∞) < retTime T A x})

theorem measurableSet_outside (hT : Measurable T) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (outside T A n) := by
  simp only [outside, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hT.iterate i hA).compl

/-- Step 1. `b_n = a_n + b_{n+1}`. The set `W` is `T⁻¹` of the set that defines `b_n`. -/
theorem step1 (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (n : ℕ) :
    b μ T A n = a μ T A n + b μ T A (n + 1) := by
  let W : Set X := {x | (n : ℕ∞) < retTime T A x}
  have hW : W = T ⁻¹' outside T A n := by
    ext x
    simp only [W, mem_ofPred_eq, lt_retTime, outside, mem_preimage, ← Function.iterate_succ_apply]
    exact ⟨fun H i hi => H (i + 1) (by omega) (by omega), fun H i h1 h2 => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact H j (by omega)⟩
  have hin : W ∩ A = A ∩ {x | (n : ℕ∞) < retTime T A x} := inter_comm _ _
  have hout : W \ A = outside T A (n + 1) := by
    ext x
    simp only [W, Set.mem_sdiff, mem_ofPred_eq, lt_retTime, outside]
    constructor
    · rintro ⟨H, hx⟩ i hi
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · exact hx
      · exact H i hp (by omega)
    · intro H
      exact ⟨fun i _ hi => H i (by omega), H 0 (by omega)⟩
  calc b μ T A n = μ W := by
        rw [hW, h.measure_preimage (measurableSet_outside h.measurable hA n).nullMeasurableSet, b]
    _ = μ (W ∩ A) + μ (W \ A) := (measure_inter_add_sdiff W hA).symm
    _ = a μ T A n + b μ T A (n + 1) := by rw [hin, hout, a, b]

/-- The telescoping sum: `a_0 + ⋯ + a_{n-1} + b_n = b_0`, started at any `m`. -/
theorem telescope (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) (m n : ℕ) :
    ∑ i ∈ Finset.range n, a μ T A (m + i) + b μ T A (m + n) = b μ T A m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← add_assoc m, ← step1 h hA, ih]

/-- `b_n` tends to the measure of the points that never visit `A`. -/
theorem b_tendsto [IsFiniteMeasure μ] (hT : Measurable T) (hA : MeasurableSet A) :
    Tendsto (b μ T A) atTop (𝓝 (μ (visitors T A)ᶜ)) := by
  have hI : (visitors T A)ᶜ = ⋂ n, outside T A n := by
    ext x
    simp only [mem_compl_iff, mem_visitors, not_exists, mem_iInter, outside, mem_ofPred_eq]
    exact ⟨fun H n i _ => H i, fun H i => H (i + 1) i (by omega)⟩
  rw [hI]
  exact tendsto_measure_iInter_atTop
    (fun n => (measurableSet_outside hT hA n).nullMeasurableSet)
    (fun m n hmn x hx i hi => hx i (lt_of_lt_of_le hi hmn)) ⟨0, measure_ne_top _ _⟩

/-- The sum of all `a_i` with `i ≥ m`, and the points that never visit `A`, make up `b_m`. -/
theorem tail_sum [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (m : ℕ) : ∑' i, a μ T A (m + i) + μ (visitors T A)ᶜ = b μ T A m := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, a μ T A (m + i) + b μ T A (m + n)) atTop
      (𝓝 (∑' i, a μ T A (m + i) + μ (visitors T A)ᶜ)) :=
    CompleteLattice.summable.hasSum.tendsto_sum_nat.add
      ((b_tendsto h.measurable hA).comp (tendsto_add_atTop_nat m |>.congr fun n => add_comm n m))
  simp only [telescope h hA] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- Step 2. The sum of all `a_n` is the measure of the points that visit `A`. -/
theorem step2 [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∑' n, a μ T A n = μ (visitors T A) := by
  have h0 : b μ T A 0 = μ univ := by simp [b, outside]
  have h1 := tail_sum h hA 0
  simp only [zero_add] at h1
  rw [h0, ← measure_add_measure_compl (measurableSet_visitors h.measurable hA)] at h1
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 h1

/-- Step 3. The sum of all `a_n` is the integral of the return time over `A`. -/
theorem step3 (hT : Measurable T) (hA : MeasurableSet A) :
    ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ∂μ = ∑' n, a μ T A n := by
  rw [lintegral_time _ (measurableSet_lt_retTime hT hA)]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_apply (measurableSet_lt_retTime hT hA n), inter_comm, a]

/-- `ana.recurrence.mean-wait.proof`. The second part is the mean of `r_A` over `A`. -/
theorem mean_wait [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ∂μ = μ (⋃ n : ℕ, T^[n] ⁻¹' A) ∧
    (μ univ = 1 → 0 < μ A → (∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) →
      (μ A)⁻¹ * ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ∂μ = (μ A)⁻¹) := by
  have h1 : ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ∂μ = μ (⋃ n : ℕ, T^[n] ⁻¹' A) :=
    (step3 h.measurable hA).trans (step2 h hA)
  refine ⟨h1, fun hμ _ hv => ?_⟩
  have h2 : μ (⋃ n : ℕ, T^[n] ⁻¹' A) = μ univ :=
    measure_congr (eventuallyEqSet_univ.2 (hv.mono fun x hx => mem_visitors.2 hx))
  rw [h1, h2, hμ, mul_one]

/-- The remark: the sum is finite, `a_n → 0`, and almost every point of `A` returns to `A`. -/
theorem first_half_of_poincare [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) :
    ∑' n, a μ T A n < ⊤ ∧ Tendsto (a μ T A) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, x ∈ A → retTime T A x < ⊤ := by
  have hfin : ∑' n, a μ T A n < ⊤ := step2 h hA ▸ measure_lt_top _ _
  refine ⟨hfin, ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne, ?_⟩
  rw [← ae_restrict_iff' hA]
  rw [← step3 h.measurable hA] at hfin
  filter_upwards [ae_lt_top (measurable_retTime h.measurable hA) hfin.ne] with x hx
  simpa using hx

end Arche.Lessons.Next.N14Return.MeanWait
