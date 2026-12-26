import Arche.Lessons.Next.N14Return.MeanWait

/-! The number of pieces is the mean wait (`ana.recurrence.own-piece`). -/

namespace Arche.Lessons.Next.N14Return.OwnPiece

open MeasureTheory Set Function Words
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Numbers `v i ≤ 1` have the sum `k` exactly if all of them are `1`. -/
theorem sum_eq_card_iff {ι : Type*} [Fintype ι] {v : ι → ℝ≥0∞} (hv : ∀ i, v i ≤ 1) :
    ∑ i, v i = Fintype.card ι ↔ ∀ i, v i = 1 := by
  constructor
  · intro hs i
    have h1 : ∑ i, (1 - v i) + ∑ i, v i = 0 + ∑ i, v i := by
      rw [← Finset.sum_add_distrib, zero_add, hs]
      simp [tsub_add_cancel_of_le (hv _)]
    have h2 : ∑ i, (1 - v i) = 0 :=
      (ENNReal.add_left_inj (by rw [hs]; exact ENNReal.natCast_ne_top _)).1 h1
    have h3 := (Finset.sum_eq_zero_iff.1 h2) i (Finset.mem_univ i)
    exact le_antisymm (hv i) (tsub_eq_zero_iff_le.1 h3)
  · intro h
    simp [h]

/-- `ana.recurrence.own-piece.proof`. The pieces are `A i`, for `i` in a finite set `ι` of `k`
elements, and `R` is the return time to the own piece. -/
theorem own_piece [IsProbabilityMeasure μ] (h : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (hU : ⋃ i, A i = univ)
    {R : X → ℕ∞} (hR : ∀ i, ∀ x ∈ A i, R x = retTime T (A i) x) :
    ∫⁻ x, (R x : ℝ≥0∞) ∂μ ≤ Fintype.card ι ∧
    (∫⁻ x, (R x : ℝ≥0∞) ∂μ = Fintype.card ι ↔
      ∀ᵐ x ∂μ, ∀ i, ∃ n : ℕ, T^[n] x ∈ A i) := by
  have hsum : ∫⁻ x, (R x : ℝ≥0∞) ∂μ = ∑ i, μ (visitors T (A i)) :=
    calc ∫⁻ x, (R x : ℝ≥0∞) ∂μ = ∫⁻ x in ⋃ i, A i, (R x : ℝ≥0∞) ∂μ := by
          rw [hU, Measure.restrict_univ]
      _ = ∑ i, ∫⁻ x in A i, (R x : ℝ≥0∞) ∂μ := by
          rw [lintegral_iUnion hA hd, tsum_fintype]
      _ = ∑ i, ∫⁻ x in A i, (retTime T (A i) x : ℝ≥0∞) ∂μ :=
          Finset.sum_congr rfl fun i _ =>
            setLIntegral_congr_fun (hA i) fun x hx => by simp only [hR i x hx]
      _ = ∑ i, μ (visitors T (A i)) :=
          Finset.sum_congr rfl fun i _ => (MeanWait.mean_wait h (hA i)).1
  have hle : ∀ i, μ (visitors T (A i)) ≤ 1 := fun i => prob_le_one
  rw [hsum]
  refine ⟨?_, ?_⟩
  · calc ∑ i, μ (visitors T (A i)) ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => hle i
      _ = Fintype.card ι := by simp
  · rw [sum_eq_card_iff hle, ae_all_iff]
    refine forall_congr' fun i => ?_
    rw [← mem_ae_iff_prob_eq_one (measurableSet_visitors h.measurable (hA i))]
    simp only [Filter.Eventually, ← mem_visitors]
    rfl

end Arche.Lessons.Next.N14Return.OwnPiece
