import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.Continuity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.continuity.proof (a). -/
theorem below {A : ℕ → Set X} (h : ∀ i, MeasurableSet (A i)) (inc : Monotone A) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) := by
  let B := disjointed A
  have first : B 0 = A 0 := disjointed_zero A
  have step (n : ℕ) : B (n+1) = A (n+1) \ A n :=
    inc.disjointed_succ (not_isMax n)
  have hd := disjoint_disjointed A
  have hm := MeasurableSet.disjointed h
  have partialSum (n : ℕ) :
      ∑ i ∈ Finset.range (n+1), μ (B i) = μ (A n) := by
    rw [← measure_biUnion_finset (hd.set_pairwise _) (fun i _ => hm i),
      biUnion_range_succ_disjointed, inc.partialSups_eq]
  rw [← iUnion_disjointed (f := A), measure_iUnion hd hm]
  simpa only [partialSum] using
    (CompleteLattice.summable (f := fun i => μ (B i))).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1) |>.congr' (Eventually.of_forall partialSum)

/-- ana.measure.continuity.proof (b). -/
theorem above {A : ℕ → Set X} (h : ∀ i, MeasurableSet (A i)) (dec : Antitone A)
    (fin : μ (A 0) ≠ ∞) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) := by
  have diff := below (μ := μ) (A := fun n => A 0 \ A n)
    (fun n => (h 0).diff (h n)) (fun _ _ hij => fun _ hx => ⟨hx.1, fun hn => hx.2 (dec hij hn)⟩)
  rw [← Set.sdiff_iInter] at diff
  have recover (s : Set X) (hs : MeasurableSet s) (sub : s ⊆ A 0) :
      μ (A 0) - μ (A 0 \ s) = μ s := by
    rw [measure_sdiff sub hs.nullMeasurableSet (ne_top_of_le_ne_top fin (measure_mono sub)),
      ENNReal.sub_sub_cancel fin (measure_mono sub)]
  have t := ENNReal.Tendsto.sub tendsto_const_nhds diff (Or.inl fin)
  rw [recover _ (.iInter h) (iInter_subset A 0)] at t
  exact t.congr' (Eventually.of_forall fun n => recover _ (h n) (dec (Nat.zero_le n)))

/-- ana.measure.continuity.proof (c). -/
theorem subadd (μ : Measure X) {A : ℕ → Set X} (h : ∀ i, MeasurableSet (A i)) :
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) := by
  let C := fun n => ⋃ i ∈ Finset.range n, A i
  have bound (n) : μ (C n) ≤ ∑ i ∈ Finset.range n, μ (A i) := by
    induction n with
    | zero => simp [C]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_comm _ (μ (A n))]
      have eq : C (n+1) = A n ∪ C n := by
        unfold C
        rw [Finset.range_add_one]
        ext x
        simp only [mem_iUnion, Finset.mem_insert, mem_union]
        grind
      rw [eq]
      exact (measure_union_le _ _).trans (add_le_add le_rfl ih)
  have inc : Monotone C := fun _ _ hij =>
    biUnion_subset_biUnion_left (Finset.range_mono hij)
  have t := below (μ := μ) (A := C)
    (fun _ => .iUnion fun i => .iUnion fun _ => h i) inc
  have eq : (⋃ n, C n) = ⋃ n, A n := by
    ext x
    simp [C]
    exact ⟨fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i+1, i, by omega, hi⟩⟩
  rw [eq] at t
  exact le_of_tendsto_of_tendsto t CompleteLattice.summable.hasSum.tendsto_sum_nat
    (Eventually.of_forall bound)

/-- ana.measure.continuity.proof, all three conclusions for the same sequence. -/
theorem continuity (μ : Measure X) {A : ℕ → Set X} (h : ∀ i, MeasurableSet (A i)) :
    (Monotone A → Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋃ n, A n)))) ∧
    (Antitone A → μ (A 0) ≠ ∞ →
      Tendsto (fun n => μ (A n)) atTop (𝓝 (μ (⋂ n, A n)))) ∧
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) :=
  ⟨below h, above h, subadd μ h⟩

end Arche.Lessons.MeasureTheory.Continuity
