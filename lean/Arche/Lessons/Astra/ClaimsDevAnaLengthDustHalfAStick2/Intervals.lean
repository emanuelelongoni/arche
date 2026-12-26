import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Intervals

open Set Filter MeasureTheory Topology
open scoped ENNReal

theorem finite_and_endless {ι : Type*} [Finite ι] (a b : ι → ℝ)
    (h : Icc (0:ℝ) 1 ∩ range Rat.cast ⊆ ⋃ i, Icc (a i) (b i)) :
    Icc (0:ℝ) 1 ⊆ ⋃ i, Icc (a i) (b i) := by
  have hh := closure_minimal h (isClosed_iUnion_of_finite fun _ => isClosed_Icc)
  have nt : (Icc (0:ℝ) 1).Nontrivial :=
    ⟨0,left_mem_Icc.mpr zero_le_one,1,right_mem_Icc.mpr zero_le_one,zero_ne_one⟩
  rwa [closure_ordConnected_inter_rat ordConnected_Icc nt, isClosed_Icc.closure_eq] at hh

theorem countable_failure :
    Icc (0:ℝ) 1 ∩ range Rat.cast ⊆ ⋃ q : ℚ, Icc (q:ℝ) q ∧
    ¬ Icc (0:ℝ) 1 ⊆ ⋃ q : ℚ, Icc (q:ℝ) q := by
  constructor
  · rintro _ ⟨_,q,rfl⟩
    exact mem_iUnion.mpr ⟨q,le_rfl,le_rfl⟩
  · intro h
    obtain ⟨x,hx,hi⟩ := exists_irrational_btwn (zero_lt_one : (0:ℝ) < 1)
    obtain ⟨q,hq⟩ := mem_iUnion.mp (h ⟨hi.1.le,hi.2.le⟩)
    exact hx ⟨q,le_antisymm hq.1 hq.2⟩

theorem shrinking :
    (∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
      ((∀ n, A n ⊆ Icc 0 1) ∨ volume (A 99) ≠ ∞ ∨ (∃ n, volume (A n) ≠ ∞)) →
      Tendsto (fun n => volume (A n)) atTop (𝓝 0)) ∧
    ∃ A : ℕ → Set ℝ, (∀ n, IsClosed (A n)) ∧ Antitone A ∧ (⋂ n, A n) = ∅ ∧
      (∀ n, volume (A n) = ∞) ∧ ¬ Tendsto (fun n => volume (A n)) atTop (𝓝 0) := by
  constructor
  · intro A hm ha he hh
    have fin : ∃ n, volume (A n) ≠ ∞ := by
      rcases hh with h|h|h
      · exact ⟨0, ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (h 0))⟩
      · exact ⟨99,h⟩
      · exact h
    simpa [he, Function.comp_def] using tendsto_measure_iInter_atTop
      (fun i => (hm i).nullMeasurableSet) ha fin
  · refine ⟨fun n => Ici (n:ℝ), fun _ => isClosed_Ici,
      fun i j h => Ici_subset_Ici.mpr (Nat.cast_le.mpr h), ?_, fun _ => Real.volume_Ici, ?_⟩
    · apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact hn.not_ge (mem_iInter.mp hx n)
    · simp only [Real.volume_Ici]
      intro h
      exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Intervals
