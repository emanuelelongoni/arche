import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The worth of the part `[0,t]` of a cake `[0,1]` is a continuous function of `t`. -/

namespace Arche.Lessons.Cooperation.CakeShared
open MeasureTheory Set Filter Topology unitInterval

variable (μ : Measure I) [IsFiniteMeasure μ]

/-- `F(t) - F(s) = μ((s,t])` for `s ≤ t`. -/
lemma worth_diff {s t : I} (h : s ≤ t) :
    μ.real (Iic t) = μ.real (Iic s) + μ.real (Ioc s t) := by
  rw [← measureReal_union (by
    rw [Set.disjoint_left]; intro x hx hy; exact absurd hy.1 (not_lt.mpr hx)) measurableSet_Ioc,
    Iic_union_Ioc_eq_Iic h]

/-- If `t` decreases to `s`, the sets `(s,t]` decrease to the empty set. -/
lemma right_piece (s : I) : Tendsto (fun t => μ.real (Ioc s t)) (𝓝[>] s) (𝓝 0) := by
  rcases eq_or_ne s 1 with rfl | hs
  · have : Ioi (1 : I) = ∅ := by ext x; simp [unitInterval.le_one']
    rw [this, nhdsWithin_empty]; exact tendsto_bot
  have key := tendsto_measure_biInter_gt (μ := μ) (s := fun t => Ioc s t) (a := s)
    (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
    (fun i j _ h => Ioc_subset_Ioc_right h)
    ⟨1, lt_of_le_of_ne s.2.2 hs, measure_ne_top _ _⟩
  have empty : (⋂ r > s, Ioc s r) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    simp only [mem_iInter] at hx
    have h1 := (hx 1 (lt_of_le_of_ne s.2.2 hs)).1
    obtain ⟨y, h2, h3⟩ := exists_between h1
    exact absurd (hx y h2).2 (not_le.mpr h3)
  rw [empty, measure_empty] at key
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key

variable [NullSingletonClass μ]

/-- If `s` increases to `t`, the sets `(s,t]` decrease to `{t}`, which has the measure `0`. -/
lemma left_piece (t : I) : Tendsto (fun s => μ.real (Ioc s t)) (𝓝[<] t) (𝓝 0) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : Iio (0 : I) = ∅ := by ext x; simp
    rw [this, nhdsWithin_empty]; exact tendsto_bot
  have pos : (0 : I) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  have key := tendsto_measure_biInter_gt (ι := Iᵒᵈ) (μ := μ)
    (s := fun s => Ioc (OrderDual.ofDual s) t) (a := OrderDual.toDual t)
    (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
    (fun i j _ h => Ioc_subset_Ioc_left h)
    ⟨OrderDual.toDual 0, pos, measure_ne_top _ _⟩
  have single : (⋂ r > OrderDual.toDual t, Ioc (OrderDual.ofDual r) t) = {t} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      refine le_antisymm (hx (OrderDual.toDual 0) pos).2 ?_
      by_contra h
      exact absurd (hx (OrderDual.toDual x) (not_le.mp h)).1 (lt_irrefl _)
    · rintro rfl r hr
      exact ⟨hr, le_rfl⟩
  rw [single, measure_singleton] at key
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key

/-- The worth of `[0,t]` is a continuous function of `t`. -/
theorem worth_continuous : Continuous fun t : I => μ.real (Iic t) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have h := (tendsto_const_nhds (x := μ.real (Iic s))).sub (left_piece μ s)
    rw [sub_zero] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [worth_diff μ (le_of_lt ht)]; ring
  · have h := (tendsto_const_nhds (x := μ.real (Iic s))).add (right_piece μ s)
    rw [add_zero] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (worth_diff μ (le_of_lt ht)).symm

/-- Shares without envy that cover the cake are worth at least a third each. The envy is compared
as real numbers in the hypothesis and as values of the measures in the conclusion. -/
lemma without_envy {ν : Fin 3 → Measure I} (total : ∀ i, ν i univ = 1) {A : Fin 3 → Set I}
    (cover : (⋃ i, A i) = univ) (good : ∀ i j, (ν i).real (A j) ≤ (ν i).real (A i)) :
    (∀ i j, ν i (A j) ≤ ν i (A i)) ∧ ∀ i, 1 / 3 ≤ (ν i).real (A i) := by
  have : ∀ i, IsFiniteMeasure (ν i) := fun i => ⟨by rw [total i]; exact ENNReal.one_lt_top⟩
  refine ⟨fun i j => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (good i j), fun i => ?_⟩
  have h : (ν i).real (⋃ j, A j) ≤ ∑ j, (ν i).real (A j) := measureReal_iUnion_fintype_le A
  rw [cover, measureReal_def, total i, ENNReal.toReal_one, Fin.sum_univ_three] at h
  have := good i 0
  have := good i 1
  have := good i 2
  linarith

end Arche.Lessons.Cooperation.CakeShared
