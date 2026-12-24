import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Lusin

private lemma outer {A : Set ℝ} (ha : MeasurableSet A) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ U ⊇ A, IsOpen U ∧ volume (U \ A) < r := by
  obtain ⟨d, hd, sum⟩ := ENNReal.exists_pos_sum_of_countable' hr.ne' ℕ
  let B (n : ℕ) := A ∩ Icc (-(n : ℝ)) n
  have pick (n : ℕ) := (ha.inter (measurableSet_Icc (a := -(n : ℝ)) (b := n))).exists_isOpen_sdiff_lt
    (μ := volume) (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_lt_top.ne)
    (hd n).ne'
  choose U sub op _fin err using pick
  refine ⟨⋃ n, U n, ?_, isOpen_iUnion op, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, sub n ⟨hx, abs_le.mp hn⟩⟩
  · rw [iUnion_sdiff]
    exact (measure_iUnion_le _).trans_lt ((tsum_le_tsum fun n =>
      (measure_mono (show U n \ A ⊆ U n \ B n from fun _ h => ⟨h.1, fun k => h.2 k.1⟩)).trans (err n).le).trans_lt sum)

private lemma sandwich {A : Set ℝ} (ha : MeasurableSet A) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ F U, IsClosed F ∧ IsOpen U ∧ F ⊆ A ∧ A ⊆ U ∧ volume (U \ F) < r := by
  obtain ⟨U, au, u, eu⟩ := outer ha (ENNReal.half_pos hr.ne')
  obtain ⟨V, av, v, ev⟩ := outer ha.compl (ENNReal.half_pos hr.ne')
  refine ⟨Vᶜ, U, v.isClosed_compl, u, by grind, au, ?_⟩
  have sub : U \ Vᶜ ⊆ (U \ A) ∪ (V \ Aᶜ) := by grind
  exact (measure_mono sub).trans_lt ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add eu ev).trans_eq (ENNReal.add_halves r)))

/-- ana.measure.lusin.proof. Remove the open errors for all rational intervals. -/
theorem lusin (f : ℝ → ℝ) (h : ∀ t, MeasurableSet {x | t < f x})
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ F, IsClosed F ∧ volume Fᶜ < ε ∧ ContinuousOn f F := by
  have mf : Measurable f := measurable_of_Ioi h
  let I (p : ℚ × ℚ) := Ioo (p.1 : ℝ) (p.2 : ℝ)
  obtain ⟨d, hd, sum⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' (ℚ × ℚ)
  choose K U cl op left right err using fun p =>
    sandwich (mf (show MeasurableSet (I p) from measurableSet_Ioo)) (hd p)
  let W := ⋃ p, U p \ K p
  have wo : IsOpen W := isOpen_iUnion fun p => (op p).sdiff (cl p)
  have small : volume W < ε := (measure_iUnion_le _).trans_lt
    ((tsum_le_tsum fun p => (err p).le).trans_lt sum)
  have agree (p) : (f ⁻¹' I p) ∩ Wᶜ = U p ∩ Wᶜ := by
    refine Subset.antisymm (inter_subset_inter (right p) Subset.rfl) ?_
    rintro x ⟨hx, out⟩
    exact ⟨left p (Classical.byContradiction fun hn => out (mem_iUnion.mpr ⟨p, hx, hn⟩)), out⟩
  refine ⟨Wᶜ, wo.isClosed_compl, by simpa, ?_⟩
  intro x hx V hv
  obtain ⟨J, hj, hjx, sub⟩ := Real.isTopologicalBasis_Ioo_rat.mem_nhds_iff.mp hv
  simp only [mem_iUnion, mem_singleton_iff] at hj
  obtain ⟨a,b,_,rfl⟩ := hj
  have hu : x ∈ U (a,b) := right _ hjx
  apply mem_of_superset (inter_mem_nhdsWithin _ ((op _).mem_nhds hu))
  intro y hy
  exact sub (show y ∈ f ⁻¹' I (a,b) from
    (show y ∈ (f ⁻¹' I (a,b)) ∩ Wᶜ by rw [agree]; exact ⟨hy.2, hy.1⟩).1)


/-- ana.measure.lusin.proof, example from the statement. Continuity on the closed set
does not entail ambient continuity at any of its points. -/
theorem rationalExample :
    ∃ f : ℝ → ℝ, (∀ t, MeasurableSet {x | t < f x}) ∧ (∀ x, ¬ ContinuousAt f x) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ F, IsClosed F ∧ volume Fᶜ < ε ∧ ContinuousOn f F := by
  classical
  let Q := range (fun q : ℚ => (q : ℝ))
  let f := Q.indicator (fun _ => (1 : ℝ))
  have m : Measurable f := measurable_const.indicator (countable_range _).measurableSet
  have h (t) : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const m
  refine ⟨f,h,?_,fun _ => lusin f h⟩
  intro x cont
  obtain ⟨δ,hd,p⟩ := Metric.continuousAt_iff.mp cont (1/2) (by norm_num)
  have dense : Dense Q := Rat.denseRange_cast
  obtain ⟨a,ha,da⟩ := dense.exists_mem_open (Metric.isOpen_ball (x := x)) (Metric.nonempty_ball.mpr hd)
  obtain ⟨b,hb,db⟩ := dense_irrational.exists_mem_open (Metric.isOpen_ball (x := x)) (Metric.nonempty_ball.mpr hd)
  have fa : f a = 1 := indicator_of_mem ha _
  have fb : f b = 0 := indicator_of_notMem (show b ∉ Q from hb) _
  have le := dist_triangle (f a) (f x) (f b)
  rw [dist_comm (f x)] at le
  have bad := le.trans_lt (add_lt_add (p da) (p db))
  rw [fa,fb,Real.dist_eq] at bad
  norm_num at bad

end Arche.Lessons.MeasureTheory.Lusin
