import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Additive

/-- x.ana.measure.additive.solution. The level sets yield a bounded neighbourhood. -/
theorem additive (f : ℝ → ℝ) (add : ∀ x y, f (x+y) = f x + f y)
    (h : ∀ t, MeasurableSet {x | t < f x}) (x : ℝ) : f x = f 1 * x := by
  let g : ℝ →+ ℝ := { toFun := f, map_add' := add, map_zero' := by
                       have := add 0 0
                       simp at this
                       exact this }
  have mf : Measurable f := measurable_of_Ioi h
  let A (n : ℕ) := {y | |f y| ≤ (n : ℝ)}
  have ma (n) : MeasurableSet (A n) := measurableSet_le mf.abs measurable_const
  have cover : (⋃ n, A n) = univ := eq_univ_of_forall fun y =>
    mem_iUnion.mpr (exists_nat_ge |f y|)
  obtain ⟨n, hn⟩ : ∃ n, 0 < volume (A n) := by
    by_contra! bad
    have hz := measure_iUnion_null (μ := volume) (fun n => nonpos_iff_eq_zero.mp (bad n))
    rw [cover] at hz
    simp at hz
  have near := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ (ma n) hn
  have bound : g '' (A n - A n) ⊆ Metric.closedBall 0 (2 * (n : ℝ)) := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, map_sub]
    exact (abs_sub _ _).trans ((add_le_add (show |g a| ≤ (n : ℝ) from ha)
      (show |g b| ≤ (n : ℝ) from hb)).trans (by linarith))
  have cont := g.continuous_of_isBounded_nhds_zero near (Metric.isBounded_closedBall.subset bound)
  have lin := (g.toRealLinearMap cont).map_smul x (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, one_mul, mul_comm x] using! lin

end Arche.Lessons.MeasureTheory.Additive
