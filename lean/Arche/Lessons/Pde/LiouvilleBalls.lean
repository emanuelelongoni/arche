import Mathlib
import Arche.Lessons.Pde.MeanValue
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.LiouvilleBalls
open Arche.Lessons.Pde.MeanValue

/-- ana.pde.liouville.proof-by-two-balls. Compare nested balls and exchange centres. -/
theorem liouville {n : ℕ} (hn : 2 ≤ n) {u : E n → ℝ} (hu : harmonic u)
    (hb : BddBelow (range u)) : ∀ x y, u x = u y := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨c,hc⟩ := hb
  let v := fun z => u z - c
  have hv : harmonic v := shift hu c
  have pos (z) : 0 ≤ v z := sub_nonneg.mpr (hc (mem_range_self z))
  have vol : 0 < volume.real (B n) := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have compare (x y : E n) : v x ≤ v y := by
    let d := dist x y
    have nd : 0 ≤ d := dist_nonneg
    have bound (R : ℝ) (hR : 0 < R) : v x ≤ (1+d/R)^n * v y := by
      have inc : ball x R ⊆ ball y (R+d) := by
        intro z hz
        exact (dist_triangle z x y).trans_lt (add_lt_add_left (mem_ball.mp hz) _)
      have int : IntegrableOn v (ball y (R+d)) :=
        (hv.1.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have a := setIntegral_mono_set int (Eventually.of_forall pos) (Eventually.of_forall inc)
      rw [ballMean hv x hR, ballMean hv y (by positivity)] at a
      apply le_of_mul_le_mul_left _ (show 0 < R^n * volume.real (B n) by positivity)
      rw [mul_assoc]
      refine a.trans_eq ?_
      rw [show 1+d/R = (R+d)/R by field_simp,div_pow]
      field_simp
    have lim : Tendsto (fun R : ℝ => (1+d/R)^n * v y) atTop (𝓝 (v y)) := by
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := d)).div_atTop tendsto_id)).pow n).mul_const (v y)
    exact ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun R h => bound R h)
  intro x y
  exact sub_left_inj.mp (le_antisymm (compare x y) (compare y x))

end Arche.Lessons.Pde.LiouvilleBalls
