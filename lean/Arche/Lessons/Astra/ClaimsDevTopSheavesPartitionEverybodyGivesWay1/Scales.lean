import Mathlib
import Arche.Lessons.Sheaves.Partition

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Scales

open TopologicalSpace Topology Filter

/-- Only the values on the indicated intersections and open sets are constrained. -/
theorem certificate {X : Type} [MetricSpace X] {m : ℕ} (U : Fin m → Opens X)
    (cover : ⨆ k, U k = ⊤) (c : Fin m → Fin m → X → ℝ)
    (hc : ∀ i j, ContinuousOn (c i j) ((U i : Set X) ∩ U j))
    (pos : ∀ i j x, x ∈ U i → x ∈ U j → 0 < c i j x)
    (law : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x) :
    ∃ b : Fin m → X → ℝ, (∀ i, ContinuousOn (b i) (U i)) ∧
      (∀ i x, x ∈ U i → 0 < b i x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → c i j x = b j x / b i x := by
  obtain ⟨w, hw, -, total, off⟩ := Sheaves.Partition.exists_weights cover
  let g (i : Fin m) (x : X) := ∑ k, w k x * Real.log (c k i x)
  have cont (i : Fin m) : ContinuousOn (g i) (U i) := by
    refine continuousOn_finsetSum _ fun k _ x hi => ?_
    apply ContinuousAt.continuousWithinAt
    by_cases hk : x ∈ U k
    · have h := (hc k i).continuousAt (((U k).isOpen.inter (U i).isOpen).mem_nhds ⟨hk,hi⟩)
      exact (hw k).continuousAt.mul (h.log (pos k i x hk hi).ne')
    · obtain ⟨V,hV,hzero⟩ := off k x hk
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [V.isOpen.mem_nhds hV] with y hy
      simp [hzero y hy]
  refine ⟨fun i x => Real.exp (g i x), fun i => Real.continuous_exp.comp_continuousOn (cont i),
    fun i x _ => Real.exp_pos _, ?_⟩
  intro i j x hi hj
  have diff : g j x - g i x = Real.log (c i j x) := by
    unfold g
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ k, w k x * Real.log (c i j x) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : x ∈ U k
        · rw [← law k i j x hk hi hj, Real.log_mul (pos k i x hk hi).ne' (pos i j x hi hj).ne']
          ring
        · obtain ⟨_,hV,hzero⟩ := off k x hk
          simp [hzero x hV]
      _ = _ := by rw [← Finset.sum_mul, total, one_mul]
  rw [← Real.exp_sub, diff, Real.exp_log (pos i j x hi hj)]

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay1.Scales
