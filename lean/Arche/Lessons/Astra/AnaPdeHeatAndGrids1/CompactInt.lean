import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} {s : Set Y} {F : X → Y → ℝ}

theorem under (hs : IsCompact s) (hm : μ s ≠ ⊤)
    (h : ContDiff ℝ ∞ (uncurry F)) (x v : X) :
    fderiv ℝ (fun z => ∫ y in s, F z y ∂μ) x v =
      ∫ y in s, fderiv ℝ (fun z => F z y) x v ∂μ := by
  have sm : ContDiff ℝ 1 (uncurry (fun y z => F z y)) :=
    (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp (contDiff_snd.prodMk contDiff_fst)
  have ct : Continuous (fun y => fderiv ℝ (fun z => F z y) x) :=
    (sm.fderiv contDiff_const (by simp : (0:ℕ∞ω)+1 ≤ 1)).continuous
  have d := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (x₀ := x) (μ := μ)
    (f := F) univ_mem hs hm Subset.rfl ((h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn)
  rw [d.fderiv,ContinuousLinearMap.integral_apply
    (ct.continuousOn.integrableOn_of_subset_isCompact hs hs.measurableSet Subset.rfl hm)]

variable {n : ℕ}

def surfaceMeasure (n : ℕ) : Measure (E n) :=
  (σ n).map ((↑) : S n → E n)
instance finite (n : ℕ) : IsFiniteMeasure (surfaceMeasure n) := by
  unfold surfaceMeasure;infer_instance

theorem area_pos [NeZero n] : 0 < area n := by
  unfold area σ
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]
  refine mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) ?_
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne

theorem sphere_int (h : E n → ℝ) :
    (∫ y in S n, h y ∂surfaceMeasure n) = ∫ θ : S n, h θ.val ∂σ n := by
  have e := MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (S n))
  rw [surfaceMeasure,e.setIntegral_map]
  simp [S]
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt

