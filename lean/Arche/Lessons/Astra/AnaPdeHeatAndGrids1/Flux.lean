import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
import Arche.Lessons.Forms.Divergence

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

abbrev D (i : Fin n) (h : E n → ℝ) (x : E n) := fderiv ℝ h x (b n i)
def Δ (h : E n → ℝ) (x : E n) := ∑ i, D i (D i h) x

theorem smDir (s : ContDiff ℝ ∞ h) (i : Fin n) : ContDiff ℝ ∞ (D i h) :=
  (s.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem smLap (s : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (Δ h) :=
  ContDiff.sum fun i _ => smDir (smDir s i) i

theorem dot (T : E n →L[ℝ] ℝ) (y : E n) : T y = ∑ i, T (b n i) * y i := by
  simpa [b,mul_comm] using (congrArg T ((b n).sum_repr y)).symm

theorem oneFlux [NeZero n] (x : E n) (hr : 0 < r) (s : ContDiff ℝ 1 h) (i : Fin n) :
    (∫ y in ball (0 : E n) r, D i h (x+y)) =
    r^(n-1) * ∫ θ : S n, h (x+r • θ.val) * θ.val i ∂σ n := by
  have ct : ContDiff ℝ 0 (D i h) :=
    (s.fderiv_right (by simp : (0:ℕ∞ω)+1 ≤ 1)).clm_apply contDiff_const
  have flux := Arche.Lessons.Forms.Divergence.directional hr ((b n).norm_eq_one i)
    (s.continuous.comp (continuous_const.add continuous_id) :
      Continuous (fun y => h (x+y)))
    (ct.continuous.comp (continuous_const.add continuous_id) :
      Continuous (fun y => D i h (x+y))) (by
        intro y _
        have d : HasDerivAt (fun t : ℝ => x+(y+t • b n i)) (b n i) 0 := by
          simpa using! ((((hasDerivAt_id' (0:ℝ)).smul_const (b n i)).const_add y).const_add x)
        have dh := (s.differentiable one_ne_zero (x+(y+(0:ℝ) • b n i))).hasFDerivAt
        simpa [D,Function.comp_def] using! dh.comp_hasDerivAt 0 d)
  erw [flux]
  unfold Arche.Lessons.Forms.Divergence.avg
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  rw [real_inner_comm]
  simp [b,EuclideanSpace.inner_single_left]

/-- Divergence on a ball in the coordinates of the orthonormal basis. -/
theorem flux [NeZero n] (x : E n) (hr : 0 < r) {F : Fin n → E n → ℝ}
    (s : ∀ i, ContDiff ℝ 1 (F i)) :
    (∫ y in ball (0 : E n) r, ∑ i, D i (F i) (x+y)) =
    r^(n-1) * ∫ θ : S n, ∑ i, F i (x+r • θ.val) * θ.val i ∂σ n := by
  rw [integral_finsetSum,integral_finsetSum,Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => oneFlux x hr (s i) i
  · intro i _
    have ct := (s i).continuous
    have d : Continuous (fun θ : S n => F i (x+r • θ.val) * θ.val i) := by fun_prop
    exact d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro i _
    have ct : ContDiff ℝ 0 (D i (F i)) :=
      ((s i).fderiv_right (by simp : (0:ℕ∞ω)+1 ≤ 1)).clm_apply contDiff_const
    have d : Continuous (fun y => D i (F i) (x+y)) :=
      ct.continuous.comp (continuous_const.add continuous_id)
    exact (d.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux

