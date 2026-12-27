import Arche.Lessons.Forms.Divergence
import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs

open MeasureTheory Set Filter Real Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDisc
open Arche.Lessons.Pde.MeanValue SpaceDefs
open Arche.Lessons.Forms.Divergence (directional avg)

def xy : E 3 →L[ℝ] E 2 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i : Fin 2 => x i.castSucc
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma decomp (x : E 3) : ‖x‖^2 = ‖xy x‖^2 + (x 2)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  rfl

def v : E 3 := EuclideanSpace.single 2 1
lemma nv : ‖v‖ = 1 := by simp [v]
lemma xv : xy v = 0 := by
  ext i
  change v i.castSucc = 0
  fin_cases i <;> simp [v, EuclideanSpace.single_apply]

def top (r : ℝ) (y : E 2) := √(r^2 - ‖y‖^2)

lemma slices {r : ℝ} (hr : 0 < r) (h : E 2 → ℝ) (hc : Continuous h) :
    (∫ x in ball (0:E 3) r, h (xy x)) = ∫ y in ball (0:E 2) r, 2 * top r y * h y := by
  let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let P := fun z : ℝ × (Fin 2 → ℝ) => WithLp.toLp 2 (a.symm z)
  have pm : MeasurePreserving P (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm a)
  have pe : MeasurableEmbedding P := (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp
    a.symm.measurableEmbedding
  let F := (ball (0:E 3) r).indicator (fun x => h (xy x))
  have hi : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr
    (((hc.comp xy.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball, ← pm.integral_comp pe F,
    integral_prod_symm _ (pm.integrable_comp_of_integrable hi),
    ← integral_indicator measurableSet_ball,
    ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let y : E 2 := WithLp.toLp 2 w
  have exy (t : ℝ) : xy (P (t,w)) = y := by
    ext i
    change ((2:Fin 3).insertNth (α := fun _ => ℝ) t w) i.castSucc = w i
    rw [show i.castSucc = (2:Fin 3).succAbove i by fin_cases i <;> rfl]
    simp
  have ez (t : ℝ) : P (t,w) 2 = t := by
    change ((2:Fin 3).insertNth (α := fun _ => ℝ) t w) 2 = t
    simp
  have eq (t : ℝ) : F (P (t,w)) =
      (Ioo (-top r y) (top r y)).indicator (fun _ => h y) t := by
    have iff : P (t,w) ∈ ball (0:E 3) r ↔ t ∈ Ioo (-top r y) (top r y) := by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, decomp, exy, ez,
        mem_Ioo, ← abs_lt, top, abs_lt_sqrt]
      linarith
    simp only [F, indicator, iff, exy]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
  by_cases hy : y ∈ ball (0:E 2) r
  · rw [indicator_of_mem hy]
    congr 1
    unfold top
    rw [max_eq_left (by linarith [sqrt_nonneg (r^2-‖y‖^2)])]
    ring
  rw [indicator_of_notMem hy]
  have n : r ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hy)
  simp [top, Real.sqrt_eq_zero_of_nonpos (show r^2-‖y‖^2 ≤ 0 by nlinarith)]

lemma weighted {r : ℝ} (hr : 0 < r) (h : E 2 → ℝ) (hc : Continuous h) :
    (∫ y in ball (0:E 2) r, 2 * top r y * h y) =
      ∫ θ : S 3, (r^3 * (θ.val 2)^2) * h (xy (r • θ.val)) ∂σ 3 := by
  let f := fun x : E 3 => x 2 * h (xy x)
  have hd (x : E 3) (_ : x ∈ ball (0:E 3) r) :
      HasDerivAt (fun t : ℝ => f (x + t • v)) (h (xy x)) 0 := by
    simp only [f, map_add, map_smul, xv, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply]
    simpa [v, smul_eq_mul] using (((hasDerivAt_id' (0:ℝ)).const_add (x 2)).mul_const (h (xy x)))
  rw [← slices hr h hc, directional hr nv (show Continuous f by unfold f; fun_prop)
    (hc.comp xy.continuous) hd, avg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp [f, v, EuclideanSpace.inner_single_right]
  ring
