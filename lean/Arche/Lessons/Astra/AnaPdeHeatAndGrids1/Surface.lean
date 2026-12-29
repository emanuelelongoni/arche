import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
import Arche.Lessons.Pde.MeanValue

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt


variable {n : ℕ} {u v : Field n} {h : E n → ℝ} {c t r : ℝ} {x : E n}

theorem ambient (h : E n → ℝ) :
    mean h = fun x t => (area n)⁻¹ *
      ∫ y in S n, h (x+t • y) ∂surfaceMeasure n := by
  funext x t
  rw [sphere_int,mean,div_eq_inv_mul]

theorem smMean (s : ContDiff ℝ ∞ h) : Smooth (mean h) := by
  rw [ambient]
  apply contDiff_const.mul
  apply ContDiff.parametric_integral (isCompact_sphere _ _) Subset.rfl (measure_ne_top _ _)
  unfold Function.uncurry
  exact s.comp (contDiff_fst.fst.add (contDiff_fst.snd.smul contDiff_snd))

theorem mean0 [NeZero n] (h : E n → ℝ) (x : E n) : mean h x 0 = h x := by
  simp only [mean,zero_smul,add_zero,integral_const,smul_eq_mul]
  change area n * h x / area n = _
  exact mul_div_cancel_left₀ _ (area_pos (n := n)).ne'

theorem radial (s : ContDiff ℝ ∞ h) (x : E n) (r : ℝ) :
    deriv (mean h x) r =
      (∫ θ : S n, fderiv ℝ h (x+r • θ.val) θ.val ∂σ n) / area n := by
  let F (t : ℝ) (y : E n) := h (x+t • y)
  have f : ContDiff ℝ ∞ (uncurry F) :=
    s.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))
  rw [ambient,deriv_const_mul_field,deriv,under (isCompact_sphere _ _) (measure_ne_top _ _) f,
    sphere_int,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  have d : HasDerivAt (fun t : ℝ => x+t • θ.val) θ.val r := by
    simpa using! (((hasDerivAt_id' r).smul_const θ.val).const_add x)
  exact ((s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r d).deriv

theorem flip_ball (f : E n → ℝ) (r : ℝ) :
    (∫ y in ball (0 : E n) r, f (-y)) = ∫ y in ball (0 : E n) r, f y := by
  have d := (Measure.measurePreserving_neg (volume : Measure (E n))).setIntegral_preimage_emb
    (Homeomorph.neg (E n)).measurableEmbedding f (ball 0 r)
  have e : Neg.neg ⁻¹' ball (0 : E n) r = ball 0 r := by ext; simp
  rwa [e] at d

theorem even [NeZero n] (s : Continuous h) (x : E n) (r : ℝ) :
    mean h x (-r) = mean h x r := by
  let f (y : E n) := h (x+r • y)
  have d : Continuous f := by unfold f;fun_prop
  have p := Arche.Lessons.Pde.MeanValue.polarDerivative f d (show (0:ℝ) < 1 by norm_num)
  have q := Arche.Lessons.Pde.MeanValue.polarDerivative (fun y => f (-y)) (d.comp continuous_neg)
    (show (0:ℝ) < 1 by norm_num)
  simp_rw [flip_ball f] at q
  have b := q.unique p
  simp only [Arche.Lessons.Pde.MeanValue.surface,one_pow,one_mul,one_smul,f,smul_neg] at b
  simp only [mean,neg_smul,b]

theorem polar [NeZero n] (s : Continuous h) (x : E n) (hr : 0 < r) :
    (∫ y in ball (0 : E n) r, h (x+y)) =
    area n * ∫ t in (0:ℝ)..r, t^(n-1) * mean h x t := by
  rw [Arche.Lessons.Pde.MeanValue.polar (fun y => h (x+y)) (by fun_prop) hr,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold mean Arche.Lessons.Pde.MeanValue.surface
  dsimp only
  rw [mul_left_comm (area n),← mul_div_assoc,mul_div_cancel_left₀ _ (area_pos (n := n)).ne']
  <;> rfl
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface

