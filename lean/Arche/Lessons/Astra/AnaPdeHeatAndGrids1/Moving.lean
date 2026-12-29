import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moving
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {H : ℝ → ℝ → ℝ} {a c t d : ℝ}

def strip (H : ℝ → ℝ → ℝ) (u : ℝ) (R : ℝ → ℝ) (s : ℝ) :=
  ∫ z in (0:ℝ)..1, H s ((R s - u)*z+u)

theorem strip_cont (h : Continuous (uncurry H)) (u : ℝ) {R : ℝ → ℝ} (r : Continuous R) :
    Continuous (strip H u R) := by
  let F (s z : ℝ) := H s ((R s-u)*z+u)
  have f : Continuous (uncurry F) := h.comp
    (continuous_fst.prodMk ((((r.comp continuous_fst).sub continuous_const).mul
      continuous_snd).add continuous_const))
  have p := continuous_parametric_integral_of_continuous (μ := volume) f
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  simpa only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    using! p

theorem strip_eq (H : ℝ → ℝ → ℝ) (u : ℝ) (R : ℝ → ℝ) (s : ℝ) :
    (R s-u)*strip H u R s = ∫ y in u..R s, H s y := by
  simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,strip] using intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) (H s) (R s-u) u

theorem continuous_radius (h : Continuous (uncurry H)) {R : ℝ → ℝ} (r : Continuous R) :
    Continuous (fun s => ∫ y in (0:ℝ)..R s, H s y) := by
  simp_rw [← strip_eq H 0 R]
  exact (r.sub continuous_const).mul (strip_cont h 0 r)

theorem vanish_factor {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => (s-t)*f s) (f t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (c.continuousAt.continuousWithinAt (s := {t}ᶜ)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ t)
  simp [slope_def_field,sub_ne_zero.mpr hs]

/-- The extra shell has signed thickness -c·(s-t). Its quotient by
that thickness is the continuous average over a unit interval. -/
theorem moving (h : Continuous (uncurry H))
    (p : HasDerivAt (fun s => ∫ y in (0:ℝ)..(a-c*t), H s y) d t) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..(a-c*s), H s y)
      (d + (-c)*H t (a-c*t)) t := by
  let R (s : ℝ) := a-c*s
  have v := vanish_factor (f := fun s => -c * strip H (R t) R s) (continuous_const.mul
    (strip_cont h (R t) (show Continuous R by unfold R;fun_prop)) :
      Continuous (fun s => -c * strip H (R t) R s)) t
  have e : strip H (R t) R t = H t (a-c*t) := by simp [strip,R]
  change HasDerivAt (fun s => (s-t) * (-c * strip H (R t) R s))
    (-c * strip H (R t) R t) t at v
  rw [e] at v
  apply (p.add v).congr_of_eventuallyEq
  filter_upwards with s
  change (∫ y in (0:ℝ)..R s, H s y) =
    (∫ y in (0:ℝ)..R t, H s y) + (s-t) * (-c * strip H (R t) R s)
  rw [← mul_assoc,show (s-t)* -c = R s - R t by unfold R; ring,strip_eq]
  have cont : Continuous (H s) := h.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)).symm
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moving

