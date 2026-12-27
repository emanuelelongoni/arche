import Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Shared

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Rules
open Shared MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem ibp {f g : Signal} {p : ℂ} {v : ℂ} (hd : ∀ t > 0, HasDerivAt f (g t) t)
    (hi : IntegrableOn (fun t => weight p t * f t) (Ioi 0))
    (hj : IntegrableOn (fun t => weight p t * g t) (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 v))
    (ht : Tendsto (fun t => weight p t * f t) atTop (𝓝 0)) :
    lap g p = p * lap f p - v := by
  let u := fun t => weight p t * f t
  let U := Function.update u 0 v
  have E : EqOn U u (Ioi 0) := fun t ht => Function.update_of_ne (ne_of_gt ht) _ _
  have hU : ContinuousWithinAt U (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto U _ (𝓝 (U 0))
    simp only [U, Function.update_self]
    have hw : Continuous (weight p) := by unfold weight; fun_prop
    have hu : Tendsto u (𝓝[>] 0) (𝓝 v) := by
      simpa [weight,u] using (hw.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul h0
    exact hu.congr' (E.symm.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hD (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt U
      (weight p t * g t - p * (weight p t * f t)) t := by
    have dw : HasDerivAt (weight p) (weight p t * (-p)) t := by
      simpa [weight] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-p)).cexp
    apply HasDerivAt.congr_of_eventuallyEq _ (E.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))
    convert! dw.mul (hd t ht) using 1
    ring
  have htop : Tendsto U atTop (𝓝 0) :=
    ht.congr' (E.symm.eventuallyEq_of_mem (Ioi_mem_atTop 0))
  have H := integral_Ioi_of_hasDerivAt_of_tendsto hU hD (hj.sub (hi.const_mul p)) htop
  rw [integral_sub hj (hi.const_mul p), integral_const_mul] at H
  simp only [U,Function.update_self,zero_sub] at H
  unfold lap
  linear_combination H

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Rules
