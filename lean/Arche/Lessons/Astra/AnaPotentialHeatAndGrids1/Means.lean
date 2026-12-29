import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Bounded
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Thick
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.TestDisc

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Means
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Extended

/-- Step 1, including a source on the circle itself. In complex coordinates
we integrate over displacements from the centre. -/
theorem circle_mean (z y : ℂ) (p : 0 < r) :
    ∫ w, -Real.log ‖y-z-w‖ ∂Disc.unif r = -Real.log (max r ‖y-z‖) := by
  rcases le_or_gt ‖y-z‖ r with h|h
  · have e := (Disc.partA p h).2
    simpa only [one_div,Real.log_inv,max_eq_left h] using e
  · have hf : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Real.log ‖y-z-w‖)
        (closedBall 0 |r|) := by
      intro w hw
      apply AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ => y-z-w) (by fun_prop)
      intro e
      have l : ‖w‖ ≤ r := by simpa [abs_of_pos p] using hw
      exact h.not_ge ((congrArg norm (sub_eq_zero.mp e)).trans_le l)
    have m := hf.circleAverage_eq
    rw [Real.circleAverage_def] at m
    simp only [Disc.exCircle,sub_zero,smul_eq_mul] at m
    have mg : Measurable (fun w : ℂ => Real.log ‖y-z-w‖) := by fun_prop
    rw [integral_neg,Disc.unifInt mg.aestronglyMeasurable,max_eq_right h.le,m]

lemma interaction [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : IsCompact K) (hμ : OnSet (car K) μ) (hν : OnSet (car K) ν) :
    Tendsto (fun n : ℕ => (mix n ν μ : EReal)) atTop (𝓝 (I ν μ)) ∧
    eint ν (fun z => P μ (C.symm z)) = I ν μ := by
  have t := (up (fun n : ℕ => Bounded.int_center hK hμ hν n)
    (fun z _ _ h => pot_mono hK hμ (Nat.cast_le.mpr h) _)
    (fun z => lim_pot hK hμ (C.symm z))).1
  simp_rw [← mix_eq hK hν hμ] at t
  have i : Tendsto (fun n : ℕ => (mix n ν μ : EReal)) atTop (𝓝 (I ν μ)) := by
    refine (up (v := fun p : ℂ × ℂ => Energy.ker p.1 p.2)
      (fun n : ℕ => int_mix (car_comp hK) hν hμ n)
      (fun p _ _ h => kMono (Nat.cast_le.mpr h) _ _) ?_).1
    intro p
    simp only [kMin]
    simpa using (EReal.tendsto_coe_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).min
      (tendsto_const_nhds (x := Energy.ker p.1 p.2))
  exact ⟨i,tendsto_nhds_unique t i⟩

theorem first_variation [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : IsCompact K) (hμ : OnSet (car K) μ) (hν : OnSet (car K) ν)
    (e : I μ μ = V (car K)) (p : I μ μ ≠ ⊤) (q : I ν ν ≠ ⊤) :
    V (car K) ≤ eint ν (fun z => P μ (C.symm z)) := by
  obtain ⟨lim,id⟩ := interaction hK hμ hν
  rw [id]
  have hv := (EReal.coe_toReal p (notBot (car_comp hK) hμ hμ)).symm
  have hb := (EReal.coe_toReal q (notBot (car_comp hK) hν hν)).symm
  by_contra! h
  obtain ⟨c,lo,hi⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨M,hM⟩ := Variation.variation (car_comp hK) hμ hν (e.symm.trans hv) hv hb.le
    (EReal.coe_lt_coe_iff.mp (hi.trans_eq (e.symm.trans hv)))
  apply lo.not_ge
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with n hn
  exact EReal.coe_le_coe_iff.mpr (hM.le.trans (integral_mono (int_mix (car_comp hK) hν hμ M)
    (int_mix (car_comp hK) hν hμ n) fun _ => kMono hn _ _))

/-- The asserted interior bound holds for every compact conductor
of positive capacity. In Step 4 we use its uniform truncation form. -/
theorem interior_bound [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (e : I μ μ = V (car K)) (p : I μ μ ≠ ⊤) (hx : x ∈ interior K) : V (car K) ≤ P μ x := by
  have hv := (EReal.coe_toReal p (notBot (car_comp hK) hμ hμ)).symm
  by_contra! h
  obtain ⟨c,lo,hi⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨M,hM⟩ := TestDisc.point hK hμ (e.symm.trans hv) hv
    (EReal.coe_lt_coe_iff.mp (hi.trans_eq (e.symm.trans hv))) hx
  exact lo.not_ge ((EReal.coe_le_coe_iff.mpr hM.le).trans (below hK hμ M x))

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Means
