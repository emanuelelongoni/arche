import Mathlib
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Stick
open MeasureTheory Set Real Filter Topology
noncomputable section

open ProbabilityTheory

theorem certificate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (ind : iIndepFun U P)
    (law : ∀ i, HasLaw (U i) (volume.restrict (Ioc 0 1)) P) :
    (∀ n : ℕ, (∫ ω, ∏ i ∈ Finset.range n, U i ω ∂P) = 1/2^n) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∏ i ∈ Finset.range n, U i ω) ^ (1/(n:ℝ)))
      atTop (𝓝 (1/Real.exp 1)) := by
  constructor
  · intro n
    have a : ∀ i, (∫ ω, U i ω ∂P) = 1/2 := by
      intro i
      rw [(law i).integral_eq, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    simp_rw [← Fin.prod_univ_eq_prod_range]
    rw [(ind.precomp (Fin.val_injective (n := n))).integral_fun_prod_eq_prod_integral
      (fun i => (law _).aemeasurable.aestronglyMeasurable)]
    simp [a]
  have il : Integrable log (volume.restrict (Ioc (0:ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegral.intervalIntegrable_log'
  have mean : (∫ ω, (log ∘ U 0) ω ∂P) = -1 := by
    rw [(law 0).integral_comp il.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le zero_le_one, integral_log_from_zero, log_one]
    ring
  have eq (i : ℕ) : IdentDistrib (U i) (U 0) P P :=
    ⟨(law i).aemeasurable,(law 0).aemeasurable,(law i).map_eq.trans (law 0).map_eq.symm⟩
  have ll := strong_law_ae_real (fun i => log ∘ U i) ((law 0).integrable_comp il)
    (fun _ _ h => (ind.indepFun h).comp measurable_log measurable_log)
    (fun i => (eq i).comp measurable_log)
  have pos : ∀ᵐ ω ∂P, ∀ i, 0 < U i ω := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (p := fun x => 0 < x) (law i).aemeasurable
    rw [(law i).map_eq]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1
  filter_upwards [ll,pos] with ω h p
  rw [mean] at h
  rw [one_div, ← Real.exp_neg]
  refine (Real.continuous_exp.continuousAt.tendsto.comp h).congr fun n => ?_
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ => p i), Real.log_prod (fun i _ => (p i).ne')]
  simp [div_eq_mul_inv]

end
end Arche.Lessons.Astra.ClaimsAveragesSettle1.Stick
