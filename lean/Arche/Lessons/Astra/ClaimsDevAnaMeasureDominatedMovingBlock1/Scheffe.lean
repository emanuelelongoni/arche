import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Scheffe

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Scheffé's lemma. Extended nonnegative integrals allow infinite initial masses. -/
theorem certificate {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ) (f : α → ℝ)
    (meas : ∀ n, Measurable (F n)) (pos : ∀ n x, 0 ≤ F n x)
    (lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (fin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞)
    (mass : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ))) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |F n x - f x| ∂μ) atTop (𝓝 0) := by
  have mf := measurable_of_tendsto_metrizable meas (tendsto_pi_nhds.mpr lim)
  have pf (x : α) : 0 ≤ f x := ge_of_tendsto (lim x) (Eventually.of_forall fun n => pos n x)
  let g (n : ℕ) (x : α) := ENNReal.ofReal (min (F n x) (f x))
  have mg (n) : Measurable (g n) := ((meas n).min mf).ennreal_ofReal
  have bg (n) : g n ≤ fun x => ENNReal.ofReal (f x) :=
    fun x => ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have conv : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence _ mg (fun n => ae_of_all _ (bg n)) fin
      (ae_of_all _ fun x => ?_)
    simpa [g, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ((lim x).min (tendsto_const_nhds (x := f x)))
  have t := ENNReal.Tendsto.sub (mass.add (tendsto_const_nhds
    (x := ∫⁻ x, ENNReal.ofReal (f x) ∂μ))) (conv.add conv) (Or.inl (ENNReal.add_ne_top.mpr ⟨fin,fin⟩))
  rw [tsub_self] at t
  refine t.congr (fun n => ?_)
  have eq (x) : ENNReal.ofReal (F n x) + ENNReal.ofReal (f x) =
      g n x + g n x + ENNReal.ofReal |F n x - f x| := by
    have a := pos n x
    have b := pf x
    have c := le_min a b
    unfold g
    rw [← ENNReal.ofReal_add a b, ← ENNReal.ofReal_add c c,
      ← ENNReal.ofReal_add (add_nonneg c c) (abs_nonneg _)]
    congr 1
    rcases le_total (F n x) (f x) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have gn := ne_top_of_le_ne_top fin (lintegral_mono (bg n))
  rw [← lintegral_add_left (meas n).ennreal_ofReal, ← lintegral_add_left (mg n)]
  simp_rw [eq]
  rw [lintegral_add_left (show Measurable (fun x => g n x + g n x) from (mg n).add (mg n)), ENNReal.add_sub_cancel_left]
  rw [lintegral_add_left (mg n)]
  exact ENNReal.add_ne_top.mpr ⟨gn,gn⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Scheffe
