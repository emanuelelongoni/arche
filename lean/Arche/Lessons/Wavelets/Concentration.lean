import Arche.Lessons.Wavelets.Uncertainty

open MeasureTheory Filter Real Set
open scoped FourierTransform Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.Concentration

noncomputable section
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty

/-- The norm of a square integrable function that is cut off outside `S`. -/
lemma cut_sq {u : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hu : MemLp (S.indicator u) 2 volume) :
    ‖hu.toLp _‖^2 = ∫ x in S, ‖u x‖^2 := by
  rw [sq_norm_toLp, ← integral_indicator hS]
  congr 1; funext x
  by_cases h : x ∈ S <;> simp [h]

/-- Step 1, the inequality of Cauchy and Schwarz on `T`. -/
lemma cut_int {f : ℝ → ℂ} (hf : MemLp f 2 volume) {T : Set ℝ} (hT : MeasurableSet T)
    (fT : volume T ≠ ⊤) :
    Integrable (T.indicator f) ∧ (∫ x, ‖T.indicator f x‖) ≤ √(volume.real T) * ‖hf.toLp f‖ := by
  have h1 : MemLp (T.indicator fun _ => (1:ℂ)) 2 volume :=
    memLp_indicator_const (μ := volume) 2 hT.nullMeasurableSet (1 : ℂ) (Or.inr fT)
  have hn : MemLp (fun x => ((‖f x‖ : ℝ) : ℂ)) 2 volume := hf.norm.ofReal
  constructor
  · refine (hf.integrable_mul h1).congr (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ T <;> simp [h]
  have c := cauchy hn h1
  have e (x : ℝ) : ((‖f x‖ : ℝ) : ℂ) * conj (T.indicator (fun _ => (1:ℂ)) x) =
      ((‖T.indicator f x‖ : ℝ) : ℂ) := by
    by_cases h : x ∈ T <;> simp [h]
  have e1 : (∫ x, ‖T.indicator (fun _ => (1:ℂ)) x‖^2) = volume.real T := by
    rw [← sq_norm_toLp h1, cut_sq hT]; simp
  simp only [e, integral_complex_ofReal, Complex.norm_real, norm_norm] at c
  rw [e1, ← sq_norm_toLp hf, Real.sqrt_sq (norm_nonneg _), mul_comm] at c
  exact (le_abs_self _).trans c

/-- ana.wavelets.concentration.proof. Cut off in time, transform, cut off in frequency. -/
theorem donohoStark (f : ℝ → ℂ) (hf : MemLp f 2 volume) (h0 : ¬ f =ᵐ[volume] 0)
    (T W : Set ℝ) (hT : MeasurableSet T) (hW : MeasurableSet W)
    (fT : volume T ≠ ⊤) (fW : volume W ≠ ⊤) :
    (∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η →
      (∫ x in Tᶜ, ‖f x‖^2) ≤ ε^2 * ∫ x, ‖f x‖^2 →
      (∫ ξ in Wᶜ, ‖hat hf ξ‖^2) ≤ η^2 * ∫ ξ, ‖hat hf ξ‖^2 →
      1 - ε - η ≤ √(volume.real T * volume.real W)) ∧
    ((∀ᵐ x, x ∉ T → f x = 0) → (∀ᵐ ξ, ξ ∉ W → hat hf ξ = 0) →
      1 ≤ volume.real T * volume.real W) := by
  have main : ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η →
      (∫ x in Tᶜ, ‖f x‖^2) ≤ ε^2 * ∫ x, ‖f x‖^2 →
      (∫ ξ in Wᶜ, ‖hat hf ξ‖^2) ≤ η^2 * ∫ ξ, ‖hat hf ξ‖^2 →
      1 - ε - η ≤ √(volume.real T * volume.real W) := by
    intro ε η he hη ht hw
    have fT2 : MemLp (T.indicator f) 2 volume := hf.indicator hT.nullMeasurableSet
    obtain ⟨fT1, bound⟩ := cut_int hf hT fT
    let u := hat fT2
    have u2 : MemLp u 2 volume := hat_memLp fT2
    have uW2 : MemLp (W.indicator u) 2 volume := u2.indicator hW.nullMeasurableSet
    have g2 : MemLp (hat hf) 2 volume := hat_memLp hf
    have gW2 : MemLp (W.indicator (hat hf)) 2 volume := g2.indicator hW.nullMeasurableSet
    set N := ‖hf.toLp f‖ with hN
    have ng : ‖g2.toLp _‖ = N := by
      rw [show g2.toLp _ = F (hf.toLp f) by simp only [hat_def]; exact Lp.toLp_coeFn _ _, F_norm]
    have Npos : 0 < N := by
      rw [hN, norm_pos_iff]
      exact fun h => h0 (hf.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).mp h))
    -- Step 1
    have ub : ∀ᵐ ξ, ‖u ξ‖ ≤ √(volume.real T) * N := by
      have h := F_int fT1 fT2
      filter_upwards [h] with ξ hξ
      simp only [u, hat_def]
      rw [hξ]
      exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans bound
    have s1 : ‖uW2.toLp _‖ ≤ √(volume.real T * volume.real W) * N := by
      rw [← abs_of_nonneg (norm_nonneg (uW2.toLp _)), ← abs_of_nonneg
        (show 0 ≤ √(volume.real T * volume.real W) * N by positivity), ← sq_le_sq, cut_sq hW]
      calc (∫ ξ in W, ‖u ξ‖^2) ≤ ∫ _ in W, volume.real T * N^2 := by
            apply integral_mono_ae
            · exact ((memLp_two_iff_integrable_sq_norm u2.aestronglyMeasurable).mp u2).integrableOn
            · exact integrableOn_const fW
            · filter_upwards [ae_restrict_of_ae ub] with ξ h
              calc ‖u ξ‖^2 ≤ (√(volume.real T) * N)^2 := by gcongr
                _ = _ := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
        _ = _ := by
            rw [setIntegral_const, mul_pow, Real.sq_sqrt (by positivity), smul_eq_mul]; ring
    -- Step 2
    have a1 : ‖g2.toLp _ - gW2.toLp _‖ ≤ η * N := by
      have c2 : MemLp (Wᶜ.indicator (hat hf)) 2 volume := g2.indicator hW.compl.nullMeasurableSet
      have e : g2.toLp _ - gW2.toLp _ = c2.toLp _ := by
        rw [← MemLp.toLp_sub]
        congr 1; funext x
        by_cases h : x ∈ W <;> simp [h]
      rw [e, ← abs_of_nonneg (norm_nonneg (c2.toLp _)), ← abs_of_nonneg
        (show 0 ≤ η * N by positivity), ← sq_le_sq, cut_sq hW.compl, mul_pow, ← ng, sq_norm_toLp]
      exact hw
    have a2 : ‖hf.toLp f - fT2.toLp _‖ ≤ ε * N := by
      have c2 : MemLp (Tᶜ.indicator f) 2 volume := hf.indicator hT.compl.nullMeasurableSet
      have e : hf.toLp f - fT2.toLp _ = c2.toLp _ := by
        rw [← MemLp.toLp_sub]
        congr 1; funext x
        by_cases h : x ∈ T <;> simp [h]
      rw [e, ← abs_of_nonneg (norm_nonneg (c2.toLp _)), ← abs_of_nonneg
        (show 0 ≤ ε * N by positivity), ← sq_le_sq, cut_sq hT.compl, mul_pow, hN, sq_norm_toLp]
      exact ht
    have a3 : ‖gW2.toLp _ - uW2.toLp _‖ ≤ ‖hf.toLp f - fT2.toLp _‖ := by
      have d2 : MemLp (W.indicator (hat hf - u)) 2 volume := (g2.sub u2).indicator hW.nullMeasurableSet
      have e : gW2.toLp _ - uW2.toLp _ = d2.toLp _ := by
        rw [← MemLp.toLp_sub]
        congr 1; funext x
        by_cases h : x ∈ W <;> simp [h]
      have e' : F (hf.toLp f - fT2.toLp _) = (g2.sub u2).toLp _ := by
        rw [map_sub, MemLp.toLp_sub g2 u2]
        congr 1 <;> simp only [u, hat_def] <;> exact (Lp.toLp_coeFn _ _).symm
      rw [e, ← F_norm (hf.toLp f - fT2.toLp _), e', ← abs_of_nonneg (norm_nonneg (d2.toLp _)),
        ← abs_of_nonneg (norm_nonneg ((g2.sub u2).toLp _)), ← sq_le_sq, cut_sq hW, sq_norm_toLp]
      exact setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm (g2.sub u2).aestronglyMeasurable).mp (g2.sub u2))
        (Eventually.of_forall fun _ => sq_nonneg _)
    have tri : N ≤ ‖uW2.toLp _‖ + (ε + η) * N := by
      calc N = ‖uW2.toLp _ + (gW2.toLp _ - uW2.toLp _) + (g2.toLp _ - gW2.toLp _)‖ := by
            rw [← ng]; congr 1; abel
        _ ≤ ‖uW2.toLp _‖ + ‖gW2.toLp _ - uW2.toLp _‖ + ‖g2.toLp _ - gW2.toLp _‖ := norm_add₃_le
        _ ≤ _ := by linarith [a3.trans a2]
    have fin : (1 - ε - η) * N ≤ √(volume.real T * volume.real W) * N := by linarith
    exact le_of_mul_le_mul_right fin Npos
  refine ⟨main, fun ht hw => ?_⟩
  have z {u : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ᵐ x, x ∉ S → u x = 0) :
      (∫ x in Sᶜ, ‖u x‖^2) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict Sᶜ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hS.compl] with x h1 h2
    simp [h1 h2]
  have h := main 0 0 le_rfl le_rfl (by rw [z hT ht]; simp) (by rw [z hW hw]; simp)
  rw [sub_zero, sub_zero, Real.le_sqrt' one_pos] at h
  simpa using h

end
end Arche.Lessons.Wavelets.Concentration
