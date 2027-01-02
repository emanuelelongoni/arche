import Arche.Lessons.FourierSeries.Heat

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Principle

open Arche.Lessons.FourierSeries.Bessel Arche.Lessons.FourierSeries.Heat
open Real Set ComplexConjugate

noncomputable section

-- The zero coefficient of the evolved series is unchanged.
lemma average {v : ℝ → ℝ → ℝ} (hv : Sol v) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..1, v x t) = ∫ x in (0:ℝ)..1, v x 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  have per := hv.2.1 0 le_rfl
  have cont : Continuous (fun x => v x 0) :=
    hv.1.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x => ⟨mem_univ _, by simp⟩)
  have lift : Continuous per.lift := by
    rw [← AddCircle.liftIco_eq_periodicLift per 0]
    exact AddCircle.liftIco_continuous (per 0).symm cont.continuousOn
  let f : F := ⟨fun z => (per.lift z : ℂ), Complex.continuous_ofReal.comp lift⟩
  have hf (x : T) : conj (f x) = f x := Complex.conj_ofReal _
  have init (x : ℝ) : (v x 0 : ℂ) = f x := congrArg Complex.ofReal (per.lift_coe x).symm
  obtain ⟨_,re,_,_,_,uniq⟩ := heat f hf
  let c : ℤ → ℂ := fun n => a f n * (exp (-rate n*t) : ℂ)
  have s : Summable (fun n => ‖c n‖) := by
    simpa [wave, c, e, norm_mul] using (series (coeff f) 0 0 ht).norm
  let g : T → ℂ := fun x => ∑' n, AddCircle.fourier n x • c n
  have value (x : ℝ) : g x = (v x t : ℂ) := by
    rw [uniq v hv init x t ht.le, re x t ht]
    unfold g D
    apply tsum_congr
    intro n
    simp [smul_eq_mul, wave, e, c, mul_comm]
  have z : AddCircle.fourierCoeff g 0 = AddCircle.fourierCoeff f 0 := by
    change (AddCircle.fourierCoeff (T := 1) (fun x => ∑' n, AddCircle.fourier n x • c n)) 0 = _
    rw [AddCircle.fourierCoeff_tsum_fourier_smul s]
    simp [c, a, rate]
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0] at z
  simp only [one_div, inv_one, one_smul, zero_add, neg_zero, AddCircle.fourier_zero,
    value, ← init, intervalIntegral.integral_ofReal] at z
  exact Complex.ofReal_injective z

def cosine (x t : ℝ) := exp (-4*π^2*t) * cos (2*π*x)

lemma mode : Sol cosine := by
  refine ⟨by unfold cosine; fun_prop, fun t _ x => ?_, fun t _ => ?_⟩
  · simp only [cosine, mul_add, mul_one, cos_add_two_pi]
  refine ⟨fun x => exp (-4*π^2*t)*(-sin (2*π*x)*(2*π)), fun x => ?_⟩
  have d := (hasDerivAt_id' x).const_mul (2*π)
  refine ⟨?_, exp (-4*π^2*t)*(-4*π^2)*cos (2*π*x), ?_, ?_⟩
  · simpa only [cosine, mul_one] using d.cos.const_mul (exp (-4*π^2*t))
  · convert (d.sin.neg.mul_const (2*π)).const_mul (exp (-4*π^2*t)) using 1
    ring
  · simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul (-4*π^2)).exp.mul_const (cos (2*π*x)))

theorem certificate :
    (∀ u, Sol u → ∀ t : ℝ, 0 ≤ t →
      (∫ x in (0:ℝ)..1, u x t) = ∫ x in (0:ℝ)..1, u x 0) ∧
    (∀ u, Sol u → (∀ x, 2 ≤ u x 0 ∧ u x 0 ≤ 3) →
      ∀ x t, 0 ≤ t → 2 ≤ u x t ∧ u x t ≤ 3) ∧
    (∀ u v, Sol u → Sol v → (∀ x, u x 0 ≤ v x 0) →
      ∀ x t, 0 ≤ t → u x t ≤ v x t) ∧
    Sol cosine ∧ (∀ x, cosine x 0 = cos (2*π*x)) ∧
    (∀ t, 0 < t → cosine (1/2) 0 < cosine (1/2) t) ∧
    (∀ t, 0 ≤ t → cosine (1/4) t = 0 ∧ 0 < cosine 0 t) := by
  refine ⟨fun _ h => average h, ?_, ?_, mode, by simp [cosine], ?_, ?_⟩
  · intro u hu h x t ht
    exact ⟨neg_le_neg_iff.mp (maximum (negative hu) (fun y => neg_le_neg (h y).1) x t ht),
      maximum hu (fun y => (h y).2) x t ht⟩
  · intro u v hu hv h x t ht
    exact sub_nonpos.mp (maximum (minus hu hv) (fun y => sub_nonpos.mpr (h y)) x t ht)
  · intro t ht
    have e : exp (-4*π^2*t) < 1 := exp_lt_one_iff.mpr (by
      have := mul_pos (sq_pos_of_pos pi_pos) ht
      linarith)
    simp only [cosine, show 2*π*(1/2) = π by ring, cos_pi, mul_zero, exp_zero, mul_neg_one]
    exact neg_lt_neg e
  · intro t _
    simp only [cosine, show 2*π*(1/4) = π/2 by ring, cos_pi_div_two, mul_zero, cos_zero, mul_one]
    exact ⟨trivial, exp_pos _⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Principle
