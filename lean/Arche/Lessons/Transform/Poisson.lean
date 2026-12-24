import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.Poisson

open ContinuousMap TopologicalSpace Function Asymptotics

lemma unique (F H : C(UnitAddCircle, ℂ))
    (same : AddCircle.fourierCoeff F = AddCircle.fourierCoeff H) : F = H := by
  let J := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ
  have series (G : C(UnitAddCircle, ℂ)) :
      HasSum (fun k => AddCircle.fourierCoeff G k • AddCircle.fourierLp 2 k) (J G) := by
    have h := AddCircle.hasSum_fourier_series_L2 (J G)
    simp only [J, AddCircle.fourierCoeff_toLp] at h
    exact h
  have h := series F
  rw [same] at h
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    (h.unique (series H))

lemma reconstruct (F : C(UnitAddCircle, ℂ)) (hs : Summable (AddCircle.fourierCoeff F))
    (x : UnitAddCircle) :
    F x = ∑' k, AddCircle.fourierCoeff F k * AddCircle.fourier k x := by
  let a := AddCircle.fourierCoeff F
  let term (k : ℤ) : C(UnitAddCircle, ℂ) := a k • AddCircle.fourier k
  have uniform : Summable term := by
    apply Summable.of_norm
    simpa only [term, norm_smul, AddCircle.fourier_norm, mul_one] using hs.norm
  let H := ∑' k, term k
  have atPoint (y : UnitAddCircle) :
      HasSum (fun k => AddCircle.fourier k y • a k) (H y) := by
    simpa only [term, ContinuousMap.smul_apply, smul_eq_mul, mul_comm, H] using
      ContinuousMap.hasSum_apply uniform.hasSum y
  have same : AddCircle.fourierCoeff H = a := AddCircle.fourierCoeff_eq_of_hasSum atPoint
  have equal := unique H F same
  have eval := (atPoint x).tsum_eq.symm
  rw [equal] at eval
  simpa only [a, smul_eq_mul, mul_comm] using eval

/-- ana.transform.poisson.proof. Periodize, identify coefficients and reconstruct. -/
theorem poisson (f : 𝓢(ℝ, ℂ)) :
    (∀ x : ℝ, ∑' n : ℤ, f (x + n) =
      ∑' k : ℤ, 𝓕 f k * AddCircle.fourier k (x : UnitAddCircle)) ∧
    (∑' n : ℤ, f n) = ∑' k : ℤ, 𝓕 f k := by
  let g : C(ℝ, ℂ) := ⟨f, f.continuous⟩
  have uniform : ∀ K : Compacts ℝ,
      Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ :=
    fun K => summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact g zero_lt_two
        (f.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)
  have periodic := g.periodic_tsum_comp_add_zsmul 1
  let F : C(UnitAddCircle, ℂ) :=
    ⟨periodic.lift, continuous_coinduced_dom.mpr (map_continuous _)⟩
  have coeff (k : ℤ) : AddCircle.fourierCoeff F k = 𝓕 f k :=
    Real.fourierCoeff_tsum_comp_add uniform k
  have absSum : Summable (AddCircle.fourierCoeff F) := by
    rw [funext coeff]
    exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have formula (x : ℝ) : ∑' n : ℤ, f (x + n) =
      ∑' k : ℤ, 𝓕 f k * AddCircle.fourier k (x : UnitAddCircle) := by
    have eval : (∑' n : ℤ, f (x + n)) = F x := by
      simpa only [F, coe_mk, periodic, Periodic.lift_coe, zsmul_one, ContinuousMap.comp_apply,
        coe_addRight, g] using
        (hasSum_apply (summable_of_locally_summable_norm uniform).hasSum x).tsum_eq
    rw [eval]
    simpa only [coeff] using reconstruct F absSum x
  exact ⟨formula, by simpa using formula 0⟩

end Arche.Lessons.Transform.Poisson
