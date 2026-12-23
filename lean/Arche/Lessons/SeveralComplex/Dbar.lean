import Mathlib

open MeasureTheory Complex
open scoped ContDiff
namespace Arche.Lessons.SeveralComplex.Dbar

noncomputable def dbar (u : ℂ → ℂ) (z : ℂ) :=
  (fderiv ℝ u z 1 + I * fderiv ℝ u z I) / 2

/-- The first-coordinate integral, with the coordinate labelled i. -/
noncomputable def solutionIntegral {n : ℕ} (i : Fin n) (g : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ : ℂ, ζ⁻¹ * g (Function.update z i (z i - ζ))

/-- ana.several-complex.dbar.proof, step 3 before continuation.
Translation in coordinate i preserves the large coordinate j. -/
theorem vanishesOnCylinder {n : ℕ} {i j : Fin n} (hne : j ≠ i)
    {g : (Fin n → ℂ) → ℂ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Fin n → ℂ, R < ‖z j‖ → solutionIntegral i g z = 0 := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport g) from hg).isBounded.exists_norm_le
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have zero (ζ : ℂ) : g (Function.update z i (z i - ζ)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have h := (norm_le_pi_norm _ j).trans (hB _ hm)
    rw [Function.update_of_ne hne] at h
    exact (not_le_of_gt hz) (h.trans (le_max_right _ _))
  simp [solutionIntegral, zero]


lemma partial_integrable {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (v : ℂ) :
    Integrable (fun z => fderiv ℝ u z v) := by
  have h := hu.continuous_fderiv (by simp)
  exact (h.clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

lemma partial_zero {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (v : ℂ) :
    (∫ z, fderiv ℝ u z v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : ℂ => (1 : ℂ)) (g := u) (v := v)
    (by simp) (by simpa using partial_integrable hu hc v)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
  simpa using h

/-- ana.several-complex.dbar.proof, step 4. Integrate both real partials. -/
theorem obstruction {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : (∫ z, dbar u z) = 0 := by
  unfold dbar
  rw [integral_div, integral_add (partial_integrable hu hc 1)
    ((partial_integrable hu hc I).const_mul I), integral_const_mul,
    partial_zero hu hc 1, partial_zero hu hc I]
  simp

/-- ana.several-complex.dbar.proof, one-dimensional failure with a unit-mass bump. -/
theorem counterexample : ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    ¬ ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ dbar u = g := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g := fun z => (b.normed volume z : ℂ)
  have mass : (∫ z, g z) = 1 := by
    unfold g
    rw [integral_complex_ofReal, b.integral_normed, ofReal_one]
  refine ⟨g, Complex.ofRealCLM.contDiff.comp b.contDiff_normed,
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero, ?_⟩
  rintro ⟨u, hu, hc, he⟩
  rw [← he, obstruction hu hc] at mass
  exact zero_ne_one mass

end Arche.Lessons.SeveralComplex.Dbar
