import Mathlib
namespace Arche.Lessons.ComplexAnalysis.CauchyRiemann
open Complex

def CR (L : ℂ →L[ℝ] ℂ) : Prop :=
  (L 1).re = (L I).im ∧ (L I).re = -(L 1).im

lemma columns (L : ℂ →L[ℝ] ℂ) :
    CR L ↔ ∀ h : ℂ, L h = h * L 1 := by
  constructor
  · rintro ⟨hp,hq⟩ h
    have hi : L I = I * L 1 := by
      apply Complex.ext <;> simp [hq, hp]
    have hd : h = h.re • (1 : ℂ) + h.im • I := by
      simp [Complex.real_smul]
    conv => lhs; arg 2; rw [hd]
    rw [map_add, map_smul, map_smul, hi, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, ← add_mul, re_add_im]
  · intro hm
    simp [CR, hm I]

/-- ana.complex.cauchy-riemann.proof. Partial derivatives are the entries of
the real differential on the coordinate vectors 1 and i. -/
theorem cauchyRiemann (f : ℂ → ℂ) (z : ℂ) :
    (DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ CR (fderiv ℝ f z)) ∧
    (DifferentiableAt ℂ f z → deriv f z =
      ((fderiv ℝ f z 1).re : ℂ) + (fderiv ℝ f z 1).im * I) := by
  have realApprox (h : DifferentiableAt ℂ f z) :=
    h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨⟨fun h => ⟨(realApprox h).differentiableAt, ?_⟩, ?_⟩, ?_⟩
  · rw [(realApprox h).fderiv, columns]
    intro w
    change w * deriv f z = w * (1 * deriv f z)
    ring
  · rintro ⟨hr, hc⟩
    let A := ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ f z 1)
    have he : fderiv ℝ f z = A.restrictScalars ℝ := by
      ext1 w
      exact (columns _).mp hc w
    have hd := hr.hasFDerivAt
    rw [he] at hd
    have ha : HasFDerivAt f A z := hasFDerivAt_of_restrictScalars ℝ hd rfl
    exact ha.differentiableAt
  · intro h
    rw [re_add_im, (realApprox h).fderiv]
    change deriv f z = 1 * deriv f z
    ring
end Arche.Lessons.ComplexAnalysis.CauchyRiemann
