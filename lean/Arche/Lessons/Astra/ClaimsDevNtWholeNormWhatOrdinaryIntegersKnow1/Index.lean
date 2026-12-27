import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Index

/-- Multiplication on the two coefficients has determinant equal to the norm. -/
theorem index (a b d : ℤ) (h : a^2-d*b^2 ≠ 0) :
    ∃ H : AddSubgroup (ℤ × ℤ), (∀ p, p ∈ H ↔ ∃ x y : ℤ, p = (a*x+d*b*y, b*x+a*y)) ∧
      H.index = (a^2-d*b^2).natAbs := by
  let B := Module.Basis.finTwoProd ℤ
  let f := Matrix.toLin B B !![a,d*b; b,a]
  have eval (x y : ℤ) : f (x,y) = (a*x+d*b*y, b*x+a*y) :=
    Matrix.toLin_finTwoProd_apply _ _ _ _ _
  have det : LinearMap.det f = a^2-d*b^2 := by
    unfold f
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    rw [eval,eval,Prod.mk.injEq] at e
    obtain ⟨p,q⟩ := e
    apply Prod.ext
    · change x = u
      apply mul_left_cancel₀ h
      linear_combination a*p - d*b*q
    · change y = v
      apply mul_left_cancel₀ h
      linear_combination a*q - b*p
  refine ⟨(LinearMap.range f).toAddSubgroup, fun p => ?_, ?_⟩
  · change (∃ z, f z = p) ↔ _
    exact ⟨fun ⟨⟨x,y⟩,e⟩ => ⟨x,y,e.symm.trans (eval x y)⟩,
      fun ⟨x,y,e⟩ => ⟨(x,y),(eval x y).trans e.symm⟩⟩
  · rw [← det]
    exact (Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f inj)).symm

end Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Index
