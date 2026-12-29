import Mathlib.Analysis.Fourier.AddCircle

namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Circle

noncomputable section

abbrev PeriodOne := AddCircle (1 : ℝ)
abbrev Signal := C(PeriodOne, ℂ)

def shift (a : PeriodOne) : Signal →ₗ[ℂ] Signal where
  toFun f := f.comp ⟨fun x => x + a, continuous_id.add continuous_const⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

private theorem wave_shift (n : ℤ) (a : PeriodOne) :
    shift a (AddCircle.fourier n) = AddCircle.fourier n a • AddCircle.fourier n := by
  ext x
  change AddCircle.fourier n (x + a) = AddCircle.fourier n a * AddCircle.fourier n x
  rw [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    AddCircle.fourier_apply, AddCircle.fourier_apply, mul_comm]

theorem certificate : ∃ (T : Signal →ₗ[ℂ] Signal) (a b : ℂ), a ≠ b ∧
    (∀ (t : PeriodOne) (f : Signal), T (shift t f) = shift t (T f)) ∧
    T (AddCircle.fourier 1) = a • AddCircle.fourier 1 ∧
    T (AddCircle.fourier (-1)) = b • AddCircle.fourier (-1) := by
  let quarter : PeriodOne := ↑(1 / 4 : ℝ)
  have hplus : AddCircle.fourier 1 quarter = Complex.I := by
    rw [show quarter = ((1 / 4 : ℝ) : PeriodOne) by rfl, AddCircle.fourier_coe_apply]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have hminus : AddCircle.fourier (-1) quarter = -Complex.I := by
    rw [show quarter = ((1 / 4 : ℝ) : PeriodOne) by rfl, AddCircle.fourier_coe_apply]
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    push_cast
    ring
  refine ⟨shift quarter, Complex.I, -Complex.I, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Complex.im h
    norm_num at this
  · intro t f
    ext x
    change f (x + quarter + t) = f (x + t + quarter)
    rw [add_right_comm]
  · rw [wave_shift, hplus]
  · rw [wave_shift, hminus]

end

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Circle
