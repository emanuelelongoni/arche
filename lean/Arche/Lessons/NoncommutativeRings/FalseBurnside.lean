import Mathlib

namespace Arche.Lessons.NoncommutativeRings.FalseBurnside

open Module LinearMap Submodule
noncomputable section

open Complex
def L := Algebra.lmul ℝ ℂ
def A := L.range

/-- ring.noncomm.false-burnside.witness, using real and imaginary coordinates. -/
theorem witness :
    Function.Injective L ∧
    (∀ z x : ℂ, (L z x).re = z.re*x.re - z.im*x.im ∧
      (L z x).im = z.im*x.re + z.re*x.im) ∧
    (∀ U : Submodule ℝ ℂ, (∀ a ∈ A, ∀ x ∈ U, a x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    finrank ℝ A = 2 ∧ finrank ℝ (Module.End ℝ ℂ) = 4 ∧ A ≠ ⊤ ∧
    (∀ T : Module.End ℝ ℂ, (∀ S ∈ A, ∀ x, T (S x) = S (T x)) ↔ T ∈ A) := by
  have inj : Function.Injective L := Algebra.lmul_injective ..
  have coords (z x : ℂ) : (L z x).re = z.re*x.re - z.im*x.im ∧
      (L z x).im = z.im*x.re + z.re*x.im := by
    change (z*x).re = _ ∧ (z*x).im = _
    simp [Complex.mul_re,Complex.mul_im,add_comm]
  have irr (U : Submodule ℝ ℂ) (h : ∀ a ∈ A, ∀ x ∈ U, a x ∈ U) : U = ⊥ ∨ U = ⊤ := by
    by_cases hz : U = ⊥
    · exact .inl hz
    obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    have rot : I*x ∈ U := h _ ⟨I,rfl⟩ _ hx
    right
    apply eq_top_iff.mpr
    intro y _
    let z := y/x
    have e : y = z.re • x + z.im • (I*x) := by
      rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]
      exact (div_mul_cancel₀ y ne).symm
    rw [e]
    exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ rot)
  have dim : finrank ℝ A = 2 := by
    exact (LinearEquiv.ofInjective L.toLinearMap inj).finrank_eq.symm.trans Complex.finrank_real_complex
  have allDim : finrank ℝ (Module.End ℝ ℂ) = 4 := by
    change finrank ℝ (ℂ →ₗ[ℝ] ℂ) = 4
    rw [Module.finrank_linearMap,Complex.finrank_real_complex]
  have proper : A ≠ ⊤ := by
    intro e
    have d : finrank ℝ (⊤ : Subalgebra ℝ (Module.End ℝ ℂ)) = 4 :=
      (finrank_top ℝ (Module.End ℝ ℂ)).trans allDim
    rw [e,d] at dim
    contradiction
  refine ⟨inj,coords,irr,dim,allDim,proper,fun T => ⟨fun h => ?_,?_⟩⟩
  · refine ⟨T 1,LinearMap.ext fun x => ?_⟩
    have hx : T (x*1) = x*T 1 := h _ ⟨x,rfl⟩ 1
    rw [mul_one,mul_comm] at hx
    exact hx.symm
  · rintro ⟨z,rfl⟩ _ ⟨w,rfl⟩ x
    exact mul_left_comm z w x

end
end Arche.Lessons.NoncommutativeRings.FalseBurnside
