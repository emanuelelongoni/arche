import Mathlib

namespace Arche.Lessons.NoncommutativeRings.UnitOneMinus

open Module LinearMap Submodule
noncomputable section

/-- ring.noncomm.unit-one-minus.proof -/
theorem inverse {R : Type*} [Ring R] (a b u : R)
    (h : (1-a*b)*u = 1) (k : u*(1-a*b) = 1) :
    (1-b*a)*(1+b*u*a) = 1 ∧ (1+b*u*a)*(1-b*a) = 1 := by
  constructor
  · have e : a*b*u = u-1 := by
      rw [sub_mul, one_mul] at h
      conv_rhs => rhs; rw [← h]
      abel
    calc
      _ = 1-b*a+b*u*a-b*(a*b*u)*a := by noncomm_ring
      _ = 1 := by rw [e]; noncomm_ring
  · have e : u*a*b = u-1 := by
      rw [mul_sub, mul_one, ← mul_assoc] at k
      conv_rhs => rhs; rw [← k]
      abel
    calc
      _ = 1-b*a+b*u*a-b*(u*a*b)*a := by noncomm_ring
      _ = 1 := by rw [e]; noncomm_ring

private theorem transfer {R : Type*} [Ring R] (a b : R) (h : IsUnit (1-a*b)) :
    IsUnit (1-b*a) := by
  obtain ⟨u,hu⟩ := h
  have inv := inverse a b (↑u⁻¹) (by rw [← hu]; exact u.mul_inv)
    (by rw [← hu]; exact u.inv_mul)
  exact ⟨⟨_,_,inv.1,inv.2⟩,rfl⟩

/-- ring.noncomm.unit-one-minus.proof, the matrix remark in operator form. -/
theorem eigen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Module.End K V) (c : K) (hc : c ≠ 0) :
    (A*B).HasEigenvalue c ↔ (B*A).HasEigenvalue c := by
  have normalize (T : Module.End K V) :
      T.HasEigenvalue c ↔ ¬ IsUnit (1 - c⁻¹ • T) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
    have unit := (isUnit_iff_ne_zero.mpr hc).map (algebraMap K (Module.End K V))
    have e : algebraMap K (Module.End K V) c - T =
        algebraMap K (Module.End K V) c * (1 - c⁻¹ • T) := by
      rw [mul_sub,mul_one,← Algebra.smul_def,smul_inv_smul₀ hc]
    rw [e, IsUnit.mul_iff, and_iff_right unit]
  rw [normalize,normalize,← smul_mul_assoc,← mul_smul_comm]
  exact not_congr ⟨transfer _ _,transfer _ _⟩

end
end Arche.Lessons.NoncommutativeRings.UnitOneMinus
