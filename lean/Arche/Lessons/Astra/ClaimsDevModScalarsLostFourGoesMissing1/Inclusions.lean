import Arche.Lessons.Next.N9Scalars.FalseInclusion
import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Inclusions
noncomputable section

open TensorProduct Arche.Lessons.Next.N9Scalars.FalseInclusion

theorem even :
    (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) = 0 ∧
    ∃ g : ZMod 2 ⊗[ℤ] evens →+ ZMod 2,
      (∀ m k, g (m ⊗ₜ[ℤ] twice k) = (k : ZMod 2) * m) ∧
      g (1 ⊗ₜ[ℤ] twice 1) = 1 :=
  ⟨zero_among_all, value.toAddMonoidHom, value_tmul, (value_tmul 1 1).trans (by decide)⟩

theorem rationals {B : Type*} [AddCommGroup B] (A : AddSubgroup B) :
    Function.Injective (A.subtype.toIntLinearMap.lTensor ℚ) := by
  let i := A.subtype.toIntLinearMap
  let j := TensorProduct.mk ℤ ℚ A 1
  let k := TensorProduct.mk ℤ ℚ B 1
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨⟨a,s⟩,eq⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) j z
  change s • z = j a at eq
  have vanish : k (i a) = 0 := by
    have e : k (i a) = i.lTensor ℚ (j a) := by simp [j,k]
    rw [e, ← eq, Submonoid.smul_def, map_smul, show i.lTensor ℚ z = 0 from hz, smul_zero]
  obtain ⟨m,hm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) k).mp vanish
  apply IsLocalizedModule.smul_injective j s
  change s • z = s • (0 : ℚ ⊗[ℤ] A)
  rw [eq, smul_zero]
  apply (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) j).mpr
  exact ⟨m, Subtype.ext hm⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Inclusions
