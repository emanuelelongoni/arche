import Arche.Lessons.Next.N9Scalars.FalseInclusion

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

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Inclusions
