import Arche.Lessons.Simplicial.Chains
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Signs
open Arche.Lessons.Simplicial.Chains

/-- The two adjacent applications of a proposed cone rule. With ordinary
0-chains only the rule on boundaries is needed at the lower degree. -/
theorem signs {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [IsAddTorsionFree B]
    (d₀ : B →ₗ[ℤ] A) (d₁ : C →ₗ[ℤ] B) (d₂ : D →ₗ[ℤ] C)
    (p₀ : A →ₗ[ℤ] B) (p₁ : B →ₗ[ℤ] C) (p₂ : C →ₗ[ℤ] D)
    (c : C) (e : ℤ)
    (cone : d₂ (p₂ c) = c + e • p₁ (d₁ c))
    (side : d₁ (p₁ (d₁ c)) = d₁ c + e • p₀ (d₀ (d₁ c)))
    (base : d₀ (d₁ c) = 0) :
    d₁ (d₂ (p₂ c)) = d₁ c + e • d₁ c ∧
    (e = -1 → d₁ (d₂ (p₂ c)) = 0) ∧
    (e = 1 → d₁ (d₂ (p₂ c)) = (2:ℤ) • d₁ c ∧
      (d₁ (d₂ (p₂ c)) = 0 ↔ d₁ c = 0)) := by
  have h : d₁ (d₂ (p₂ c)) = d₁ c + e • d₁ c := by
    rw [cone, map_add, map_smul, side, base, map_zero, smul_zero, add_zero]
  refine ⟨h,fun he => by simp [h,he],fun he => ?_⟩
  have a : d₁ (d₂ (p₂ c)) = (2:ℤ) • d₁ c := by simp [h,he,two_smul]
  rw [a]
  exact ⟨rfl,by simp⟩

/-- In the ordinary edge case the apex terms cancel even though the
boundary of a single cone edge is its base vertex minus the apex. -/
lemma edge {V : Type} (a b p : V) :
    d ℤ (vtx ℤ p * (vtx ℤ b - vtx ℤ a)) = vtx ℤ b - vtx ℤ a := by
  have h (x : V) : d ℤ (vtx ℤ x) = 1 := by simpa using d_join ℤ x 1
  rw [d_join, map_sub,h,h,sub_self,mul_zero,sub_zero]

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Signs
