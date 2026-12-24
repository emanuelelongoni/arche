import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check05

open SemidirectProduct

variable {G : Type*} [Group G]

theorem certificate (N H : Subgroup G) [N.Normal] :
    ∃ (φ : H →* MulAut N) (μ : N ⋊[φ] H →* G),
      (∀ h n, (φ h n : G) = (h : G) * n * (h : G)⁻¹) ∧
      (∀ p, μ p = (p.left : G) * p.right) ∧
      ((∀ g : G, ∃ n : N, ∃ h : H, (n : G) * h = g) ↔ Function.Surjective μ) ∧
      (N ⊓ H = ⊥ ↔ Function.Injective μ) := by
  have hn : H ≤ Subgroup.normalizer (N : Set G) := by rw [N.normalizer_eq_top]; exact le_top
  refine ⟨_, monoidHomSubgroup hn, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · constructor
    · intro cover g
      obtain ⟨n,h,rfl⟩ := cover g
      exact ⟨⟨n,h⟩, rfl⟩
    · intro onto g
      obtain ⟨p,rfl⟩ := onto g
      exact ⟨p.left,p.right,rfl⟩
  · rw [injective_iff_map_eq_one]
    constructor
    · intro dis p hp
      change (p.left : G) * p.right = 1 at hp
      have eq := eq_inv_of_mul_eq_one_left hp
      have hx : (p.left : G) ∈ N ⊓ H := ⟨p.left.property, eq.symm ▸ H.inv_mem p.right.property⟩
      rw [dis, Subgroup.mem_bot] at hx
      rw [hx, one_mul] at hp
      exact SemidirectProduct.ext (Subtype.ext hx) (Subtype.ext hp)
    · intro ker
      apply bot_unique
      intro x hx
      have he := ker ⟨⟨x,hx.1⟩,⟨x⁻¹,H.inv_mem hx.2⟩⟩ (show x * x⁻¹ = 1 from mul_inv_cancel x)
      exact congrArg (fun p => (p.left : G)) he

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check05
