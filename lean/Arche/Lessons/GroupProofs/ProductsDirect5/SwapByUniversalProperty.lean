import Arche.Lessons.GroupProofs.ProductsDirect5.UniversalProperty

set_option autoImplicit false

/-!
# Swapping and relabelling the factors by the universal property
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.SwapByUniversalProperty

open UniversalProperty

universe k

/-- `H × G` with its projections in the other order has the property of a product of `G`, `H`. -/
theorem swapped_property {G H : Type*} [Group G] [Group H] :
    HasProductProperty.{_, _, _, k} (MonoidHom.snd H G) (MonoidHom.fst H G) := by
  intro K _ α β
  obtain ⟨ψ, _, ⟨h₁, h₂⟩, unique, _⟩ := maps_into_product.2.1 β α
  exact ⟨ψ, ⟨h₂, h₁⟩, fun χ hχ => unique χ hχ.2 hχ.1⟩

/-- Moving an isomorphism to the other side of an equation of homomorphisms. -/
theorem move {K A B : Type*} [Group K] [Group A] [Group B] (e : A ≃* B) (f : K →* A)
    (g : K →* B) : e.toMonoidHom.comp f = g ↔ f = e.symm.toMonoidHom.comp g := by
  constructor
  · rintro rfl; ext x; simp
  · rintro rfl; ext x; simp

/-- `G × H` with `λ ∘ p₁` and `μ ∘ p₂` has the property of a product of `G₀` and `H₀`. -/
theorem relabelled_property {G H G₀ H₀ : Type*} [Group G] [Group H] [Group G₀] [Group H₀]
    (left : G ≃* G₀) (right : H ≃* H₀) :
    HasProductProperty.{_, _, _, k} (left.toMonoidHom.comp (MonoidHom.fst G H))
      (right.toMonoidHom.comp (MonoidHom.snd G H)) := by
  intro K _ α β
  obtain ⟨ψ, _, ⟨h₁, h₂⟩, unique, _⟩ := maps_into_product.2.1
    (left.symm.toMonoidHom.comp α) (right.symm.toMonoidHom.comp β)
  refine ⟨ψ, ⟨?_, ?_⟩, fun χ hχ => unique χ ?_ ?_⟩
  · rw [MonoidHom.comp_assoc]; exact (move left _ _).mpr h₁
  · rw [MonoidHom.comp_assoc]; exact (move right _ _).mpr h₂
  · exact (move left _ _).mp (by rw [← MonoidHom.comp_assoc]; exact hχ.1)
  · exact (move right _ _).mp (by rw [← MonoidHom.comp_assoc]; exact hχ.2)

/-- Certifies `grp.products.product-commutative-associative.proof-by-universal-property`: the swap
`G × H → H × G` is an isomorphism, and so is `(g, h) ↦ (λ g, μ h)` for isomorphisms `λ`, `μ`. -/
theorem swap_and_relabel {G H : Type*} [Group G] [Group H] :
    (∃ σ : G × H ≃* H × G, ∀ g h, σ (g, h) = (h, g)) ∧
    ∀ {G₀ H₀ : Type*} [Group G₀] [Group H₀] (left : G ≃* G₀) (right : H ≃* H₀),
      ∃ e : G × H ≃* G₀ × H₀, ∀ g h, e (g, h) = (left g, right h) := by
  constructor
  · obtain ⟨e, formula, _⟩ := property_determines_product _ _ (swapped_property (G := G) (H := H))
    exact ⟨e.symm, fun g h => e.symm_apply_eq.mpr (formula (h, g)).symm⟩
  · intro G₀ H₀ _ _ left right
    obtain ⟨e, formula, _⟩ := property_determines_product _ _ (relabelled_property left right)
    exact ⟨e, fun g h => formula (g, h)⟩

end Arche.Lessons.GroupProofs.ProductsDirect5.SwapByUniversalProperty
