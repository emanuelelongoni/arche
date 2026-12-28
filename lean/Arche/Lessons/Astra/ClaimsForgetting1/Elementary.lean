import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Elementary
noncomputable section

theorem sides {X Y : Type*} (f : X → Y) :
    (Function.Injective f ↔ Function.Surjective (Set.preimage f)) ∧
    (Function.Surjective f ↔ Function.Injective (Set.preimage f)) := by
  constructor
  · constructor
    · exact fun h S => ⟨f '' S,Set.preimage_image_eq S h⟩
    intro h x y e
    obtain ⟨U,hu⟩ := h {y}
    have hx : x ∈ f ⁻¹' U := by
      rw [Set.mem_preimage,e,← Set.mem_preimage,hu]; simp
    rwa [hu,Set.mem_singleton_iff] at hx
  constructor
  · intro h U V e
    ext y
    obtain ⟨x,rfl⟩ := h y
    exact Set.ext_iff.mp e x
  intro h y
  have he : Set.range f = Set.univ := h (by simp)
  change y ∈ Set.range f
  rw [he]; trivial

theorem distribute : ∃ (A B C : Type), Finite A ∧ Finite B ∧ Finite C ∧
    ¬ Nonempty ((A ⊕ (B × C)) ≃ ((A ⊕ B) × (A ⊕ C))) := by
  refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,?_⟩
  rintro ⟨e⟩
  have := Fintype.card_congr e
  simp at this

theorem distributive {L : Type*} [Lattice L]
    (h : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) (a b c : L) :
    a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [h,inf_eq_right.mpr (show a ≤ a ⊔ b from le_sup_left),inf_comm (a ⊔ b),h,← sup_assoc,
    sup_eq_left.mpr (show c ⊓ a ≤ a from inf_le_right),inf_comm c]

open CategoryTheory CategoryTheory.Limits
theorem start {C : Type*} [Category C] (A B : C) :
    (IsInitial A → IsInitial B → ∃! _ : A ≅ B, True) ∧
    (IsTerminal A → IsTerminal B → ∃! _ : A ≅ B, True) := by
  constructor
  · exact fun a b => ⟨a.uniqueUpToIso b,trivial,fun e _ => Iso.ext (a.hom_ext _ _)⟩
  exact fun a b => ⟨a.uniqueUpToIso b,trivial,fun e _ => Iso.ext (b.hom_ext _ _)⟩
end
end Arche.Lessons.Astra.ClaimsForgetting1.Elementary
