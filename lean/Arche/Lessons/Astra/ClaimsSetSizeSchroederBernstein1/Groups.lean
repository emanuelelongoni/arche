import Mathlib
import Arche.Lessons.GroupProofs.FreeUniversal2.MapsBetween

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Groups

open Function GroupProofs.FreeUniversal2.MapsBetween

abbrev F (n : ℕ) := FreeGroup (Fin n)

theorem piecewise {G H : Type*} [Group G] [Group H] (f : G →* H) (g : H →* G)
    (hf : Injective f) (hg : Injective g) :
    ∃ h : G → H, Bijective h ∧ ∀ x, h x = f x ∨ g (h x) = x :=
  Embedding.schroeder_bernstein_of_rel hf hg (fun x y => y = f x ∨ g y = x)
    (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)

/-- Lines one and two hold together. Even with this choice of the bijection,
line three fails for free groups on two and three generators. -/
theorem groups :
    (∀ {G H : Type*} [Group G] [Group H] (f : G →* H) (g : H →* G),
      Injective f → Injective g →
      ∃ h : G → H, Bijective h ∧ ∀ x, h x = f x ∨ g (h x) = x) ∧
    (¬ Nonempty (F 2 ≃* F 3)) ∧
    ∃ (f : F 2 →* F 3) (g : F 3 →* F 2) (h : F 2 → F 3),
      Injective f ∧ Injective g ∧ Bijective h ∧
      (∀ x, h x = f x ∨ g (h x) = x) ∧ ∃ x y, h (x*y) ≠ h x * h y := by
  have noIso : ¬ Nonempty (F 2 ≃* F 3) := by
    rintro ⟨e⟩
    have le := card_le_of_surjective (f := e.toMonoidHom) e.surjective
    simp at le
    have leNat : (3:ℕ) ≤ 2 := by exact_mod_cast le
    omega
  obtain ⟨K, ⟨e⟩⟩ := free_three_in_free_two
  let f : F 2 →* F 3 := FreeGroup.map (Fin.castLE (by decide : 2 ≤ 3))
  let g : F 3 →* F 2 := K.subtype.comp e.toMonoidHom
  have hf : Injective f := FreeGroup.map_injective (Fin.castLE_injective _)
  have hg : Injective g := Subtype.val_injective.comp e.injective
  obtain ⟨h, hb, hw⟩ := piecewise f g hf hg
  refine ⟨fun f g => piecewise f g, noIso, f, g, h, hf, hg, hb, hw, ?_⟩
  by_contra! hmul
  exact noIso ⟨{ Equiv.ofBijective h hb with map_mul' := hmul }⟩

end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Groups
