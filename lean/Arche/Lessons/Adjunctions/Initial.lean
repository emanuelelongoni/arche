import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Initial

universe u v
variable {E : Type u} [Category.{v} E] [HasLimits E]

/-- cat.adjunction.initial.proof: equalize every endomorphism of the product. -/
theorem initial {ι : Type v} (S : ι → E)
    (reach : ∀ X, ∃ i, Nonempty (S i ⟶ X)) : HasInitial E := by
  let W := ∏ᶜ S
  have weak (X : E) : Nonempty (W ⟶ X) := by
    obtain ⟨i, ⟨f⟩⟩ := reach X
    exact ⟨Pi.π S i ≫ f⟩
  let d : (W ⟶ W) → (W ⟶ W) := id
  let I := wideEqualizer d
  let e : I ⟶ W := wideEqualizer.ι d
  have fixed (a : W ⟶ W) : e ≫ a = e := by
    calc
      _ = e ≫ 𝟙 W := wideEqualizer.condition d a (𝟙 W)
      _ = _ := Category.comp_id _
  have : Mono e := by unfold e; infer_instance
  have unique (X : E) (f g : I ⟶ X) : f = g := by
    let k := equalizer.ι f g
    obtain ⟨t⟩ := weak (equalizer f g)
    have section_eq : (e ≫ t) ≫ k = 𝟙 I := by
      apply (cancel_mono e).mp
      simpa only [Category.assoc, Category.id_comp] using fixed (t ≫ k ≫ e)
    calc
      f = ((e ≫ t) ≫ k) ≫ f := by rw [section_eq, Category.id_comp]
      _ = ((e ≫ t) ≫ k) ≫ g := by
        simp only [Category.assoc, show k ≫ f = k ≫ g from equalizer.condition f g]
      _ = g := by rw [section_eq, Category.id_comp]
  let : ∀ X : E, Unique (I ⟶ X) := fun X =>
    ⟨⟨e ≫ (weak X).some⟩, fun f => unique X f _⟩
  exact hasInitial_of_unique I
end Arche.Lessons.Adjunctions.Initial
