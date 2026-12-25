import Arche.Lessons.First.W3Natural.Equivalences

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated in "Sets in the
mirror". `Type u` is the category of sets. `Initial I` says that there is exactly one arrow from `I` to each object.
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.Equivalences (Initial initial_iff map_iso false_opposite)

universe u v₁ v₂ u₁ u₂

/-- "Every arrow that ends at an initial object is an isomorphism." -/
def Sentence (C : Type u₁) [Category.{v₁} C] : Prop := ∀ (I X : C) (k : X ⟶ I), Initial I → IsIso k

/-- The argument of the text. The arrow `u : Y → J` is compared with an arrow `F(X) → F(A)`. -/
theorem carried {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsEquivalence]
    (h : Sentence C) : Sentence D := by
  intro J Y u hJ
  obtain ⟨X, ⟨s⟩⟩ := Functor.EssSurj.mem_essImage F Y
  obtain ⟨A, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage F J
  have hA : Initial A := by
    refine (initial_iff F A).mpr fun Z => ?_
    obtain ⟨f, hf⟩ := hJ Z
    refine ⟨t.hom ≫ f, fun g => ?_⟩
    rw [← hf (t.inv ≫ g), t.hom_inv_id_assoc]
  obtain ⟨k, hk⟩ := F.map_surjective (s.hom ≫ u ≫ t.inv)
  have := h A X k hA
  obtain ⟨iso, -⟩ := map_iso F k
  have back : u = s.inv ≫ F.map k ≫ t.hom := by simp [hk]
  rw [back]
  infer_instance

/-- Claim `m5`. The sentence is true for the sets and false for the sets in the mirror. If `C` and `D` are
equivalent and it holds in `C`, it holds in `D`. So the sets are not equivalent to their mirror image. -/
theorem certificate :
    Sentence (Type u) ∧ ¬ Sentence (Type u)ᵒᵖ ∧
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D],
      Nonempty (C ≌ D) → Sentence C → Sentence D) ∧
    ¬ Nonempty (Type u ≌ (Type u)ᵒᵖ) := by
  obtain ⟨-, -, yes, no⟩ := false_opposite.{u}
  exact ⟨yes, no, fun _ _ _ _ ⟨e⟩ => carried e.functor, fun ⟨e⟩ => no (carried e.functor yes)⟩

end Arche.Developments.ComputerMisses.Claim5
