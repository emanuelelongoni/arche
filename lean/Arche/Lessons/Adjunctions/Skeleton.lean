import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Skeleton
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

def Strict (F : C ⥤ D) := Function.Bijective F.obj ∧ F.Full ∧ F.Faithful

lemma representatives (F : C ⥤ D) [F.Full] [F.Faithful]
    (h : ∀ B, ∃! X, Nonempty (F.obj X ≅ B)) : Skeletal C ∧ F.IsEquivalence := by
  have sk : Skeletal C := by
    rintro X Y ⟨i⟩
    exact (h (F.obj Y)).unique ⟨F.mapIso i⟩ ⟨Iso.refl _⟩
  have es : F.EssSurj := ⟨fun B => (h B).exists⟩
  exact ⟨sk, {}⟩

lemma chosen (C : Type u) [Category.{v} C] :
    Skeletal (Skeleton C) ∧ (fromSkeleton C).IsEquivalence := by
  apply representatives
  intro B
  refine ⟨toSkeleton B, ⟨fromSkeletonToSkeletonIso B⟩, ?_⟩
  rintro X ⟨i⟩
  exact (toSkeleton_fromSkeleton_obj X).symm.trans (congr_toSkeleton_of_iso i)

lemma strict (F : C ⥤ D) (s : Skeletal C) (t : Skeletal D) [F.IsEquivalence] :
    Strict F := by
  have sur : Function.Surjective F.obj := fun B =>
    ⟨F.objPreimage B, t ⟨F.objObjPreimageIso B⟩⟩
  have inj : Function.Injective F.obj := by
    intro X Y eq
    obtain ⟨f, hf⟩ := F.map_surjective (eqToHom eq)
    obtain ⟨g, hg⟩ := F.map_surjective (eqToHom eq.symm)
    have fg : f ≫ g = 𝟙 X := F.map_injective (by simp [hf, hg])
    have gf : g ≫ f = 𝟙 Y := F.map_injective (by simp [hf, hg])
    exact s ⟨⟨f, g, fg, gf⟩⟩
  exact ⟨⟨inj, sur⟩, inferInstance, inferInstance⟩

lemma compare {S : Type j} {T : Type k} [Category S] [Category T]
    (i : S ⥤ C) (l : T ⥤ D) [i.IsEquivalence] [l.IsEquivalence]
    (s : Skeletal S) (t : Skeletal T) :
    Nonempty (C ≌ D) ↔ ∃ H : S ⥤ T, Strict H := by
  constructor
  · rintro ⟨e⟩
    exact ⟨_, strict (i ⋙ e.functor ⋙ l.asEquivalence.inverse) s t⟩
  · rintro ⟨H, bij, full, faithful⟩
    have es : H.EssSurj := by
      constructor
      intro B
      obtain ⟨A, h⟩ := bij.2 B
      exact ⟨A, ⟨eqToIso h⟩⟩
    have he : H.IsEquivalence := {}
    exact ⟨i.asEquivalence.symm.trans (H.asEquivalence.trans l.asEquivalence)⟩

/-- cat.adjunction.skeleton.proof -/
theorem classification (C : Type u) (D : Type t) [Category.{v} C] [Category.{w} D] :
    (Skeletal (Skeleton C) ∧ (fromSkeleton C).IsEquivalence) ∧
    (∀ F : C ⥤ D, Skeletal C → Skeletal D → F.IsEquivalence → Strict F) ∧
    (Nonempty (C ≌ D) ↔ ∃ H : Skeleton C ⥤ Skeleton D, Strict H) :=
  ⟨chosen C, fun F s t _h => strict F s t,
    compare (fromSkeleton C) (fromSkeleton D) (chosen C).1 (chosen D).1⟩

end Arche.Lessons.Adjunctions.Skeleton
