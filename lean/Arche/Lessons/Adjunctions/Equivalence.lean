import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Equivalence
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

def Inverse (F : C ⥤ D) :=
  ∃ G : D ⥤ C, Nonempty (𝟭 C ≅ F ⋙ G) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

def AdjIso (F : C ⥤ D) :=
  ∃ G : D ⥤ C, ∃ a : F ⊣ G, IsIso a.unit ∧ IsIso a.counit

lemma conjugate (η : 𝟭 C ≅ F ⋙ G) {X Y : C} (f : X ⟶ Y) :
    G.map (F.map f) = η.inv.app X ≫ f ≫ η.hom.app Y := by
  have n : f ≫ η.hom.app Y = η.hom.app X ≫ G.map (F.map f) := η.hom.naturality f
  rw [n]
  simp

lemma faithful (η : 𝟭 C ≅ F ⋙ G) : F.Faithful := by
  constructor
  intro X Y f g h
  have e := congrArg G.map h
  rw [conjugate η, conjugate η, cancel_epi, cancel_mono] at e
  exact e

lemma first (h : Inverse F) : F.IsEquivalence := by
  obtain ⟨G, ⟨η⟩, ⟨θ⟩⟩ := h
  have ff := faithful η
  have gf := faithful θ.symm
  have full : F.Full := by
    constructor
    intro X Y k
    refine ⟨η.hom.app X ≫ G.map k ≫ η.inv.app Y, gf.map_injective ?_⟩
    rw [conjugate η]
    simp
  exact ⟨ff, full, ⟨fun B => ⟨G.obj B, ⟨θ.app B⟩⟩⟩⟩

lemma second (F : C ⥤ D) [F.IsEquivalence] : AdjIso F := by
  let ε := F.objObjPreimageIso
  let e (A : C) (B : D) : (F.obj A ⟶ B) ≃ (A ⟶ F.objPreimage B) :=
    { toFun h := F.preimage (h ≫ (ε B).inv)
      invFun f := F.map f ≫ (ε B).hom
      left_inv h := by simp
      right_inv f := by apply F.map_injective; simp }
  have nat (X' X : C) (Y : D) (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
      e X' Y (F.map f ≫ g) = f ≫ e X Y g := by
    apply F.map_injective
    simp [e]
  let R := Adjunction.rightAdjointOfEquiv e nat
  let a : F ⊣ R := Adjunction.adjunctionOfEquivRight e nat
  have counit (B : D) : IsIso (a.counit.app B) := by
    change IsIso (F.map (𝟙 (F.objPreimage B)) ≫ (ε B).hom)
    rw [F.map_id, Category.id_comp]
    infer_instance
  have unit (A : C) : IsIso (a.unit.app A) := by
    have h : F.map (a.unit.app A) = inv (a.counit.app (F.obj A)) := by
      apply (cancel_mono (a.counit.app (F.obj A))).mp
      erw [a.left_triangle_components, IsIso.inv_hom_id]
    let g : R.obj (F.obj A) ⟶ A := F.preimage (a.counit.app (F.obj A))
    refine ⟨g, F.map_injective ?_, F.map_injective ?_⟩
    · erw [F.map_comp, h, F.map_preimage, IsIso.inv_hom_id, F.map_id]
    · erw [F.map_comp, h, F.map_preimage, IsIso.hom_inv_id, F.map_id]
  exact ⟨R, a, NatIso.isIso_of_isIso_app _, NatIso.isIso_of_isIso_app _⟩

/-- cat.adjunction.equivalence.proof -/
theorem characterize (F : C ⥤ D) :
    (Inverse F ↔ F.IsEquivalence) ∧ (F.IsEquivalence ↔ AdjIso F) := by
  have third : AdjIso F → Inverse F := by
    rintro ⟨G, a, h, k⟩
    exact ⟨G, ⟨asIso a.unit⟩, ⟨asIso a.counit⟩⟩
  exact ⟨⟨first, fun h => third (second F)⟩, ⟨fun h => second F, fun h => first (third h)⟩⟩

end Arche.Lessons.Adjunctions.Equivalence
