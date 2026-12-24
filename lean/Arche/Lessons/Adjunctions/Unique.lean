import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Unique
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

variable (a : F ⊣ G) (b : F' ⊣ G)

def claim : Prop :=
  ∃ α : F ⟶ F', (∀ X, a.unit.app X ≫ G.map (α.app X) = b.unit.app X) ∧
    IsIso α ∧ ∀ γ : F ⟶ F', (∀ X, a.unit.app X ≫ G.map (γ.app X) = b.unit.app X) → γ = α

def via : F ⟶ F' where
  app X := F.map (b.unit.app X) ≫ a.counit.app _
  naturality X Y f := by
    erw [← Category.assoc, ← F.map_comp, ← b.unit_naturality, F.map_comp,
      Category.assoc, a.counit_naturality, Category.assoc]

lemma compatible (X : C) : a.unit.app X ≫ G.map ((via a b).app X) = b.unit.app X := by
  change a.unit.app X ≫ G.map (F.map _ ≫ _) = _
  erw [G.map_comp, ← Category.assoc, a.unit_naturality, Category.assoc,
    a.right_triangle_components, Category.comp_id]

lemma cancelVia : via a b ≫ via b a = 𝟙 F := by
  ext X
  apply (a.homEquiv X (F.obj X)).injective
  change a.unit.app X ≫ G.map ((via a b).app X ≫ (via b a).app X) =
    a.unit.app X ≫ G.map (𝟙 _)
  erw [G.map_comp, ← Category.assoc, compatible, compatible, G.map_id, Category.comp_id]

lemma uniqueMap (α γ : F ⟶ F')
    (p : ∀ X, a.unit.app X ≫ G.map (α.app X) = b.unit.app X)
    (q : ∀ X, a.unit.app X ≫ G.map (γ.app X) = b.unit.app X) : γ = α := by
  ext X
  exact (a.homEquiv X _).injective ((q X).trans (p X).symm)

/-- cat.adjunction.unique.proof-by-units -/
theorem units : claim a b :=
  ⟨via a b, compatible a b, ⟨via b a, cancelVia a b, cancelVia b a⟩,
    fun γ => uniqueMap a b _ γ (compatible a b)⟩

def transfer (X : C) (Y : D) := (b.homEquiv X Y).trans (a.homEquiv X Y).symm

def component (X : C) := transfer a b X _ (𝟙 (F'.obj X))

lemma represented (X : C) {Y : D} (k : F'.obj X ⟶ Y) :
    component a b X ≫ k = transfer a b X Y k := by
  unfold component transfer
  simp only [Equiv.trans_apply, ← a.homEquiv_naturality_right_symm,
    ← b.homEquiv_naturality_right, Category.id_comp]

lemma inverse (X : C) : component a b X ≫ component b a X = 𝟙 _ := by
  erw [represented]
  simp [component, transfer]

lemma atIdentity (X : C) :
    a.unit.app X ≫ G.map (component a b X) = b.unit.app X := by
  change a.homEquiv X _ (component a b X) = _
  unfold component transfer
  erw [Equiv.trans_apply, Equiv.apply_symm_apply]
  change b.unit.app X ≫ G.map (𝟙 _) = _
  erw [G.map_id, Category.comp_id]

/-- cat.adjunction.unique.proof-by-yoneda -/
theorem yoneda : claim a b := by
  let e (X : C) : F.obj X ≅ F'.obj X :=
    ⟨component a b X, component b a X, inverse a b X, inverse b a X⟩
  have nat (X Y : C) (f : X ⟶ Y) :
      F.map f ≫ (e Y).hom = (e X).hom ≫ F'.map f := by
    apply (a.homEquiv X _).injective
    change a.unit.app X ≫ G.map (F.map f ≫ component a b Y) =
      a.unit.app X ≫ G.map (component a b X ≫ F'.map f)
    erw [G.map_comp, G.map_comp (component a b X) (F'.map f), ← Category.assoc, a.unit_naturality,
      Category.assoc, atIdentity, ← Category.assoc, atIdentity, b.unit_naturality]
  let i := NatIso.ofComponents e (fun f => nat _ _ f)
  exact ⟨i.hom, atIdentity a b, inferInstance, fun γ => uniqueMap a b _ γ (atIdentity a b)⟩

end Arche.Lessons.Adjunctions.Unique
