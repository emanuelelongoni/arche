import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.FourForms
universe v w u t j k
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
variable {F F' : C ⥤ D} {G : D ⥤ C}

def Universal (G : D ⥤ C) (A : C) (X : D) (u : A ⟶ G.obj X) :=
  ∀ B : D, Function.Bijective (fun h : X ⟶ B => u ≫ G.map h)

def Arrows (G : D ⥤ C) := ∀ A : C, ∃ X : D, ∃ u : A ⟶ G.obj X, Universal G A X u

-- Representability as a family of hom bijections, allowing unequal hom universes.
def Represents (G : D ⥤ C) (A : C) (X : D) :=
  ∃ e : ∀ B : D, (X ⟶ B) ≃ (A ⟶ G.obj B),
    ∀ {B B' : D} (h : X ⟶ B) (k : B ⟶ B'), e B' (h ≫ k) = e B h ≫ G.map k

lemma evaluate {A : C} {X : D} (e : ∀ B : D, (X ⟶ B) ≃ (A ⟶ G.obj B))
    (nat : ∀ {B B' : D} (h : X ⟶ B) (k : B ⟶ B'), e B' (h ≫ k) = e B h ≫ G.map k) :
    ∀ B (k : X ⟶ B), e B k = e X (𝟙 X) ≫ G.map k := by
  intro B k
  simpa only [Category.id_comp] using nat (𝟙 X) k

lemma fromHom (a : Adjunction.CoreHomEquiv F G) (A : C) :
    Universal G A (F.obj A) (a.homEquiv A _ (𝟙 _)) := by
  intro B
  have eq := evaluate (G := G) (a.homEquiv A) (fun h k => a.homEquiv_naturality_right h k)
  simp_rw [← eq]
  exact (a.homEquiv A B).bijective

lemma construct (h : Arrows G) : ∃ F : C ⥤ D, Nonempty (F ⊣ G) := by
  choose X u hu using h
  let e (A : C) (B : D) := Equiv.ofBijective _ (hu A B)
  let m {A A' : C} (f : A ⟶ A') := (e A (X A')).symm (f ≫ u A')
  have law {A A' : C} (f : A ⟶ A') : u A ≫ G.map (m f) = f ≫ u A' :=
    (e A _).apply_symm_apply _
  let L : C ⥤ D :=
    { obj := X
      map := m
      map_id A := by
        apply (hu A _).1
        dsimp only
        rw [law, G.map_id, Category.id_comp, Category.comp_id]
      map_comp f g := by
        apply (hu _ _).1
        dsimp only
        rw [law, G.map_comp, ← Category.assoc, law, Category.assoc, Category.assoc, law] }
  let η : 𝟭 C ⟶ L ⋙ G := { app := u, naturality := fun _ _ f => (law f).symm }
  let p (B : D) := (e (G.obj B) B).symm (𝟙 _)
  have tri (B : D) : u (G.obj B) ≫ G.map (p B) = 𝟙 _ := (e _ B).apply_symm_apply _
  let ε : G ⋙ L ⟶ 𝟭 D :=
    { app := p
      naturality B B' f := by
        apply (hu (G.obj B) B').1
        change u _ ≫ G.map (m (G.map f) ≫ p B') = u _ ≫ G.map (p B ≫ f)
        rw [G.map_comp, G.map_comp (p B) f, ← Category.assoc, law, Category.assoc,
          tri, Category.comp_id, ← Category.assoc, tri, Category.id_comp] }
  refine ⟨L, ⟨⟨η, ε, ?_, tri⟩⟩⟩
  intro A
  apply (hu A (X A)).1
  change u A ≫ G.map (m (u A) ≫ p (X A)) = u A ≫ G.map (𝟙 _)
  rw [G.map_comp, ← Category.assoc, law, Category.assoc, tri, G.map_id]

def toHom (a : F ⊣ G) : Adjunction.CoreHomEquiv F G where
  homEquiv A B :=
    { toFun h := a.unit.app A ≫ G.map h
      invFun f := F.map f ≫ a.counit.app B
      left_inv h := by
        dsimp
        erw [F.map_comp, Category.assoc, a.counit_naturality, ← Category.assoc,
          a.left_triangle_components, Category.id_comp]
      right_inv f := by
        dsimp
        erw [G.map_comp, ← Category.assoc, a.unit_naturality, Category.assoc,
          a.right_triangle_components, Category.comp_id] }
  homEquiv_naturality_left_symm f g := by dsimp; rw [F.map_comp, Category.assoc]
  homEquiv_naturality_right h k := by dsimp; rw [G.map_comp, Category.assoc]

lemma representation (A : C) (X : D) :
    Represents G A X ↔ ∃ u : A ⟶ G.obj X, Universal G A X u := by
  constructor
  · rintro ⟨e, nat⟩
    refine ⟨e X (𝟙 X), fun B => ?_⟩
    simp_rw [← evaluate e nat]
    exact (e B).bijective
  · rintro ⟨u, h⟩
    refine ⟨fun B => Equiv.ofBijective _ (h B), ?_⟩
    intro B B' f g
    change u ≫ G.map (f ≫ g) = (u ≫ G.map f) ≫ G.map g
    rw [G.map_comp, Category.assoc]

/-- cat.adjunction.four-forms.proof -/
theorem four (G : D ⥤ C) :
    ((∃ F : C ⥤ D, Nonempty (Adjunction.CoreHomEquiv F G)) ↔ Arrows G) ∧
    (Arrows G ↔ ∃ F : C ⥤ D, Nonempty (F ⊣ G)) ∧
    (Arrows G ↔ ∀ A : C, ∃ X : D, Represents G A X) := by
  have ab : (∃ F : C ⥤ D, Nonempty (Adjunction.CoreHomEquiv F G)) → Arrows G := by
    rintro ⟨F, ⟨a⟩⟩ A
    exact ⟨_, _, fromHom a A⟩
  have ca : (∃ F : C ⥤ D, Nonempty (F ⊣ G)) →
      ∃ F : C ⥤ D, Nonempty (Adjunction.CoreHomEquiv F G) := by
    rintro ⟨F, ⟨a⟩⟩
    exact ⟨F, ⟨toHom a⟩⟩
  exact ⟨⟨ab, fun h => ca (construct h)⟩, ⟨construct, fun h => ab (ca h)⟩,
    forall_congr' fun A => exists_congr fun X => (representation A X).symm⟩

/-- cat.adjunction.four-forms.proof, recovery of the universal element. -/
theorem recover (a : F ⊣ G) (A : C) :
    (toHom a).homEquiv A _ (𝟙 (F.obj A)) = a.unit.app A ∧
    ∀ B (h : F.obj A ⟶ B), (toHom a).homEquiv A B h = a.unit.app A ≫ G.map h := by
  refine ⟨?_, fun _ _ => rfl⟩
  change a.unit.app A ≫ G.map (𝟙 _) = _
  erw [G.map_id, Category.comp_id]

end Arche.Lessons.Adjunctions.FourForms
