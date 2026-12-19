import Arche.Lessons.Category.Adjoint

/-!
# Two definitions of an adjunction

In x.cat.adjoint.two-definitions.solution, Lean's `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.AdjunctionDefinitions

open CategoryTheory
open Arche.Lessons.Category.Adjoint

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- cat.adjoint.unit-counit, definition with both triangles. -/
@[ext]
structure UnitAdjunction (F : C ⥤ D) (G : D ⥤ C) where
  /-- cat.adjoint.unit-counit, unit. -/
  unit : 𝟭 C ⟶ F ⋙ G
  /-- cat.adjoint.unit-counit, counit. -/
  counit : G ⋙ F ⟶ 𝟭 D
  /-- cat.adjoint.unit-counit, condition 1 in D. -/
  triangle_left : ∀ A : C, F.map (unit.app A) ≫ counit.app (F.obj A) = 𝟙 (F.obj A)
  /-- cat.adjoint.unit-counit, condition 2 in C. -/
  triangle_right : ∀ B : D, unit.app (G.obj B) ≫ G.map (counit.app B) = 𝟙 (G.obj B)

variable {F : C ⥤ D} {G : D ⥤ C} {A A' : C} {B B' : D}

/-- x.cat.adjoint.two-definitions.solution, step 1. Inverse image of the identity of GB. -/
def counitComponent (φ : HomAdjunction F G) (B : D) : F.obj (G.obj B) ⟶ B :=
  (φ.transpose (G.obj B) B).symm (𝟙 _)

/-- x.cat.adjoint.two-definitions.solution, step 1. Postcompose the identity of FA. -/
theorem transpose_formula (φ : HomAdjunction F G) (d : F.obj A ⟶ B) :
    φ.transpose A B d = component φ A ≫ G.map d := by
  calc
    _ = φ.transpose A B (𝟙 (F.obj A) ≫ d) := by rw [Category.id_comp]
    _ = _ := φ.natural_right (A := A) (𝟙 _) d

/-- x.cat.adjoint.two-definitions.solution, step 1. Precompose the counit by F(f). -/
theorem transpose_counit (φ : HomAdjunction F G) (f : A ⟶ G.obj B) :
    φ.transpose A B (F.map f ≫ counitComponent φ B) = f := by
  calc
    _ = f ≫ φ.transpose (G.obj B) B (counitComponent φ B) :=
      φ.natural_left f (counitComponent φ B)
    _ = f ≫ 𝟙 (G.obj B) := by rw [counitComponent, Equiv.apply_symm_apply]
    _ = _ := Category.comp_id _

/-- x.cat.adjoint.two-definitions.solution, step 1. Apply the inverse bijection. -/
theorem inverse_formula (φ : HomAdjunction F G) (f : A ⟶ G.obj B) :
    (φ.transpose A B).symm f = F.map f ≫ counitComponent φ B := by
  have eq := congrArg (φ.transpose A B).symm (transpose_counit φ f)
  rw [Equiv.symm_apply_apply] at eq
  exact eq.symm

/-- x.cat.adjoint.two-definitions.solution, step 3. Both transposes equal G(h). -/
theorem counit_square (φ : HomAdjunction F G) (h : B ⟶ B') :
    counitComponent φ B ≫ h = F.map (G.map h) ≫ counitComponent φ B' := by
  apply (φ.transpose (G.obj B) B').injective
  calc
    _ = φ.transpose (G.obj B) B (counitComponent φ B) ≫ G.map h :=
      φ.natural_right (A := G.obj B) (counitComponent φ B) h
    _ = 𝟙 (G.obj B) ≫ G.map h := by rw [counitComponent, Equiv.apply_symm_apply]
    _ = G.map h := Category.id_comp _
    _ = _ := (transpose_counit φ (G.map h)).symm

/-- x.cat.adjoint.two-definitions.solution, step 4. Invert the unit at A. -/
theorem triangle_left_of_hom (φ : HomAdjunction F G) (A : C) :
    F.map (component φ A) ≫ counitComponent φ (F.obj A) = 𝟙 (F.obj A) := by
  rw [← inverse_formula φ (component φ A), component, Equiv.symm_apply_apply]

/-- x.cat.adjoint.two-definitions.solution, step 4. Transpose the counit at B. -/
theorem triangle_right_of_hom (φ : HomAdjunction F G) (B : D) :
    component φ (G.obj B) ≫ G.map (counitComponent φ B) = 𝟙 (G.obj B) := by
  rw [← transpose_formula φ (counitComponent φ B), counitComponent, Equiv.apply_symm_apply]

/-- x.cat.adjoint.two-definitions.solution, steps 2–4. Step 2 uses Adjoint.square. -/
def toUnit (φ : HomAdjunction F G) : UnitAdjunction F G where
  unit := { app := component φ, naturality := fun _ _ c => (square φ c).symm }
  counit := { app := counitComponent φ, naturality := fun _ _ h => (counit_square φ h).symm }
  triangle_left := triangle_left_of_hom φ
  triangle_right := triangle_right_of_hom φ

/-- x.cat.adjoint.two-definitions.solution, step 5. Forward map. -/
def T (u : UnitAdjunction F G) (A : C) (B : D) (d : F.obj A ⟶ B) : A ⟶ G.obj B :=
  u.unit.app A ≫ G.map d

/-- x.cat.adjoint.two-definitions.solution, step 5. Reverse map. -/
def S (u : UnitAdjunction F G) (A : C) (B : D) (f : A ⟶ G.obj B) : F.obj A ⟶ B :=
  F.map f ≫ u.counit.app B

/-- x.cat.adjoint.two-definitions.solution, step 5. Counit naturality and triangle 1. -/
theorem S_T (u : UnitAdjunction F G) (d : F.obj A ⟶ B) : S u A B (T u A B d) = d := by
  have n : F.map (G.map d) ≫ u.counit.app B = u.counit.app (F.obj A) ≫ d :=
    u.counit.naturality d
  calc
    _ = F.map (u.unit.app A) ≫ F.map (G.map d) ≫ u.counit.app B := by
      rw [S, T, F.map_comp, Category.assoc]
    _ = (F.map (u.unit.app A) ≫ u.counit.app (F.obj A)) ≫ d := by
      rw [n, Category.assoc]
    _ = 𝟙 (F.obj A) ≫ d := by rw [u.triangle_left]
    _ = d := Category.id_comp _

/-- x.cat.adjoint.two-definitions.solution, step 5. Unit naturality and triangle 2. -/
theorem T_S (u : UnitAdjunction F G) (f : A ⟶ G.obj B) : T u A B (S u A B f) = f := by
  have n : u.unit.app A ≫ G.map (F.map f) = f ≫ u.unit.app (G.obj B) :=
    (u.unit.naturality f).symm
  calc
    _ = (u.unit.app A ≫ G.map (F.map f)) ≫ G.map (u.counit.app B) := by
      rw [T, S, G.map_comp, Category.assoc]
    _ = f ≫ u.unit.app (G.obj B) ≫ G.map (u.counit.app B) := by
      rw [n, Category.assoc]
    _ = f ≫ 𝟙 (G.obj B) := by rw [u.triangle_right]
    _ = f := Category.comp_id _

/-- x.cat.adjoint.two-definitions.solution, step 6. Naturality in B. -/
theorem T_natural_right (u : UnitAdjunction F G) (d : F.obj A ⟶ B) (h : B ⟶ B') :
    T u A B' (d ≫ h) = T u A B d ≫ G.map h := by
  unfold T
  rw [G.map_comp, Category.assoc]

/-- x.cat.adjoint.two-definitions.solution, step 6. Naturality in A. -/
theorem T_natural_left (u : UnitAdjunction F G) (c : A ⟶ A') (d : F.obj A' ⟶ B) :
    T u A B (F.map c ≫ d) = c ≫ T u A' B d := by
  have n : u.unit.app A ≫ G.map (F.map c) = c ≫ u.unit.app A' :=
    (u.unit.naturality c).symm
  unfold T
  rw [G.map_comp, ← Category.assoc, n, Category.assoc]

/-- x.cat.adjoint.two-definitions.solution, steps 5–6. Assemble the natural bijections. -/
def toHom (u : UnitAdjunction F G) : HomAdjunction F G where
  transpose A B := ⟨T u A B, S u A B, S_T u, T_S u⟩
  natural_right := T_natural_right u
  natural_left := T_natural_left u

/-- x.cat.adjoint.two-definitions.solution, step 7. The family determines the structure. -/
theorem hom_ext {φ ψ : HomAdjunction F G} (h : φ.transpose = ψ.transpose) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- x.cat.adjoint.two-definitions.solution, step 7. Recover every transpose by step 1. -/
theorem return_hom (φ : HomAdjunction F G) : toHom (toUnit φ) = φ := by
  apply hom_ext
  funext A B
  apply Equiv.ext
  intro d
  exact (transpose_formula φ d).symm

/-- x.cat.adjoint.two-definitions.solution, step 8. Recover both families on identities. -/
theorem return_unit (u : UnitAdjunction F G) : toUnit (toHom u) = u := by
  apply UnitAdjunction.ext
  · apply NatTrans.ext
    funext A
    change u.unit.app A ≫ G.map (𝟙 (F.obj A)) = u.unit.app A
    rw [G.map_id]
    exact Category.comp_id (u.unit.app A)
  · apply NatTrans.ext
    funext B
    change F.map (𝟙 (G.obj B)) ≫ u.counit.app B = u.counit.app B
    rw [F.map_id, Category.id_comp]

/-- x.cat.adjoint.two-definitions.solution, steps 7–8. The inverse constructions. -/
def correspondence : HomAdjunction F G ≃ UnitAdjunction F G :=
  ⟨toUnit, toHom, return_hom, return_unit⟩

/-- x.cat.adjoint.two-definitions.solution, steps 1–8. Equivalence with all four formulas. -/
theorem two_definitions (F : C ⥤ D) (G : D ⥤ C) :
    ∃ e : HomAdjunction F G ≃ UnitAdjunction F G,
      (∀ φ A, (e φ).unit.app A = φ.transpose A (F.obj A) (𝟙 (F.obj A))) ∧
      (∀ φ B, (e φ).counit.app B = (φ.transpose (G.obj B) B).symm (𝟙 (G.obj B))) ∧
      (∀ u A B (d : F.obj A ⟶ B), (e.symm u).transpose A B d = u.unit.app A ≫ G.map d) ∧
      (∀ u A B (f : A ⟶ G.obj B),
        ((e.symm u).transpose A B).symm f = F.map f ≫ u.counit.app B) :=
  ⟨correspondence, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- x.cat.adjoint.two-definitions.solution, closing paragraph after step 8. Object emptiness. -/
theorem no_objects (F : C ⥤ D) (G : D ⥤ C) : IsEmpty C ↔ IsEmpty D :=
  ⟨fun h => ⟨fun B => h.false (G.obj B)⟩, fun h => ⟨fun A => h.false (F.obj A)⟩⟩

end Arche.Lessons.Category.AdjunctionDefinitions
