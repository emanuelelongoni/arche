import Arche.Lessons.Monoidal.Strict
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Equivalence

/-! Steps 1 to 5 of cat.monoidal.coherence.proof: a monoidal category acts on itself by
multiplication from the left, and this gives an equivalent strict category. The main theorem is
in `Coherence.lean`. No coherence tactic is used. -/

set_option autoImplicit false

open CategoryTheory MonoidalCategory Arche.Lessons.Monoidal.Strict
namespace Arche.Lessons.Monoidal.Action
universe v u v' u'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Step 1. A strict category -/

variable (C) in
/-- The objects `(F, γ)` of the category `𝓔`. -/
structure Act where
  F : C ⥤ C
  γ : ∀ X Y : C, F.obj X ⊗ Y ≅ F.obj (X ⊗ Y)
  natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (F.map f ⊗ₘ g) ≫ (γ X' Y').hom = (γ X Y).hom ≫ F.map (f ⊗ₘ g)
  assoc : ∀ X Y Z : C, (α_ (F.obj X) Y Z).hom ≫ (γ X (Y ⊗ Z)).hom =
    (γ X Y).hom ▷ Z ≫ (γ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom

/-- The arrows `θ` of the category `𝓔`. -/
@[ext] structure ActHom (P Q : Act C) where
  θ : P.F ⟶ Q.F
  comm : ∀ X Y : C, (P.γ X Y).hom ≫ θ.app (X ⊗ Y) = θ.app X ▷ Y ≫ (Q.γ X Y).hom

instance : Category (Act C) where
  Hom := ActHom
  id P := ⟨𝟙 P.F, fun X Y => by simp⟩
  comp f g := ⟨f.θ ≫ g.θ, fun X Y => by
    rw [NatTrans.comp_app, NatTrans.comp_app, comp_whiskerRight, Category.assoc, ← g.comm,
      ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := ActHom.ext (Category.id_comp f.θ)
  comp_id f := ActHom.ext (Category.comp_id f.θ)
  assoc f g h := ActHom.ext (Category.assoc f.θ g.θ h.θ)

@[simp] lemma id_app (P : Act C) (X : C) : (ActHom.θ (𝟙 P)).app X = 𝟙 (P.F.obj X) := rfl
@[simp] lemma comp_app {P Q R : Act C} (f : P ⟶ Q) (g : Q ⟶ R) (X : C) :
    (ActHom.θ (f ≫ g)).app X = (ActHom.θ f).app X ≫ (ActHom.θ g).app X := rfl

lemma hom_ext {P Q : Act C} {f g : P ⟶ Q} (h : ∀ X, f.θ.app X = g.θ.app X) : f = g :=
  ActHom.ext (NatTrans.ext (funext h))

lemma Act.natural_left (P : Act C) {X X' : C} (f : X ⟶ X') (Y : C) :
    P.F.map f ▷ Y ≫ (P.γ X' Y).hom = (P.γ X Y).hom ≫ P.F.map (f ▷ Y) := by
  rw [← tensorHom_id, P.natural, tensorHom_id]

lemma Act.natural_right (P : Act C) (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    P.F.obj X ◁ g ≫ (P.γ X Y').hom = (P.γ X Y).hom ≫ P.F.map (X ◁ g) := by
  rw [← id_tensorHom, ← P.F.map_id, P.natural, id_tensorHom]

/-- An isomorphism of `𝓔` from the isomorphisms at all objects. -/
def mkIso {P Q : Act C} (e : P.F ≅ Q.F)
    (h : ∀ X Y : C, (P.γ X Y).hom ≫ e.hom.app (X ⊗ Y) = e.hom.app X ▷ Y ≫ (Q.γ X Y).hom) :
    P ≅ Q where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun X Y => by
    rw [← cancel_mono (e.hom.app (X ⊗ Y)), Category.assoc, Category.assoc, h,
      ← Category.assoc (e.inv.app X ▷ Y), ← comp_whiskerRight]
    simp⟩
  hom_inv_id := hom_ext fun X => e.hom_inv_id_app X
  inv_hom_id := hom_ext fun X => e.inv_hom_id_app X

/-- The product `(FF', F(γ') ∘ γ)`. -/
def Act.mul (P Q : Act C) : Act C where
  F := Q.F ⋙ P.F
  γ X Y := P.γ (Q.F.obj X) Y ≪≫ P.F.mapIso (Q.γ X Y)
  natural f g := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← Category.assoc, P.natural, Category.assoc, ← P.F.map_comp, Q.natural, P.F.map_comp]
  assoc X Y Z := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, comp_whiskerRight]
    rw [← Category.assoc, P.assoc, Category.assoc, Category.assoc, ← P.F.map_comp, Q.assoc,
      P.F.map_comp, P.F.map_comp, ← Category.assoc (P.F.map _ ▷ Z), P.natural_left,
      Category.assoc]

/-- The unit, the identity functor with `γ = 1`. -/
def Act.one : Act C where
  F := 𝟭 C
  γ X Y := Iso.refl _
  natural f g := by simp
  assoc X Y Z := by simp

/-- The product of `θ : F ⟶ G` and `θ' : F' ⟶ G'` is `θ_{G'X} ∘ F(θ'_X)`. -/
def mulHom {P P' Q Q' : Act C} (f : P ⟶ P') (g : Q ⟶ Q') : P.mul Q ⟶ P'.mul Q' where
  θ := { app X := P.F.map (g.θ.app X) ≫ f.θ.app (Q'.F.obj X)
         naturality X Y h := by
          simp only [Act.mul, Functor.comp_map, Functor.comp_obj, Category.assoc]
          rw [← f.θ.naturality, ← P.F.map_comp_assoc, ← P.F.map_comp_assoc, g.θ.naturality] }
  comm X Y := by
    simp only [Act.mul, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      comp_whiskerRight]
    rw [← P.F.map_comp_assoc, g.comm, P.F.map_comp_assoc, f.θ.naturality,
      ← Category.assoc (f.θ.app (Q'.F.obj X) ▷ Y), ← f.comm, Category.assoc,
      ← Category.assoc (P.F.map (g.θ.app X) ▷ Y), P.natural_left, Category.assoc]

@[simp] lemma mulHom_app {P P' Q Q' : Act C} (f : P ⟶ P') (g : Q ⟶ Q') (X : C) :
    (mulHom f g).θ.app X = P.F.map (g.θ.app X) ≫ f.θ.app (Q'.F.obj X) := rfl

instance : MonoidalCategoryStruct (Act C) where
  tensorObj := Act.mul
  tensorHom := mulHom
  whiskerLeft P _ _ g := mulHom (𝟙 P) g
  whiskerRight f Q := mulHom f (𝟙 Q)
  tensorUnit := Act.one
  associator P Q R := mkIso (Iso.refl _) fun X Y => by simp [Act.mul]
  leftUnitor P := mkIso (Iso.refl _) fun X Y => by simp [Act.mul, Act.one]
  rightUnitor P := mkIso (Iso.refl _) fun X Y => by simp [Act.mul, Act.one]

lemma tensorHom_app {P P' Q Q' : Act C} (f : P ⟶ P') (g : Q ⟶ Q') (X : C) :
    (ActHom.θ (f ⊗ₘ g)).app X = P.F.map (g.θ.app X) ≫ f.θ.app (Q'.F.obj X) := rfl
lemma whiskerLeft_app (P : Act C) {Q Q' : Act C} (g : Q ⟶ Q') (X : C) :
    (ActHom.θ (P ◁ g)).app X = P.F.map (g.θ.app X) := Category.comp_id _
lemma whiskerRight_app {P P' : Act C} (f : P ⟶ P') (Q : Act C) (X : C) :
    (ActHom.θ (f ▷ Q)).app X = f.θ.app (Q.F.obj X) := by
  change P.F.map (𝟙 (Q.F.obj X)) ≫ f.θ.app (Q.F.obj X) = f.θ.app (Q.F.obj X)
  rw [P.F.map_id, Category.id_comp]
lemma associator_app (P Q R : Act C) (X : C) :
    (ActHom.θ (α_ P Q R).hom).app X = 𝟙 (P.F.obj (Q.F.obj (R.F.obj X))) := rfl
lemma leftUnitor_app (P : Act C) (X : C) :
    (ActHom.θ (λ_ P).hom).app X = 𝟙 (P.F.obj X) := rfl
lemma rightUnitor_app (P : Act C) (X : C) :
    (ActHom.θ (ρ_ P).hom).app X = 𝟙 (P.F.obj X) := rfl
lemma tensor_F (P Q : Act C) : (P ⊗ Q).F = Q.F ⋙ P.F := rfl
lemma tensor_γ (P Q : Act C) (X Y : C) :
    ((P ⊗ Q).γ X Y).hom = (P.γ (Q.F.obj X) Y).hom ≫ P.F.map (Q.γ X Y).hom := rfl

/-- `𝓔` is a monoidal category. -/
instance : MonoidalCategory (Act C) where
  tensorHom_def {P P' Q Q'} f g := hom_ext fun X => by
    rw [comp_app, whiskerRight_app, whiskerLeft_app, tensorHom_app]
    exact f.θ.naturality (g.θ.app X)
  id_tensorHom_id P Q := hom_ext fun X => by
    rw [tensorHom_app]; exact (Category.comp_id _).trans (P.F.map_id _)
  tensorHom_comp_tensorHom {P P' P'' Q Q' Q''} f f' g g' := hom_ext fun X => by
    change (P.F.map (f'.θ.app X) ≫ f.θ.app (Q'.F.obj X)) ≫
        P'.F.map (g'.θ.app X) ≫ g.θ.app (Q''.F.obj X) =
      P.F.map (f'.θ.app X ≫ g'.θ.app X) ≫ f.θ.app (Q''.F.obj X) ≫ g.θ.app (Q''.F.obj X)
    have n : P.F.map (g'.θ.app X) ≫ f.θ.app (Q''.F.obj X) =
        f.θ.app (Q'.F.obj X) ≫ P'.F.map (g'.θ.app X) := f.θ.naturality (g'.θ.app X)
    rw [P.F.map_comp, Category.assoc, Category.assoc, ← Category.assoc (P.F.map (g'.θ.app X)), n,
      Category.assoc]
  whiskerLeft_id P Q := hom_ext fun X => by rw [whiskerLeft_app]; exact P.F.map_id _
  id_whiskerRight P Q := hom_ext fun X => by rw [whiskerRight_app]; rfl
  associator_naturality {P P' P'' Q Q' Q''} f g h := hom_ext fun X => by
    change (P.F.map (P'.F.map (h.θ.app X)) ≫ P.F.map (g.θ.app (Q''.F.obj X)) ≫
        f.θ.app (Q'.F.obj (Q''.F.obj X))) ≫ 𝟙 (Q.F.obj (Q'.F.obj (Q''.F.obj X))) =
      𝟙 (P.F.obj (P'.F.obj (P''.F.obj X))) ≫
        P.F.map (P'.F.map (h.θ.app X) ≫ g.θ.app (Q''.F.obj X)) ≫
          f.θ.app (Q'.F.obj (Q''.F.obj X))
    rw [Category.comp_id, Category.id_comp, P.F.map_comp, Category.assoc]
  leftUnitor_naturality {P Q} f := hom_ext fun X => by
    rw [comp_app, comp_app, whiskerLeft_app]
    exact (Category.comp_id (f.θ.app X)).trans (Category.id_comp (f.θ.app X)).symm
  rightUnitor_naturality {P Q} f := hom_ext fun X => by
    rw [comp_app, comp_app, whiskerRight_app]
    exact (Category.comp_id (f.θ.app X)).trans (Category.id_comp (f.θ.app X)).symm
  pentagon P Q R S := hom_ext fun X => by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app]
    change 𝟙 (P.F.obj (Q.F.obj (R.F.obj (S.F.obj X)))) ≫
        𝟙 (P.F.obj (Q.F.obj (R.F.obj (S.F.obj X)))) ≫
          P.F.map (𝟙 (Q.F.obj (R.F.obj (S.F.obj X)))) =
      𝟙 (P.F.obj (Q.F.obj (R.F.obj (S.F.obj X)))) ≫ 𝟙 (P.F.obj (Q.F.obj (R.F.obj (S.F.obj X))))
    rw [P.F.map_id, Category.comp_id, Category.comp_id]
  triangle P Q := hom_ext fun X => by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app]
    change 𝟙 (P.F.obj (Q.F.obj X)) ≫ P.F.map (𝟙 (Q.F.obj X)) = 𝟙 (P.F.obj (Q.F.obj X))
    rw [P.F.map_id, Category.comp_id]

lemma act_ext {F : C ⥤ C} {γ γ' : ∀ X Y : C, F.obj X ⊗ Y ≅ F.obj (X ⊗ Y)} {n n' a a'}
    (h : ∀ X Y, (γ X Y).hom = (γ' X Y).hom) : Act.mk F γ n a = Act.mk F γ' n' a' := by
  obtain rfl : γ = γ' := funext fun X => funext fun Y => Iso.ext (h X Y)
  rfl

lemma eqToHom_app {P Q : Act C} (h : P = Q) (X : C) :
    (ActHom.θ (eqToHom h)).app X = eqToHom (congrArg (fun R : Act C => R.F.obj X) h) := by
  subst h; rfl

/-- An arrow of `𝓔` between equal objects is the identity if its values are identities. -/
lemma eq_eqToHom {P Q : Act C} (h : P = Q) (f : P ⟶ Q)
    (k : ∀ X, f.θ.app X = eqToHom (congrArg (fun R : Act C => R.F.obj X) h)) :
    f = eqToHom h := hom_ext fun X => (k X).trans (eqToHom_app h X).symm

/-- `𝓔` is strict. For three factors both brackets give `FF'(γ'') ∘ F(γ') ∘ γ`. -/
instance : IsStrict (Act C) where
  assoc P Q R := act_ext fun X Y => by
    change ((P.γ (Q.F.obj (R.F.obj X)) Y).hom ≫ P.F.map (Q.γ (R.F.obj X) Y).hom) ≫
        P.F.map (Q.F.map (R.γ X Y).hom) =
      (P.γ (Q.F.obj (R.F.obj X)) Y).hom ≫
        P.F.map ((Q.γ (R.F.obj X) Y).hom ≫ Q.F.map (R.γ X Y).hom)
    rw [P.F.map_comp, Category.assoc]
  one_tensor P := act_ext fun X Y => Category.id_comp (P.γ X Y).hom
  tensor_one P := act_ext fun X Y => by
    change (P.γ X Y).hom ≫ P.F.map (𝟙 (X ⊗ Y)) = (P.γ X Y).hom
    rw [P.F.map_id, Category.comp_id]
  associator_hom P Q R := eq_eqToHom _ _ fun _ => rfl
  leftUnitor_hom P := eq_eqToHom _ _ fun _ => rfl
  rightUnitor_hom P := eq_eqToHom _ _ fun _ => rfl

/-! ### Step 2. One more triangle -/

/-- The computation with the pentagon for the objects `A, 1, X, Y`. -/
lemma behind (A X Y : C) :
    A ◁ ((α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom) = A ◁ ((λ_ X).hom ▷ Y) := by
  rw [← cancel_epi ((α_ A (𝟙_ C) X).hom ▷ Y ≫ (α_ A (𝟙_ C ⊗ X) Y).hom)]
  calc ((α_ A (𝟙_ C) X).hom ▷ Y ≫ (α_ A (𝟙_ C ⊗ X) Y).hom) ≫
        A ◁ ((α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom)
      = ((α_ A (𝟙_ C) X).hom ▷ Y ≫ (α_ A (𝟙_ C ⊗ X) Y).hom ≫ A ◁ (α_ (𝟙_ C) X Y).hom) ≫
          A ◁ (λ_ (X ⊗ Y)).hom := by
        rw [whiskerLeft_comp]; simp only [Category.assoc]
    _ = (α_ (A ⊗ 𝟙_ C) X Y).hom ≫ (α_ A (𝟙_ C) (X ⊗ Y)).hom ≫ A ◁ (λ_ (X ⊗ Y)).hom := by
        rw [MonoidalCategory.pentagon, Category.assoc]
    _ = (α_ (A ⊗ 𝟙_ C) X Y).hom ≫ (ρ_ A).hom ▷ (X ⊗ Y) := by rw [MonoidalCategory.triangle]
    _ = ((ρ_ A).hom ▷ X) ▷ Y ≫ (α_ A X Y).hom := (associator_naturality_left _ X Y).symm
    _ = ((α_ A (𝟙_ C) X).hom ▷ Y ≫ (A ◁ (λ_ X).hom) ▷ Y) ≫ (α_ A X Y).hom := by
        rw [← MonoidalCategory.triangle, comp_whiskerRight]
    _ = ((α_ A (𝟙_ C) X).hom ▷ Y ≫ (α_ A (𝟙_ C ⊗ X) Y).hom) ≫ A ◁ ((λ_ X).hom ▷ Y) := by
        rw [Category.assoc, associator_naturality_middle, Category.assoc]

/-- Step 2. -/
theorem unit_triangle (X Y : C) :
    (α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom = (λ_ X).hom ▷ Y := by
  have h := congrArg (· ≫ (λ_ (X ⊗ Y)).hom) (behind (𝟙_ C) X Y)
  simp only [leftUnitor_naturality] at h
  exact (cancel_epi _).1 h

/-! ### Step 3. Multiplication from the left -/

/-- The object `L(A) = (A ⊗ -, α_{A,X,Y})`. -/
def leftObj (A : C) : Act C where
  F := tensorLeft A
  γ X Y := α_ A X Y
  natural f g := by
    have h := associator_naturality (𝟙 A) f g
    rw [id_tensorHom, id_tensorHom] at h
    exact h
  assoc X Y Z := (MonoidalCategory.pentagon A X Y Z).symm

variable (C) in
/-- The functor `L`, with `L(f)_X = f ⊗ 1_X`. -/
def L : C ⥤ Act C where
  obj := leftObj
  map f := ⟨{ app X := f ▷ X, naturality _ _ g := whisker_exchange f g },
    fun X Y => (associator_naturality_left f X Y).symm⟩
  map_id A := hom_ext fun X => id_whiskerRight A X
  map_comp f g := hom_ext fun X => comp_whiskerRight f g X

lemma L_map_app {A B : C} (f : A ⟶ B) (X : C) : (ActHom.θ ((L C).map f)).app X = f ▷ X := rfl

/-- `(J_0)_X = λ_X⁻¹`. -/
def J₀ : 𝟙_ (Act C) ≅ (L C).obj (𝟙_ C) :=
  mkIso (NatIso.ofComponents (fun X => (λ_ X).symm)
    (fun f => leftUnitor_inv_naturality f)) fun X Y => by
    change 𝟙 _ ≫ (λ_ (X ⊗ Y)).inv = (λ_ X).inv ▷ Y ≫ (α_ (𝟙_ C) X Y).hom
    rw [Category.id_comp, ← cancel_mono (λ_ (X ⊗ Y)).hom, Iso.inv_hom_id, Category.assoc,
      unit_triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

/-- `(J_{A,B})_X = α_{A,B,X}⁻¹`. -/
def J (A B : C) : (L C).obj A ⊗ (L C).obj B ≅ (L C).obj (A ⊗ B) :=
  mkIso (NatIso.ofComponents (fun X => (α_ A B X).symm)
    (fun f => associator_inv_naturality_right A B f)) fun X Y => by
    change ((α_ A (B ⊗ X) Y).hom ≫ A ◁ (α_ B X Y).hom) ≫ (α_ A B (X ⊗ Y)).inv =
      (α_ A B X).inv ▷ Y ≫ (α_ (A ⊗ B) X Y).hom
    rw [Iso.comp_inv_eq, Category.assoc, ← MonoidalCategory.pentagon, ← Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

lemma J_app (A B X : C) : (ActHom.θ (J A B).hom).app X = (α_ A B X).inv := rfl
lemma J₀_app (X : C) : (ActHom.θ (J₀ (C := C)).hom).app X = (λ_ X).inv := rfl

/-- `L` is a monoidal functor. -/
def coreL : (L C).CoreMonoidal where
  εIso := J₀
  μIso := J
  μIso_hom_natural_left f B := hom_ext fun X => by
    rw [comp_app, comp_app, whiskerRight_app, J_app, J_app]
    exact associator_inv_naturality_left f B X
  μIso_hom_natural_right A f := hom_ext fun X => by
    rw [comp_app, comp_app, whiskerLeft_app, J_app, J_app]
    exact associator_inv_naturality_middle A f X
  associativity A B D := hom_ext fun X => by
    simp only [comp_app, whiskerRight_app, whiskerLeft_app, associator_app, J_app, L_map_app]
    change (α_ A B (D ⊗ X)).inv ≫ (α_ (A ⊗ B) D X).inv ≫ (α_ A B D).hom ▷ X =
      𝟙 _ ≫ A ◁ (α_ B D X).inv ≫ (α_ A (B ⊗ D) X).inv
    rw [Category.id_comp, Iso.inv_comp_eq, Iso.inv_comp_eq,
      ← Category.assoc, ← MonoidalCategory.pentagon]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id, Category.comp_id]
  left_unitality A := hom_ext fun X => by
    simp only [comp_app, whiskerRight_app, leftUnitor_app, J_app, J₀_app, L_map_app]
    change 𝟙 _ = (λ_ (A ⊗ X)).inv ≫ (α_ (𝟙_ C) A X).inv ≫ (λ_ A).hom ▷ X
    rw [← unit_triangle, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  right_unitality A := hom_ext fun X => by
    simp only [comp_app, whiskerLeft_app, rightUnitor_app, J_app, J₀_app, L_map_app]
    change 𝟙 _ = A ◁ (λ_ X).inv ≫ (α_ A (𝟙_ C) X).inv ≫ (ρ_ A).hom ▷ X
    rw [← MonoidalCategory.triangle, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id]

/-! ### Step 4. Full and faithful -/

/-- For every arrow `θ : L(A) ⟶ L(B)` there is exactly one `f` with `θ = L(f)`. -/
theorem full_faithful {A B : C} (θ : (L C).obj A ⟶ (L C).obj B) :
    ∃! f : A ⟶ B, (L C).map f = θ := by
  let t : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C := (ActHom.θ θ).app (𝟙_ C)
  refine ⟨(ρ_ A).inv ≫ t ≫ (ρ_ B).hom, hom_ext fun X => ?_, fun f h => ?_⟩
  · let s (X : C) : A ⊗ X ⟶ B ⊗ X := (ActHom.θ θ).app X
    have nat : A ◁ (λ_ X).hom ≫ s X = s (𝟙_ C ⊗ X) ≫ B ◁ (λ_ X).hom :=
      (ActHom.θ θ).naturality (λ_ X).hom
    have comm : (α_ A (𝟙_ C) X).hom ≫ s (𝟙_ C ⊗ X) = t ▷ X ≫ (α_ B (𝟙_ C) X).hom :=
      ActHom.comm θ (𝟙_ C) X
    have key : (ρ_ A).hom ▷ X ≫ s X = (t ≫ (ρ_ B).hom) ▷ X := by
      rw [← MonoidalCategory.triangle, Category.assoc, nat, ← Category.assoc, comm,
        Category.assoc, MonoidalCategory.triangle, comp_whiskerRight]
    change ((ρ_ A).inv ≫ t ≫ (ρ_ B).hom) ▷ X = s X
    rw [comp_whiskerRight, ← key, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  · have ht : t = f ▷ 𝟙_ C := by rw [← L_map_app, h]
    rw [ht, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-! ### Step 5. The equivalence -/

variable (C) in
/-- The objects of `𝓔` that are isomorphic to some `L(A)`. -/
def near : ObjectProperty (Act C) := fun P => ∃ A : C, Nonempty ((L C).obj A ≅ P)

instance : (near C).IsMonoidal where
  prop_unit := ⟨𝟙_ C, ⟨J₀.symm⟩⟩
  prop_tensor := by
    rintro P Q ⟨A, ⟨e⟩⟩ ⟨B, ⟨f⟩⟩
    exact ⟨A ⊗ B, ⟨(J A B).symm ≪≫ (whiskerRightIso e _ ≪≫ whiskerLeftIso _ f)⟩⟩

lemma sub_eqToHom {E : Type u'} [Category.{v'} E] {P : ObjectProperty E}
    {X Y : P.FullSubcategory} (h : X = Y) (f : X ⟶ Y)
    (k : f.hom = eqToHom (congrArg (fun Z : P.FullSubcategory => Z.obj) h)) : f = eqToHom h := by
  subst h; exact P.ι.map_injective k

/-- A full subcategory of a strict monoidal category that contains the unit and products is
strict. -/
instance {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [IsStrict E]
    (P : ObjectProperty E) [P.IsMonoidal] : IsStrict P.FullSubcategory where
  assoc X Y Z := ObjectProperty.FullSubcategory.ext (IsStrict.assoc X.obj Y.obj Z.obj)
  one_tensor X := ObjectProperty.FullSubcategory.ext (IsStrict.one_tensor X.obj)
  tensor_one X := ObjectProperty.FullSubcategory.ext (IsStrict.tensor_one X.obj)
  associator_hom X Y Z := sub_eqToHom _ _ (IsStrict.associator_hom X.obj Y.obj Z.obj)
  leftUnitor_hom X := sub_eqToHom _ _ (IsStrict.leftUnitor_hom X.obj)
  rightUnitor_hom X := sub_eqToHom _ _ (IsStrict.rightUnitor_hom X.obj)

variable (C) in
/-- The strict category `𝓓`. -/
abbrev D := (near C).FullSubcategory

variable (C) in
/-- `L` as a functor to `𝓓`. -/
def toD : C ⥤ D C := (near C).lift (L C) fun A => ⟨A, ⟨Iso.refl _⟩⟩

/-- `L : 𝓒 ⥤ 𝓓` is a monoidal functor, with the same `J`. -/
@[implicit_reducible] def monoidalToD : (toD C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (near C).isoMk J₀
      μIso := fun A B => (near C).isoMk (J A B)
      μIso_hom_natural_left := fun f B =>
        (near C).ι.map_injective (coreL.μIso_hom_natural_left f B)
      μIso_hom_natural_right := fun A f =>
        (near C).ι.map_injective (coreL.μIso_hom_natural_right A f)
      associativity := fun X Y Z => (near C).ι.map_injective (coreL.associativity X Y Z)
      left_unitality := fun X => (near C).ι.map_injective (coreL.left_unitality X)
      right_unitality := fun X => (near C).ι.map_injective (coreL.right_unitality X) }

/-- Step 5. `L` is full, faithful and essentially surjective. -/
theorem toD_equivalence : (toD C).IsEquivalence where
  faithful := ⟨fun {A B} f g h =>
    (full_faithful ((L C).map f)).unique rfl
      (congrArg (near C).ι.map h).symm⟩
  full := ⟨fun {A B} θ => by
    obtain ⟨f, hf, -⟩ := full_faithful θ.hom
    exact ⟨f, (near C).ι.map_injective hf⟩⟩
  essSurj := ⟨fun P => by
    obtain ⟨A, ⟨e⟩⟩ := P.property
    exact ⟨A, ⟨(near C).isoMk e⟩⟩⟩

end Arche.Lessons.Monoidal.Action
