import TauCeti.CategoryTheory.Yoneda

/-! M026. Read a covariant transformation at the identity. -/
namespace Arche.Yoneda
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] (A : C)

abbrev H := coyoneda.obj (op A)

/-- A fixed source. The composite acts by postcomposition. -/
theorem post {X Y Z : C} (g : A ⟶ X) (j : X ⟶ Y) (k : Y ⟶ Z) :
    (H A).map (𝟙 X) g = g ∧ (H A).map j g = g ≫ j ∧
    (H A).map (j ≫ k) g = (H A).map k ((H A).map j g) :=
  ⟨Category.comp_id g, rfl, (Category.assoc g j k).symm⟩

/-- The arrow is prepended, not appended. -/
def prepend {B : C} (f : B ⟶ A) : H A ⟶ H B where
  app _ := ↾fun g => f ≫ g
  naturality _ _ j := by
    ext g
    exact (Category.assoc f g j).symm

theorem pre {B : C} (f : B ⟶ A) :
    (∀ (X : C) (g : A ⟶ X), (prepend A f).app X g = f ≫ g) ∧
    (prepend A f).app A (𝟙 A) = f := ⟨fun _ _ => rfl, Category.comp_id f⟩

variable (F : C ⥤ Type v)

def read (α : H A ⟶ F) : F.obj A := α.app A (𝟙 A)

theorem natural (e : F.obj A) {X Y : C} (g : A ⟶ X) (j : X ⟶ Y) :
    F.map (g ≫ j) e = F.map j (F.map g e) := by
  rw [F.map_comp]
  rfl

def build (e : F.obj A) : H A ⟶ F where
  app _ := ↾fun g => F.map g e
  naturality _ _ j := by
    ext g
    exact natural A F e g j

theorem readBuilt (e : F.obj A) : read A F (build A F e) = e := by
  change F.map (𝟙 A) e = e
  rw [F.map_id]
  rfl

theorem chase (α : H A ⟶ F) {X : C} (g : A ⟶ X) :
    α.app X g = F.map g (read A F α) := by
  have sq := α.naturality_apply g (𝟙 A)
  change α.app X (𝟙 A ≫ g) = F.map g (read A F α) at sq
  rw [Category.id_comp] at sq
  exact sq

theorem buildRead (α : H A ⟶ F) : build A F (read A F α) = α := by
  ext X (g : A ⟶ X)
  exact (chase A F α g).symm

def core : (H A ⟶ F) ≃ F.obj A where
  toFun := read A F
  invFun := build A F
  left_inv := buildRead A F
  right_inv := readBuilt A F

/-- Compare with TauCeti only after constructing both maps from the square. -/
theorem tau : core A F = (Functor.CorepresentableBy.coyoneda (op A)).natTransEquiv F := by
  apply Equiv.ext
  intro α
  rfl

theorem restricted (B : C) (α : H A ⟶ H B) :
    ∃! f : B ⟶ A, ∀ (X : C) (g : A ⟶ X), α.app X g = f ≫ g := by
  refine ⟨core A (H B) α, fun _ g => chase A (H B) α g, ?_⟩
  intro f eq
  have h := eq A (𝟙 A)
  rw [Category.comp_id] at h
  exact h.symm

variable (S : Type u)

/-- In Set, reading the identity picks a fixed input to every function. -/
theorem evaluate (α : H S ⟶ 𝟭 (Type u)) (X : Type u) (g : S ⟶ X) :
    α.app X g = g (core S (𝟭 (Type u)) α) :=
  chase S (𝟭 (Type u)) α g

def constant : 𝟭 (Type u) ⟶ H S where
  app X := ↾fun x => TypeCat.ofHom (fun _ : S => (x : X))
  naturality _ _ _ := rfl

/-- Smith's direction is from the identity to the hom-functor. -/
def represent (a : S) (only : ∀ b : S, b = a) : 𝟭 (Type u) ≅ H S where
  hom := constant S
  inv := (core S (𝟭 (Type u))).symm a
  hom_inv_id := by ext X x; rfl
  inv_hom_id := by
    ext X (g : S ⟶ X)
    change TypeCat.ofHom (fun _ : S => g a) = g
    ext b
    change g a = g b
    rw [only b]

/-- At the object S, the identity and the constant at the chosen input
give the same answer. Injectivity forces them to agree. -/
theorem forced (ψ : 𝟭 (Type u) ≅ H S) :
    ∃ a : S, ∀ b : S, b = a := by
  let a : S := core S (𝟭 (Type u)) ψ.inv
  let k : S ⟶ S := TypeCat.ofHom fun _ => a
  have same : ψ.inv.app S (𝟙 S) = ψ.inv.app S k :=
    (evaluate S ψ.inv S (𝟙 S)).trans (evaluate S ψ.inv S k).symm
  have equal : 𝟙 S = k := by
    have undo (g : S ⟶ S) : ψ.hom.app S (ψ.inv.app S g) = g :=
      ConcreteCategory.congr_hom (ψ.inv_hom_id_app S) g
    exact (undo _).symm.trans ((congrArg (ψ.hom.app S) same).trans (undo _))
  exact ⟨a, fun b => congrArg (fun h : S ⟶ S => h b) equal⟩

theorem represents :
    Nonempty (𝟭 (Type u) ≅ H S) ↔ ∃ a : S, ∀ b : S, b = a :=
  ⟨fun ⟨ψ⟩ => forced S ψ, fun ⟨a, only⟩ => ⟨represent S a only⟩⟩

/-- R and B are false and true. Green is the new entry none. -/
def addGreen : Bool ⟶ Option Bool := TypeCat.ofHom some

noncomputable def pick {X : Type} (g : Bool ⟶ X) : X := by
  classical
  exact if Function.Surjective g then g false else g true

theorem palette : (∀ (X : Type) (g : Bool ⟶ X), pick g = g false ∨ pick g = g true) ∧
    pick ((𝟙 Bool) ≫ addGreen) = some true ∧ addGreen (pick (𝟙 Bool)) = some false ∧
    ¬ ∀ (X Y : Type) (g : Bool ⟶ X) (j : X ⟶ Y), pick (g ≫ j) = j (pick g) := by
  have hits (X : Type) (g : Bool ⟶ X) : pick g = g false ∨ pick g = g true := by
    unfold pick
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have miss : ¬ Function.Surjective ((𝟙 Bool) ≫ addGreen) := by
    intro h
    obtain ⟨b, hb⟩ := h none
    change some b = none at hb
    contradiction
  have top : pick ((𝟙 Bool) ≫ addGreen) = some true := ite_eq_right miss
  have both : Function.Surjective (𝟙 Bool : Bool ⟶ Bool) := fun b => ⟨b, rfl⟩
  have first : pick (𝟙 Bool) = false := ite_eq_left both
  have bottom : addGreen (pick (𝟙 Bool)) = some false := congrArg (fun b => some b) first
  refine ⟨hits, top, bottom, ?_⟩
  intro works
  have bad := works Bool (Option Bool) (𝟙 Bool) addGreen
  rw [top, bottom] at bad
  contradiction

def poster (b : Bool) : H Bool ⟶ 𝟭 (Type) := (core Bool (𝟭 (Type))).symm b

theorem gallery :
    (∀ (b : Bool) (X : Type) (g : Bool ⟶ X), (poster b).app X g = g b) ∧
    poster false ≠ poster true ∧
    (∀ α : H Bool ⟶ 𝟭 (Type), α = poster false ∨ α = poster true) ∧
    (∀ α : H Bool ⟶ 𝟭 (Type), α.app Bool (𝟙 Bool) = false →
      α.app (Option Bool) addGreen = some false) := by
  let E := core Bool (𝟭 (Type))
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro eq
    have same : false = true := E.symm.injective eq
    contradiction
  · intro α
    have eq : α = poster (E α) := (E.symm_apply_apply α).symm
    cases h : (E α : Bool) with
    | false => exact Or.inl (eq.trans (congrArg poster h))
    | true => exact Or.inr (eq.trans (congrArg poster h))
  · intro α h
    exact (evaluate Bool α (Option Bool) addGreen).trans (congrArg some h)

/-- The existence question has a concrete answer at every level. -/
def point : 𝟭 (Type u) ≅ H (PUnit : Type u) :=
  represent PUnit PUnit.unit (fun b => by cases b; rfl)

/-- Relate the rule as stated on paintings to a bundled natural family. -/
theorem classify (c : ∀ X : Type, (Bool ⟶ X) → X) :
    (∀ (X Y : Type) (g : Bool ⟶ X) (j : X ⟶ Y), c Y (g ≫ j) = j (c X g)) ↔
      ∃ b : Bool, ∀ (X : Type) (g : Bool ⟶ X), c X g = g b := by
  constructor
  · intro test
    let α : H Bool ⟶ 𝟭 (Type) :=
      { app X := ↾(c X)
        naturality X Y j := by
          ext g
          exact test X Y g j }
    exact ⟨core Bool (𝟭 (Type)) α, evaluate Bool α⟩
  · rintro ⟨b, hb⟩ X Y g j
    rw [hb, hb]
    exact (poster b).naturality_apply j g

end Arche.Yoneda
