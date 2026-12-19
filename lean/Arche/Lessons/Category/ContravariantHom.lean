import Mathlib.CategoryTheory.Types.Basic

/-!
For cat.yoneda.contravariant the prose star is Mathlib's `.op`.
Composition is in diagram order, so `j ≫ h` is the prose h ∘ j.
Each X ⟶ B lives in Type v. The indexing sets can live independently in Type w.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ContravariantHom

open CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C] (B : C)

/-- cat.yoneda.contravariant.proof step 1. Move the source back along j. -/
def precompose {X Y : C} (j : Y ⟶ X) : (X ⟶ B) → (Y ⟶ B) := fun h => j ≫ h

/-- cat.yoneda.contravariant.proof step 2. Apply the identity first. -/
theorem precompose_id (X : C) : precompose B (𝟙 X) = id := by
  funext h
  exact Category.id_comp h

/-- cat.yoneda.contravariant.proof step 3. Attach j first, then k. -/
theorem precompose_comp {X Y Z : C} (j : Y ⟶ X) (k : Z ⟶ Y) :
    precompose B (k ≫ j) = precompose B k ∘ precompose B j := by
  funext h
  exact Category.assoc k j h

/-- cat.yoneda.contravariant.proof step 4. Starred arrows, identities and composition. -/
theorem opposite_rules :
    (∀ X Y : C, ∀ a : op X ⟶ op Y, ∃! j : Y ⟶ X, j.op = a) ∧
    (∀ X : C, 𝟙 (op X) = (𝟙 X).op) ∧
    (∀ X Y Z : C, ∀ (j : Y ⟶ X) (k : Z ⟶ Y), j.op ≫ k.op = (k ≫ j).op) := by
  refine ⟨?_, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  intro X Y a
  exact ⟨a.unop, rfl, fun _ h => congrArg Quiver.Hom.unop h⟩

/-- cat.yoneda.contravariant.proof step 4. The two reversals cancel. -/
def contravariant : Cᵒᵖ ⥤ Type v where
  obj X := X.unop ⟶ B
  map a := TypeCat.ofHom (precompose B a.unop)
  map_id X := by
    rw [opposite_rules.2.1 X.unop]
    exact congrArg TypeCat.ofHom (precompose_id B X.unop)
  map_comp {X Y Z} a b := by
    obtain ⟨j, rfl, _⟩ := opposite_rules.1 X.unop Y.unop a
    obtain ⟨k, rfl, _⟩ := opposite_rules.1 Y.unop Z.unop b
    rw [opposite_rules.2.2 _ _ _ j k]
    exact congrArg TypeCat.ofHom (precompose_comp B j k)

variable (S : C → Type w) (e : ∀ X, (X ⟶ B) ≃ S X)

/-- cat.yoneda.contravariant.proof step 5. Decode, precompose and encode. -/
def coded {X Y : C} (j : Y ⟶ X) : S X → S Y := fun s => e Y (j ≫ (e X).symm s)

/-- cat.yoneda.contravariant.proof step 5. Decode an encoded arrow. -/
theorem coded_apply {X Y : C} (j : Y ⟶ X) (h : X ⟶ B) :
    coded B S e j (e X h) = e Y (j ≫ h) := by
  unfold coded
  rw [(e X).symm_apply_apply]

/-- cat.yoneda.contravariant.proof step 5. Use step 2 on the decoded arrow. -/
theorem coded_id (X : C) : coded B S e (𝟙 X) = id := by
  funext s
  let h := (e X).symm s
  have hs : e X h = s := (e X).apply_symm_apply s
  rw [← hs, coded_apply]
  exact congrArg (e X) (congrFun (precompose_id B X) h)

/-- cat.yoneda.contravariant.proof step 5. Evaluate the two maps before using step 3. -/
theorem coded_comp {X Y Z : C} (j : Y ⟶ X) (k : Z ⟶ Y) :
    coded B S e (k ≫ j) = coded B S e k ∘ coded B S e j := by
  funext s
  let h := (e X).symm s
  have hs : e X h = s := (e X).apply_symm_apply s
  symm
  rw [← hs, Function.comp_apply, coded_apply B S e j, coded_apply B S e k]
  calc
    _ = e Z ((k ≫ j) ≫ h) := congrArg (e Z) (congrFun (precompose_comp B j k) h).symm
    _ = _ := (coded_apply B S e (k ≫ j) h).symm

/-- cat.yoneda.contravariant.proof step 5. Read the coded laws on the opposite category. -/
def indexed : Cᵒᵖ ⥤ Type w where
  obj X := S X.unop
  map a := TypeCat.ofHom (coded B S e a.unop)
  map_id X := by
    rw [opposite_rules.2.1 X.unop]
    exact congrArg TypeCat.ofHom (coded_id B S e X.unop)
  map_comp {X Y Z} a b := by
    obtain ⟨j, rfl, _⟩ := opposite_rules.1 X.unop Y.unop a
    obtain ⟨k, rfl, _⟩ := opposite_rules.1 Y.unop Z.unop b
    rw [opposite_rules.2.2 _ _ _ j k]
    exact congrArg TypeCat.ofHom (coded_comp B S e j k)

/-- cat.yoneda.contravariant.proof step 5. Identity codes recover part 2. -/
theorem coded_identity :
    (∀ X Y : C, ∀ j : Y ⟶ X,
       coded B (fun A => A ⟶ B) (fun _ => Equiv.refl _) j = precompose B j) ∧
     indexed B (fun A => A ⟶ B) (fun _ => Equiv.refl _) = contravariant B :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- cat.yoneda.contravariant parts 1–3, from cat.yoneda.contravariant.proof steps 1–5. -/
theorem contravariantHom :
    ((∀ X Y : C, ∀ (j : Y ⟶ X) (h : X ⟶ B), precompose B j h = j ≫ h) ∧
     (∀ X : C, precompose B (𝟙 X) = id) ∧
     (∀ X Y Z : C, ∀ (j : Y ⟶ X) (k : Z ⟶ Y),
       precompose B (k ≫ j) = precompose B k ∘ precompose B j)) ∧
    ((∀ X : C, (contravariant B).obj (op X) = (X ⟶ B)) ∧
     (∀ X Y : C, ∀ (j : Y ⟶ X) (h : X ⟶ B),
       (contravariant B).map j.op h = precompose B j h) ∧
     (∀ X : C, (contravariant B).map (𝟙 (op X)) = 𝟙 _) ∧
     (∀ X Y Z : C, ∀ (j : Y ⟶ X) (k : Z ⟶ Y),
       (contravariant B).map (j.op ≫ k.op) =
         (contravariant B).map j.op ≫ (contravariant B).map k.op)) ∧
    (∀ (S : C → Type w) (e : ∀ X, (X ⟶ B) ≃ S X),
     (∀ X Y : C, ∀ (j : Y ⟶ X) (s : S X), coded B S e j s = e Y (j ≫ (e X).symm s)) ∧
     (∀ X Y : C, ∀ (j : Y ⟶ X) (h : X ⟶ B), coded B S e j (e X h) = e Y (j ≫ h)) ∧
     (∀ X : C, (indexed B S e).obj (op X) = S X) ∧
     (∀ X Y : C, ∀ (j : Y ⟶ X) (s : S X), (indexed B S e).map j.op s = coded B S e j s) ∧
     (∀ X : C, (indexed B S e).map (𝟙 (op X)) = 𝟙 _) ∧
     (∀ X Y Z : C, ∀ (j : Y ⟶ X) (k : Z ⟶ Y),
       (indexed B S e).map (j.op ≫ k.op) =
         (indexed B S e).map j.op ≫ (indexed B S e).map k.op)) ∧
    ((∀ X Y : C, ∀ j : Y ⟶ X,
       coded B (fun A => A ⟶ B) (fun _ => Equiv.refl _) j = precompose B j) ∧
     indexed B (fun A => A ⟶ B) (fun _ => Equiv.refl _) = contravariant B) := by
  exact ⟨⟨fun _ _ _ _ => rfl, precompose_id B, fun _ _ _ => precompose_comp B⟩,
    ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun X => (contravariant B).map_id (op X),
      fun _ _ _ j k => (contravariant B).map_comp j.op k.op⟩,
    (fun S e => ⟨fun _ _ _ _ => rfl, fun _ _ => coded_apply B S e, fun _ => rfl,
      fun _ _ _ _ => rfl, fun X => (indexed B S e).map_id (op X),
      fun _ _ _ j k => (indexed B S e).map_comp j.op k.op⟩), coded_identity B⟩

end Arche.Lessons.Category.ContravariantHom
