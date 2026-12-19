import Mathlib.CategoryTheory.Functor.Category

/-!
# Undoing a natural transformation componentwise

In cat.bidual.undo.proof, Lean's `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.UndoNatural

open CategoryTheory

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F G : C ⥤ D}

/-- cat.bidual.undo, hypothesis. The arrow b undoes a on both sides. -/
def Undoes {A B : D} (a : A ⟶ B) (b : B ⟶ A) : Prop :=
  a ≫ b = 𝟙 A ∧ b ≫ a = 𝟙 B

/-- cat.bidual.undo.proof, step 1. Two inverses of one arrow agree. -/
theorem determined {A B : D} {a : A ⟶ B} {b c : B ⟶ A}
    (hb : Undoes a b) (hc : Undoes a c) : b = c := by
  calc
    b = 𝟙 B ≫ b := (Category.id_comp b).symm
    _ = (c ≫ a) ≫ b := congrArg (fun t => t ≫ b) hc.2.symm
    _ = c ≫ (a ≫ b) := Category.assoc c a b
    _ = c ≫ 𝟙 A := congrArg (fun t => c ≫ t) hb.1
    _ = c := Category.comp_id c

/-- cat.bidual.undo.proof, step 2. Compose both routes with p first and q last. -/
theorem compose_ends (α : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    (p : G.obj X ⟶ F.obj X) (q : G.obj Y ⟶ F.obj Y) :
    p ≫ (α.app X ≫ G.map f) ≫ q = p ≫ (F.map f ≫ α.app Y) ≫ q :=
  congrArg (fun t => p ≫ t ≫ q) (NatTrans.naturality α f).symm

/-- cat.bidual.undo.proof, step 3. Cancel at X on the left route. -/
theorem cancel_left_side (α : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    (p : G.obj X ⟶ F.obj X) (q : G.obj Y ⟶ F.obj Y)
    (hp : p ≫ α.app X = 𝟙 (G.obj X)) :
    p ≫ (α.app X ≫ G.map f) ≫ q = G.map f ≫ q := by
  calc
    p ≫ (α.app X ≫ G.map f) ≫ q = p ≫ α.app X ≫ G.map f ≫ q :=
      congrArg (fun t => p ≫ t) (Category.assoc _ _ _)
    _ = (p ≫ α.app X) ≫ G.map f ≫ q := (Category.assoc _ _ _).symm
    _ = 𝟙 (G.obj X) ≫ G.map f ≫ q := congrArg (fun t => t ≫ G.map f ≫ q) hp
    _ = G.map f ≫ q := Category.id_comp _

/-- cat.bidual.undo.proof, step 3. Cancel at Y on the right route. -/
theorem cancel_right_side (α : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    (p : G.obj X ⟶ F.obj X) (q : G.obj Y ⟶ F.obj Y)
    (hq : α.app Y ≫ q = 𝟙 (F.obj Y)) :
    p ≫ (F.map f ≫ α.app Y) ≫ q = p ≫ F.map f := by
  calc
    p ≫ (F.map f ≫ α.app Y) ≫ q = p ≫ F.map f ≫ (α.app Y ≫ q) :=
      congrArg (fun t => p ≫ t) (Category.assoc _ _ _)
    _ = p ≫ F.map f ≫ 𝟙 (F.obj Y) := congrArg (fun t => p ≫ F.map f ≫ t) hq
    _ = p ≫ F.map f := congrArg (fun t => p ≫ t) (Category.comp_id _)

/-- cat.bidual.undo.proof, step 3. Read the resulting square from right to left. -/
theorem inverse_square (α : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    (p : G.obj X ⟶ F.obj X) (q : G.obj Y ⟶ F.obj Y)
    (hp : p ≫ α.app X = 𝟙 (G.obj X)) (hq : α.app Y ≫ q = 𝟙 (F.obj Y)) :
    p ≫ F.map f = G.map f ≫ q := by
  calc
    p ≫ F.map f = p ≫ (F.map f ≫ α.app Y) ≫ q := (cancel_right_side α f p q hq).symm
    _ = p ≫ (α.app X ≫ G.map f) ≫ q := (compose_ends α f p q).symm
    _ = G.map f ≫ q := cancel_left_side α f p q hp

/-- cat.bidual.undo.proof, step 4. Assemble the family using every inverse square. -/
def undo (α : F ⟶ G) (b : ∀ X, G.obj X ⟶ F.obj X)
    (hb : ∀ X, Undoes (α.app X) (b X)) : G ⟶ F where
  app := b
  naturality X Y f := (inverse_square α f (b X) (b Y) (hb X).2 (hb Y).1).symm

/-- cat.bidual.undo.proof, step 5. Check each composite at every object. -/
theorem undo_laws (α : F ⟶ G) (b : ∀ X, G.obj X ⟶ F.obj X)
    (hb : ∀ X, Undoes (α.app X) (b X)) :
    α ≫ undo α b hb = 𝟙 F ∧ undo α b hb ≫ α = 𝟙 G := by
  constructor
  · apply NatTrans.ext
    funext X
    change α.app X ≫ b X = 𝟙 (F.obj X)
    exact (hb X).1
  · apply NatTrans.ext
    funext X
    change b X ≫ α.app X = 𝟙 (G.obj X)
    exact (hb X).2

/-- cat.bidual.undo, steps 1–5. The unique component inverses form a natural
transformation satisfying both inverse laws. -/
theorem undo_natural (α : F ⟶ G)
    (h : ∀ X, ∃ b : G.obj X ⟶ F.obj X, Undoes (α.app X) b) :
    ∃ β : G ⟶ F,
      (∀ X, Undoes (α.app X) (β.app X) ∧
        ∀ c : G.obj X ⟶ F.obj X, Undoes (α.app X) c → c = β.app X) ∧
      (∀ {X Y : C} (f : X ⟶ Y), β.app X ≫ F.map f = G.map f ≫ β.app Y) ∧
      α ≫ β = 𝟙 F ∧ β ≫ α = 𝟙 G := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice h
  refine ⟨undo α b hb, ?_, ?_, undo_laws α b hb⟩
  · intro X
    exact ⟨hb X, fun _ hc => determined hc (hb X)⟩
  · intro X Y f
    exact inverse_square α f (b X) (b Y) (hb X).2 (hb Y).1

end Arche.Lessons.Category.UndoNatural
