import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

set_option autoImplicit false

namespace Arche.Developments.WriteItOnce.Claim1

open CategoryTheory

/-!
Certificate for the claim `m1` of `dev.cat.universal.initial.write-it-once`, stated in the section "The
last one". In Lean `h ≫ f` is the prose `f ∘ h`, first `h` and then `f`.
-/

universe v u

/-- `X` is terminal: exactly one arrow leads from each object to it. -/
def Terminal {D : Type u} [Category.{v} D] (X : D) : Prop :=
  ∀ B : D, ∃! _h : B ⟶ X, True

variable {D : Type u} [Category.{v} D]

/-- The objects of the category `S`: the triples of an object `B` and two arrows `f : B → X` and
`g : B → Y`. -/
structure Triple (X Y : D) where
  /-- the object `B` -/
  B : D
  /-- the arrow to `X` -/
  f : B ⟶ X
  /-- the arrow to `Y` -/
  g : B ⟶ Y

/-- An arrow from `(B, f, g)` to `(B', f', g')`: an arrow `h : B → B'` with `f' ∘ h = f` and
`g' ∘ h = g`. -/
@[ext]
structure Triple.Hom {X Y : D} (S T : Triple X Y) where
  /-- the arrow `h` of `D` -/
  h : S.B ⟶ T.B
  left : h ≫ T.f = S.f
  right : h ≫ T.g = S.g

/-- The category `S`. Identities and composites are those of `D`. -/
instance (X Y : D) : Category (Triple X Y) where
  Hom := Triple.Hom
  id S := ⟨𝟙 S.B, Category.id_comp _, Category.id_comp _⟩
  comp h k := ⟨h.h ≫ k.h, by rw [Category.assoc, k.left, h.left],
    by rw [Category.assoc, k.right, h.right]⟩
  id_comp _ := Triple.Hom.ext (Category.id_comp _)
  comp_id _ := Triple.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Triple.Hom.ext (Category.assoc _ _ _)

/-- `P` with `p` and `q` is a product of `X` and `Y`: for all `f : B → X` and `g : B → Y` there is
exactly one `h : B → P` with `p ∘ h = f` and `q ∘ h = g`. -/
def IsProduct {X Y P : D} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (B : D) (f : B ⟶ X) (g : B ⟶ Y), ∃! h : B ⟶ P, h ≫ p = f ∧ h ≫ q = g

/-- The claim `m1`. The second part says that the products are those of Mathlib. -/
theorem certificate (X Y P : D) (p : P ⟶ X) (q : P ⟶ Y) :
    (Terminal (⟨P, p, q⟩ : Triple X Y) ↔ IsProduct p q) ∧
    (IsProduct p q ↔ Nonempty (Limits.IsLimit (Limits.BinaryFan.mk p q))) := by
  refine ⟨⟨fun t B f g => ?_, fun t S => ?_⟩, ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨h, -, only⟩ := t ⟨B, f, g⟩
    exact ⟨h.h, ⟨h.left, h.right⟩, fun k hk => congrArg Triple.Hom.h (only ⟨k, hk.1, hk.2⟩ trivial)⟩
  · obtain ⟨h, hh, only⟩ := t S.B S.f S.g
    exact ⟨⟨h, hh.1, hh.2⟩, trivial, fun k _ => Triple.Hom.ext (only k.h ⟨k.left, k.right⟩)⟩
  · choose l hl only using t
    exact ⟨Limits.BinaryFan.isLimitMk (fun s => l _ s.fst s.snd) (fun s => (hl _ s.fst s.snd).1)
      (fun s => (hl _ s.fst s.snd).2) fun s m h1 h2 => only _ _ _ m ⟨h1, h2⟩⟩
  · rintro ⟨t⟩ B f g
    refine ⟨t.lift (Limits.BinaryFan.mk f g), ⟨t.fac _ ⟨.left⟩, t.fac _ ⟨.right⟩⟩, fun k hk => ?_⟩
    refine Limits.BinaryFan.IsLimit.hom_ext t ?_ ?_
    · exact hk.1.trans (t.fac (Limits.BinaryFan.mk f g) ⟨.left⟩).symm
    · exact hk.2.trans (t.fac (Limits.BinaryFan.mk f g) ⟨.right⟩).symm

end Arche.Developments.WriteItOnce.Claim1
