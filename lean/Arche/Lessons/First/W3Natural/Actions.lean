import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic

/-!
Natural transformations between the functors of two actions of a group. The category with one object
is Mathlib's `SingleObj G`, in which the composite `h ≫ g` is the element `gh`. The functor of an
action is Mathlib's `actionAsFunctor`, which sends `g` to the map `x ↦ g • x`.
-/

set_option autoImplicit false

open CategoryTheory

namespace Arche.Lessons.First.W3Natural.Actions

universe u v

variable (G : Type v) [Group G] (X Y : Type u) [MulAction G X] [MulAction G Y]

/-- The functor `F_X` that belongs to the action of `G` on `X`. -/
abbrev F : SingleObj G ⥤ Type u := actionAsFunctor G X

/-- The only object `⋆`. -/
abbrev pt : SingleObj G := SingleObj.star G

/-- A family with one arrow `F_X(s) → F_Y(s)` for each object `s`. -/
abbrev Family := ∀ s : SingleObj G, (F G X).obj s ⟶ (F G Y).obj s

/-- The condition for each arrow in the definition of a natural transformation. -/
def IsNatural (α : Family G X Y) : Prop :=
  ∀ ⦃s t : SingleObj G⦄ (g : s ⟶ t), (F G X).map g ≫ α t = α s ≫ (F G Y).map g

/-- Step 1. Because `⋆` is the only object, a family with one arrow is a map `φ : X → Y`. -/
def familyEquiv : Family G X Y ≃ (X → Y) where
  toFun α := fun x => α (pt G) x
  invFun φ := fun _ => ↾φ
  left_inv α := by
    funext s
    cases s
    rfl
  right_inv _ := rfl

variable {G X Y}

/-- Step 2. The condition for `g : ⋆ → ⋆`, read at `x`, is `g • φ(x) = φ(g • x)`. -/
theorem condition_at (α : Family G X Y) (g : G) :
    (F G X).map (X := pt G) (Y := pt G) g ≫ α (pt G) =
        α (pt G) ≫ (F G Y).map (X := pt G) (Y := pt G) g ↔
      ∀ x : X, familyEquiv G X Y α (g • x) = g • familyEquiv G X Y α x := by
  constructor
  · intro h x
    exact ConcreteCategory.congr_hom h x
  · intro h
    ext x
    exact h x

/-- Step 2. The family is natural if and only if `φ` is equivariant. -/
theorem natural_iff (α : Family G X Y) :
    IsNatural G X Y α ↔
      ∀ (g : G) (x : X), familyEquiv G X Y α (g • x) = g • familyEquiv G X Y α x := by
  constructor
  · intro h g
    exact (condition_at α g).mp (h (s := pt G) (t := pt G) g)
  · intro h s t g
    cases s
    cases t
    exact (condition_at α g).mpr (h g)

/-- A map of sets is an isomorphism exactly when it is bijective. -/
theorem iso_iff_bijective {A B : Type u} (f : A ⟶ B) : IsIso f ↔ Function.Bijective f := by
  constructor
  · intro h
    refine Function.bijective_iff_has_inverse.mpr ⟨inv f, fun a => ?_, fun b => ?_⟩
    · exact ConcreteCategory.congr_hom (IsIso.hom_inv_id f) a
    · exact ConcreteCategory.congr_hom (IsIso.inv_hom_id f) b
  · intro h
    obtain ⟨g, left, right⟩ := Function.bijective_iff_has_inverse.mp h
    exact ⟨↾g, by ext a; exact left a, by ext b; exact right b⟩

variable (G X Y)

/-- Part (a): natural transformations and equivariant maps, by Steps 1 and 2. -/
def transformationsEquiv :
    (F G X ⟶ F G Y) ≃ {φ : X → Y // ∀ (g : G) (x : X), φ (g • x) = g • φ x} where
  toFun τ := ⟨familyEquiv G X Y τ.app, (natural_iff τ.app).mp fun _ _ g => τ.naturality g⟩
  invFun φ :=
    { app := (familyEquiv G X Y).symm φ.1
      naturality := fun _ _ g =>
        (natural_iff ((familyEquiv G X Y).symm φ.1)).mpr φ.2 g }
  left_inv τ := by
    ext s : 2
    exact congrFun ((familyEquiv G X Y).symm_apply_apply τ.app) s
  right_inv _ := rfl

variable {G X Y}

/-- Step 3. The only component is `φ`, so all components are isomorphisms exactly if `φ` is
bijective. -/
theorem components_iso_iff (τ : F G X ⟶ F G Y) :
    (∀ s, IsIso (τ.app s)) ↔ Function.Bijective (transformationsEquiv G X Y τ).1 := by
  constructor
  · intro h
    exact (iso_iff_bijective (τ.app (pt G))).mp (h (pt G))
  · intro h s
    cases s
    exact (iso_iff_bijective (τ.app (pt G))).mpr h

/-- `cat.natural.equivariant.proof`, for the statement `cat.natural.equivariant`.

(a) `τ ↦ τ_⋆` is a bijection from the natural transformations `F_X ⇒ F_Y` to the equivariant maps
`X → Y`; a family with one arrow is natural exactly if its map is equivariant.
(b) `τ` is a natural isomorphism (all components are isomorphisms; equivalently, `τ` is invertible)
if and only if the map is bijective. -/
theorem equivariant (G : Type v) [Group G] (X Y : Type u) [MulAction G X] [MulAction G Y] :
    (∃ e : (F G X ⟶ F G Y) ≃ {φ : X → Y // ∀ (g : G) (x : X), φ (g • x) = g • φ x},
      ∀ τ x, (e τ).1 x = τ.app (pt G) x) ∧
    (∀ α : Family G X Y, IsNatural G X Y α ↔
      ∀ (g : G) (x : X), (α (pt G) (g • x : X) : Y) = g • (show Y from α (pt G) x)) ∧
    ∀ τ : F G X ⟶ F G Y,
      ((∀ s, IsIso (τ.app s)) ↔ Function.Bijective fun x : X => (τ.app (pt G) x : Y)) ∧
      (IsIso τ ↔ Function.Bijective fun x : X => (τ.app (pt G) x : Y)) :=
  ⟨⟨transformationsEquiv G X Y, fun _ _ => rfl⟩, natural_iff, fun τ =>
    ⟨components_iso_iff τ, (NatTrans.isIso_iff_isIso_app τ).trans (components_iso_iff τ)⟩⟩

end Arche.Lessons.First.W3Natural.Actions
