import Arche.Lessons.First.W3Universal.Arrows
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Category.Preorder

/-!
A functor to sets is represented by an object exactly when it has a universal element with that
object; the products of two objects are the universal elements of the functor of pairs of arrows.
In Lean `f ≫ g` is the prose `g ∘ f`. Mathlib's Yoneda lemma, its representable functors and its
limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Universal.Represented

open CategoryTheory Opposite Arche.Lessons.First.W3Universal.Arrows

universe u v

variable {D : Type u} [Category.{v} D]

/-! ### Represented functors -/

/-- The functor `D(X, -)`: it sends `B` to the set of arrows `X → B`, and `k` to `h ↦ k ∘ h`. -/
def arrowsFrom (X : D) : D ⥤ Type v where
  obj B := X ⟶ B
  map k := ↾fun h => h ≫ k
  map_id B := by ext h; exact Category.comp_id h
  map_comp k l := by ext h; exact (Category.assoc h k l).symm

/-- Step 1. The maps `h ↦ F(h)(x)` are natural in `B`. -/
def theta (F : D ⥤ Type v) (X : D) (x : F.obj X) : arrowsFrom X ⟶ F where
  app B := ↾fun h : X ⟶ B => F.map h x
  naturality B B' k := by
    have step : ∀ h : X ⟶ B, F.map (h ≫ k) x = F.map k (F.map h x) := by
      intro h
      rw [F.map_comp]
      rfl
    ext h
    exact step h

/-- Step 2, first half. All `θˣ_B` are bijective if and only if `(X, x)` is a universal element. -/
theorem bijective_iff (F : D ⥤ Type v) (X : D) (x : F.obj X) :
    (∀ B, Function.Bijective ((theta F X x).app B)) ↔ IsUniversalElement F X x :=
  forall_congr' fun _ => Function.bijective_iff_existsUnique _

/-- Step 2, second half. A natural transformation between functors to sets is a natural isomorphism
exactly if its components are bijective. -/
theorem iso_iff (F : D ⥤ Type v) (X : D) (x : F.obj X) :
    IsIso (theta F X x) ↔ IsUniversalElement F X x := by
  rw [NatTrans.isIso_iff_isIso_app, ← bijective_iff]
  exact forall_congr' fun _ => isIso_iff_bijective _

/-- Step 3. If `θ` is natural and `x = θ_X(1_X)`, then `θ = θˣ`. -/
theorem eq_theta (F : D ⥤ Type v) (X : D) (θ : arrowsFrom X ⟶ F) :
    θ = theta F X (θ.app X (𝟙 X)) := by
  have step : ∀ (B : D) (h : X ⟶ B), θ.app B h = F.map h (θ.app X (𝟙 X)) := by
    intro B h
    have square : θ.app B (𝟙 X ≫ h) = F.map h (θ.app X (𝟙 X)) :=
      congrArg (fun f : (arrowsFrom X).obj X ⟶ F.obj B => f (𝟙 X)) (θ.naturality h)
    calc θ.app B h = θ.app B (𝟙 X ≫ h) := by rw [Category.id_comp]
      _ = F.map h (θ.app X (𝟙 X)) := square
  ext B h
  exact step B h

/-- Step 3, the last sentence. `x` is determined by `θˣ`, because `θˣ_X(1_X) = F(1_X)(x) = x`. -/
theorem theta_one (F : D ⥤ Type v) (X : D) (x : F.obj X) : (theta F X x).app X (𝟙 X) = x := by
  change F.map (𝟙 X) x = x
  rw [F.map_id]
  rfl

/-- **`cat.universal.represented.proof`.** (a) For `x ∈ F(X)` the maps `θˣ_B : h ↦ F(h)(x)` form a
natural transformation from `D(X, -)` to `F`, and it is a natural isomorphism if and only if `(X, x)`
is a universal element. (b) Every natural transformation from `D(X, -)` to `F` is `θˣ` for exactly
one `x`, namely `x = θ_X(1_X)`. So `F` is represented by `X` if and only if it has a universal element
with the object `X`, and each representation comes from exactly one such element. -/
theorem represented (F : D ⥤ Type v) (X : D) :
    (∀ x : F.obj X, (∀ (B : D) (h : X ⟶ B), (theta F X x).app B h = F.map h x) ∧
      (IsIso (theta F X x) ↔ IsUniversalElement F X x)) ∧
    (∀ (θ : arrowsFrom X ⟶ F) (x : F.obj X), θ = theta F X x ↔ x = θ.app X (𝟙 X)) ∧
    (Nonempty (arrowsFrom X ≅ F) ↔ ∃ x, IsUniversalElement F X x) ∧
    (∀ e : arrowsFrom X ≅ F, ∃! x, IsUniversalElement F X x ∧ e.hom = theta F X x) := by
  have b : ∀ (θ : arrowsFrom X ⟶ F) (x : F.obj X), θ = theta F X x ↔ x = θ.app X (𝟙 X) := by
    intro θ x
    constructor
    · rintro rfl
      exact (theta_one F X x).symm
    · rintro rfl
      exact eq_theta F X θ
  have each : ∀ e : arrowsFrom X ≅ F, ∃! x, IsUniversalElement F X x ∧ e.hom = theta F X x := by
    intro e
    have he : e.hom = theta F X (e.hom.app X (𝟙 X)) := eq_theta F X e.hom
    refine ⟨e.hom.app X (𝟙 X), ⟨(iso_iff F X _).1 ?_, he⟩, fun x hx => (b _ x).1 hx.2⟩
    rw [← he]
    infer_instance
  refine ⟨fun x => ⟨fun _ _ => rfl, iso_iff F X x⟩, b, ⟨?_, ?_⟩, each⟩
  · rintro ⟨e⟩
    obtain ⟨x, hx, -⟩ := each e
    exact ⟨x, hx.1⟩
  · rintro ⟨x, hx⟩
    have := (iso_iff F X x).2 hx
    exact ⟨asIso (theta F X x)⟩

/-! ### Products -/

/-- `cat.products.binary`. For all `a : S → X` and `b : S → Y` there is an arrow `u : S → P` with
`p₁ ∘ u = a` and `p₂ ∘ u = b`, and any two such arrows agree. -/
def IsProduct {X Y P : D} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) : Prop :=
  ∀ (S : D) (a : S ⟶ X) (b : S ⟶ Y), (∃ u : S ⟶ P, u ≫ p₁ = a ∧ u ≫ p₂ = b) ∧
    ∀ u u' : S ⟶ P, (u ≫ p₁ = a ∧ u ≫ p₂ = b) → (u' ≫ p₁ = a ∧ u' ≫ p₂ = b) → u = u'

/-- Step 1. The pairs of arrows `B → X`, `B → Y`, with `F(k)(f, g) = (f ∘ k, g ∘ k)`, are a functor
from the opposite category to sets. -/
def pairs (X Y : D) : Dᵒᵖ ⥤ Type v where
  obj B := (B.unop ⟶ X) × (B.unop ⟶ Y)
  map k := ↾fun q => (k.unop ≫ q.1, k.unop ≫ q.2)
  map_id B := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact Prod.ext (Category.id_comp q.1) (Category.id_comp q.2)
  map_comp k l := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact Prod.ext (Category.assoc l.unop k.unop q.1) (Category.assoc l.unop k.unop q.2)

/-- Step 2. `(P, (p₁, p₂))` is a universal element of `F` if and only if it is a product. -/
theorem universal_iff_product {X Y P : D} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) :
    IsUniversalElementOp (pairs X Y) P (p₁, p₂) ↔ IsProduct p₁ p₂ := by
  have key : ∀ (B : D) (f : B ⟶ X) (g : B ⟶ Y) (h : B ⟶ P),
      (pairs X Y).map h.op (p₁, p₂) = (f, g) ↔ h ≫ p₁ = f ∧ h ≫ p₂ = g :=
    fun B f g h => Prod.ext_iff
  constructor
  · intro hP S a b
    obtain ⟨h, hh, only⟩ := hP S (a, b)
    exact ⟨⟨h, (key S a b h).1 hh⟩, fun u u' hu hu' =>
      (only u ((key S a b u).2 hu)).trans (only u' ((key S a b u').2 hu')).symm⟩
  · rintro hP B ⟨f, g⟩
    obtain ⟨⟨h, hh⟩, agree⟩ := hP B f g
    exact ⟨h, (key B f g h).2 hh, fun h' e => agree h' h ((key B f g h').1 e) hh⟩

section Order

variable {P : Type u} [PartialOrder P]

/-- Step 3, first half. An element of `F(b)` exists exactly if `b ≤ x` and `b ≤ y`, and then there is
only one. -/
theorem pairs_order (x y b : P) :
    (Nonempty ((pairs x y).obj (op b)) ↔ b ≤ x ∧ b ≤ y) ∧
      Subsingleton ((pairs x y).obj (op b)) := by
  refine ⟨⟨fun ⟨q⟩ => ⟨q.1.le, q.2.le⟩, fun h => ⟨(homOfLE h.1, homOfLE h.2)⟩⟩, ⟨fun q r => ?_⟩⟩
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Step 3, second half. A universal element is a greatest common lower bound. -/
theorem universal_iff_glb (x y p : P) :
    (∃ q, IsUniversalElementOp (pairs x y) p q) ↔
      p ≤ x ∧ p ≤ y ∧ ∀ b, b ≤ x → b ≤ y → b ≤ p := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hx, hy⟩ := (pairs_order x y p).1.1 ⟨q⟩
    refine ⟨hx, hy, fun b bx byy => ?_⟩
    obtain ⟨h, -, -⟩ := hq b (homOfLE bx, homOfLE byy)
    exact h.le
  · rintro ⟨hx, hy, greatest⟩
    refine ⟨(homOfLE hx, homOfLE hy), fun b r => ?_⟩
    obtain ⟨bx, byy⟩ := (pairs_order x y b).1.1 ⟨r⟩
    -- uniqueness and the equations hold by themselves
    exact ⟨homOfLE (greatest b bx byy), (pairs_order x y b).2.elim _ _,
      fun _ _ => Subsingleton.elim _ _⟩

end Order

/-- **`x.cat.universal.product.solution`.** (a) With `F(k)(f, g) = (f ∘ k, g ∘ k)` the pairs of arrows
are a functor on the opposite category, whose universal elements are the products of `X` and `Y`.
(b) In a partially ordered set, read as a category, there is a universal element with the object `p`
if and only if `p` is a greatest common lower bound of `x` and `y`; and an object has at most one
pair of arrows. -/
theorem product :
    (∀ (D : Type u) [Category.{v} D] (X Y : D),
      (∀ (B B' : D) (k : B' ⟶ B) (f : B ⟶ X) (g : B ⟶ Y),
        (pairs X Y).map k.op (f, g) = (k ≫ f, k ≫ g)) ∧
      ∀ (P : D) (p₁ : P ⟶ X) (p₂ : P ⟶ Y),
        IsUniversalElementOp (pairs X Y) P (p₁, p₂) ↔ IsProduct p₁ p₂) ∧
    (∀ (P : Type u) [PartialOrder P] (x y p : P),
      ((∃ q, IsUniversalElementOp (pairs x y) p q) ↔
        p ≤ x ∧ p ≤ y ∧ ∀ b, b ≤ x → b ≤ y → b ≤ p) ∧
      Subsingleton ((pairs x y).obj (op p))) :=
  ⟨fun _ _ _ _ => ⟨fun _ _ _ _ _ => rfl, fun _ => universal_iff_product⟩,
    fun _ _ x y p => ⟨universal_iff_glb x y p, (pairs_order x y p).2⟩⟩

end Arche.Lessons.First.W3Universal.Represented
