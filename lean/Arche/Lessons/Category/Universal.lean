import Arche.Lessons.Category.PairCodes
import Arche.Lessons.Category.SubobjectMeets
import Mathlib.CategoryTheory.Products.Basic

/-!
Shared vocabulary for the certificates on Smith, Chapters 1–26 (issue 466). Definitions only.
In Lean, `f ≫ g` is the prose `g ∘ f`. Each notion is the textbook condition "exactly one arrow
such that", so a certificate replays the written argument and cannot appeal to Mathlib's limits.
Monic, epic and isomorphism are Mathlib's `Mono`, `Epi` and `≅`.
Products of two objects are `PairCodes.Binary`, pullbacks are `SubobjectMeets.IsPull`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Universal

open CategoryTheory

universe v u w t

variable {C : Type u} [Category.{v} C]

/-- Exactly one arrow from every object. -/
def Terminal (T : C) : Prop := ∀ X : C, ∃ f : X ⟶ T, ∀ g : X ⟶ T, g = f

/-- Exactly one arrow to every object. -/
def Initial (I : C) : Prop := ∀ X : C, ∃ f : I ⟶ X, ∀ g : I ⟶ X, g = f

/-- Both initial and terminal. No addition of arrows is assumed. -/
def Null (Z : C) : Prop := Initial Z ∧ Terminal Z

/-- `P` with `p₁`, `p₂` is a product of `X` and `Y`. -/
abbrev Product {X Y P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) : Prop := PairCodes.Binary p₁ p₂

/-- `P` with `i₁`, `i₂` is a coproduct of `X` and `Y`. -/
def Coproduct {X Y P : C} (i₁ : X ⟶ P) (i₂ : Y ⟶ P) : Prop :=
  ∀ (S : C) (a : X ⟶ S) (b : Y ⟶ S), ∃! u : P ⟶ S, i₁ ≫ u = a ∧ i₂ ≫ u = b

/-- `P` with the arrows `p i` is a product of the family `X`. -/
def FamilyProduct {I : Type w} {X : I → C} {P : C} (p : ∀ i, P ⟶ X i) : Prop :=
  ∀ (S : C) (a : ∀ i, S ⟶ X i), ∃! u : S ⟶ P, ∀ i, u ≫ p i = a i

/-- `P` with the arrows `j i` is a coproduct of the family `X`. -/
def FamilyCoproduct {I : Type w} {X : I → C} {P : C} (j : ∀ i, X i ⟶ P) : Prop :=
  ∀ (S : C) (a : ∀ i, X i ⟶ S), ∃! u : P ⟶ S, ∀ i, j i ≫ u = a i

/-- `e` is an equaliser of the parallel pair `f`, `g`. -/
structure Equaliser {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y) : Prop where
  fork : e ≫ f = e ≫ g
  mediate : ∀ (S : C) (k : S ⟶ X), k ≫ f = k ≫ g → ∃! u : S ⟶ E, u ≫ e = k

/-- `q` is a co-equaliser of the parallel pair `f`, `g`. -/
structure Coequaliser {X Y Q : C} (f g : X ⟶ Y) (q : Y ⟶ Q) : Prop where
  fork : f ≫ q = g ≫ q
  mediate : ∀ (S : C) (k : Y ⟶ S), f ≫ k = g ≫ k → ∃! u : Q ⟶ S, q ≫ u = k

/-- `p`, `q` are the legs of a pullback of the corner `r`, `s`. -/
abbrev Pullback {R S X P : C} (r : R ⟶ X) (s : S ⟶ X) (p : P ⟶ R) (q : P ⟶ S) : Prop :=
  SubobjectMeets.IsPull r s p q

/-- `i`, `j` are the legs of a pushout of the wedge `r`, `s`. -/
structure Pushout {X R S P : C} (r : X ⟶ R) (s : X ⟶ S) (i : R ⟶ P) (j : S ⟶ P) : Prop where
  comm : r ≫ i = s ≫ j
  mediate : ∀ (T : C) (a : R ⟶ T) (b : S ⟶ T), r ≫ a = s ≫ b →
    ∃! u : P ⟶ T, i ≫ u = a ∧ j ≫ u = b

/-- A diagram of shape `J`: an object for each node and an arrow for each edge. No composites and no
identities are required, as in Smith's Definition 19*. The shape may be empty. -/
structure Diagram (J : Type w) [Quiver.{t} J] (C : Type u) [Category.{v} C] where
  obj : J → C
  map : ∀ {i j : J}, (i ⟶ j) → (obj i ⟶ obj j)

/-- The family `l` of legs from `L` commutes with every edge of the diagram. -/
def Cone {J : Type w} [Quiver.{t} J] (D : Diagram J C) {L : C} (l : ∀ i, L ⟶ D.obj i) : Prop :=
  ∀ {i j : J} (e : i ⟶ j), l i ≫ D.map e = l j

/-- The family `l` of legs into `L` commutes with every edge of the diagram. -/
def Cocone {J : Type w} [Quiver.{t} J] (D : Diagram J C) {L : C} (l : ∀ i, D.obj i ⟶ L) : Prop :=
  ∀ {i j : J} (e : i ⟶ j), D.map e ≫ l j = l i

/-- A cone through which every cone factors exactly once. -/
structure Limit {J : Type w} [Quiver.{t} J] (D : Diagram J C) {L : C}
    (l : ∀ i, L ⟶ D.obj i) : Prop where
  cone : Cone D l
  mediate : ∀ (S : C) (a : ∀ i, S ⟶ D.obj i), Cone D a → ∃! u : S ⟶ L, ∀ i, u ≫ l i = a i

/-- A cocone that factors exactly once through every cocone. -/
structure Colimit {J : Type w} [Quiver.{t} J] (D : Diagram J C) {L : C}
    (l : ∀ i, D.obj i ⟶ L) : Prop where
  cocone : Cocone D l
  mediate : ∀ (S : C) (a : ∀ i, D.obj i ⟶ S), Cocone D a → ∃! u : L ⟶ S, ∀ i, l i ≫ u = a i

/-- `ev` makes `E` an exponential of `K` by `B`. The products `A × B` that occur are given with their
projections, so no choice of products is hidden: `h` is the transpose of `f` when, for a product
`p₁ : P ⟶ A`, `p₂ : P ⟶ B`, the arrow `h × 1` followed by `ev` is `f`. -/
structure Exponential {B K E Q : C} (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K) : Prop where
  product : Product q₁ q₂
  transpose : ∀ {A P : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B), Product p₁ p₂ → ∀ f : P ⟶ K,
    ∃! h : A ⟶ E, ∀ m : P ⟶ Q, m ≫ q₁ = p₁ ≫ h → m ≫ q₂ = p₂ → m ≫ ev = f

end Arche.Lessons.Category.Universal
