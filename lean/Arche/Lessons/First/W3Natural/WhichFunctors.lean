import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.CategoryTheory.Opposites
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
Which rules on groups are functors to sets, and the natural maps from the solutions of `x² = e` to all
elements. In Lean `f ≫ g` is the prose `g ∘ f`, and the neutral element `e` is written `1`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.WhichFunctors

open CategoryTheory

universe u

/-- The set `T(G)` of all `x` with `x² = e`. -/
abbrev Roots (G : Type u) [Group G] : Type u := {x : G // x ^ 2 = 1}

/-- The set `E(G)` of all elements of order exactly `2`. -/
abbrev OrderTwo (G : Type u) [Group G] : Type u := {x : G // orderOf x = 2}

/-! ### Step 1. The solutions of an equation -/

/-- From `x² = e` follows `f(x)² = f(x²) = e`. -/
theorem root_image {G H : Type u} [Group G] [Group H] (f : G →* H) {x : G} (hx : x ^ 2 = 1) :
    f x ^ 2 = 1 := by
  rw [← map_pow, hx, map_one]

/-- The functor `T`, with the restrictions of the homomorphisms. -/
def T : GrpCat.{u} ⥤ Type u where
  obj G := Roots G
  map f := TypeCat.ofHom fun x => ⟨f x.1, root_image f.hom x.2⟩
  map_id G := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-! ### Step 2. Elements of order two -/

/-- A group with two elements, `{1, -1}` with multiplication, in the universe `u`. -/
abbrev C : GrpCat.{u} := GrpCat.of (ULift.{u} ℤˣ)

/-- The element `-1` of `C`. -/
def minus : C.{u} := ULift.up (-1)

theorem two (c : C.{u}) : c = 1 ∨ c = minus :=
  (Int.units_eq_one_or c.down).imp ULift.ext ULift.ext

theorem minus_ne : minus.{u} ≠ 1 := fun h => absurd (congrArg ULift.down h) (by decide)

theorem minus_sq : minus.{u} ^ 2 = 1 := ULift.ext (by decide)

/-- No functor has the sets `E(G)` as values, whatever it does with the homomorphisms. -/
theorem noFunctor (F : GrpCat.{u} ⥤ Type u) (hF : ∀ G : GrpCat.{u}, Nonempty (F.obj G ≃ OrderTwo G)) :
    False := by
  let I : GrpCat.{u} := GrpCat.of PUnit.{u + 1}
  let toI : C.{u} ⟶ I := GrpCat.ofHom 1
  obtain ⟨eC⟩ := hF C
  obtain ⟨eI⟩ := hF I
  -- `E(C)` has an element, namely `-1`.
  have start : OrderTwo C.{u} := ⟨minus, orderOf_eq_prime minus_sq minus_ne⟩
  -- `E(1)` is empty.
  have empty : OrderTwo I → False := fun x => by
    have one : x.1 = 1 := rfl
    have order := x.2
    rw [one, orderOf_one] at order
    exact absurd order (by decide)
  exact empty (eI (F.map toI (eC.symm start)))

/-! ### Step 3. Subgroups -/

/-- Images of subgroups. -/
def images : GrpCat.{u} ⥤ Type u where
  obj G := Subgroup G
  map f := TypeCat.ofHom fun K => K.map f.hom
  map_id G := by
    ext K x
    exact ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  map_comp f g := by
    ext K x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

/-- Inverse images of subgroups, on the opposite category. -/
def inverseImages : GrpCat.{u}ᵒᵖ ⥤ Type u where
  obj G := Subgroup G.unop
  map f := TypeCat.ofHom fun L => L.comap f.unop.hom
  map_id G := by
    ext L x
    exact Iff.rfl
  map_comp f g := by
    ext L x
    exact Iff.rfl

/-- `x.cat.natural.which-are-functors.solution`.
(a) There is a functor with the values `T(G)`, and it restricts the homomorphisms.
(b) There is no functor with the values `E(G)`, not even up to bijections.
(c) There is a functor with the sets of subgroups as values, by images, and one on the opposite category,
by inverse images. -/
theorem whichAreFunctors :
    (∃ F : GrpCat.{u} ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj G = Roots G,
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (x : F.obj G),
        (cast (value H) (F.map f x)).1 = f (cast (value G) x).1) ∧
    (¬ ∃ F : GrpCat.{u} ⥤ Type u, ∀ G : GrpCat.{u}, Nonempty (F.obj G ≃ OrderTwo G)) ∧
    (∃ F : GrpCat.{u} ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj G = Subgroup G,
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (K : F.obj G),
        ((cast (value H) (F.map f K) : Subgroup H) : Set H) = f '' (cast (value G) K : Subgroup G)) ∧
    ∃ F : GrpCat.{u}ᵒᵖ ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj (Opposite.op G) = Subgroup G,
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (L : F.obj (Opposite.op H)),
        ((cast (value G) (F.map f.op L) : Subgroup G) : Set G) = f ⁻¹' (cast (value H) L : Subgroup H) :=
  ⟨⟨T, fun _ => rfl, fun _ _ _ _ => rfl⟩, fun ⟨F, hF⟩ => noFunctor F hF,
    ⟨images, fun _ => rfl, fun _ _ _ _ => rfl⟩, ⟨inverseImages, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩

/-! ### Natural maps from `T` to `U` -/

/-- The functor `U` from groups to sets. -/
abbrev U : GrpCat.{u} ⥤ Type u := forget GrpCat.{u}

/-- The family `x ↦ x`. -/
def inclusion : T.{u} ⟶ U.{u} where
  app G := TypeCat.ofHom fun x : Roots G => x.1
  naturality G H f := by
    ext x
    rfl

/-- The family `x ↦ e`. -/
def neutral : T.{u} ⟶ U.{u} where
  app G := TypeCat.ofHom fun _ : Roots G => (1 : G)
  naturality G H f := by
    ext x
    exact (map_one f.hom).symm

/-- Since `x² = e`, there is a homomorphism `h : C → G` with `h(-1) = x`. -/
theorem through {G : GrpCat.{u}} (x : Roots G) : ∃ h : C.{u} ⟶ G, h minus = x.1 := by
  classical
  have sq : x.1 * x.1 = 1 := by rw [← pow_two, x.2]
  let h : C.{u} → G := fun c => if c = 1 then 1 else x.1
  have h_one : h 1 = 1 := ite_eq_left rfl
  have h_minus : h minus = x.1 := ite_eq_right minus_ne
  have mm : minus.{u} * minus = 1 := by rw [← pow_two, minus_sq]
  have mul : ∀ c d : C.{u}, h (c * d) = h c * h d := fun c d => by
    rcases two c with rfl | rfl
    · rw [one_mul, h_one, one_mul]
    · rcases two d with rfl | rfl
      · rw [mul_one, h_one, mul_one]
      · rw [mm, h_one, h_minus, sq]
  exact ⟨GrpCat.ofHom { toFun := h, map_one' := h_one, map_mul' := mul }, h_minus⟩

/-- `-1` as an element of `T(C)`. -/
def minusRoot : T.{u}.obj C := ⟨minus, minus_sq⟩

/-- Step 1. The value at `-1` decides: `α_G(x) = h(α_C(-1))`. -/
theorem decided (α : T.{u} ⟶ U.{u}) {G : GrpCat.{u}} (x : Roots G) (h : C.{u} ⟶ G)
    (hh : h minus = x.1) : α.app G x = h (α.app C minusRoot) := by
  have natural : α.app G (T.map h minusRoot) = h (α.app C minusRoot) :=
    ConcreteCategory.congr_hom (α.naturality h) minusRoot
  have start : T.map h minusRoot = x := Subtype.ext hh
  rw [start] at natural
  exact natural

/-- `x.cat.natural.square-roots.solution`. The families `x ↦ x` and `x ↦ e` are natural transformations
from `T` to `U`, they are different, and every natural transformation is one of them: there are exactly
two. The arrows of `T` are the restrictions of the homomorphisms. -/
theorem squareRoots :
    (∀ (G H : GrpCat.{u}) (f : G ⟶ H) (x : Roots G), (T.map f x : Roots H).1 = f x.1) ∧
    (∀ (G : GrpCat.{u}) (x : Roots G), inclusion.app G x = x.1) ∧
    (∀ (G : GrpCat.{u}) (x : Roots G), neutral.app G x = (1 : G)) ∧
    inclusion.{u} ≠ neutral ∧
    (∀ α : T.{u} ⟶ U.{u}, α = inclusion ∨ α = neutral) ∧
    Nat.card (T.{u} ⟶ U.{u}) = 2 := by
  have ne : inclusion.{u} ≠ neutral := fun same => by
    have values : inclusion.app C minusRoot = neutral.app C minusRoot := by rw [same]
    exact minus_ne values
  have all : ∀ α : T.{u} ⟶ U.{u}, α = inclusion ∨ α = neutral := fun α => by
    rcases two (α.app C minusRoot) with one | other
    · right
      ext G x
      obtain ⟨h, hh⟩ := through x
      exact (decided α x h hh).trans ((congrArg h one).trans (map_one h.hom))
    · left
      ext G x
      obtain ⟨h, hh⟩ := through x
      exact (decided α x h hh).trans ((congrArg h other).trans hh)
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ne, all, ?_⟩
  rw [Nat.card_eq_two_iff]
  exact ⟨inclusion, neutral, ne, Set.eq_univ_of_forall all⟩

end Arche.Lessons.First.W3Natural.WhichFunctors
