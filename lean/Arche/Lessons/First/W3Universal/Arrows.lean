import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic

/-!
Universal arrows and universal elements, and three facts on universal arrows: how unique they are,
that the object alone may have symmetries, and that they are the initial solutions.
In Lean `f ≫ g` is the prose `g ∘ f`, first `f` and then `g`. Mathlib's `StructuredArrow.IsUniversal`
and its lemmas on initial objects are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Universal.Arrows

open CategoryTheory Opposite

universe u v u₁ v₁ u₂ v₂ w

/-! ### The definitions -/

/-- `cat.universal.arrow`. The pair `(X, u)` is a universal arrow from `A` to `G`: every arrow
`f : A → G(B)` is `G(h) ∘ u` for exactly one arrow `h : X → B`. -/
def IsUniversalArrow {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (G : D ⥤ C) (A : C) (X : D) (u : A ⟶ G.obj X) : Prop :=
  ∀ (B : D) (f : A ⟶ G.obj B), ∃! h : X ⟶ B, f = u ≫ G.map h

/-- `cat.universal.element`. The pair `(X, x)` is a universal element of `F`: every `b ∈ F(B)` is
`F(h)(x)` for exactly one arrow `h : X → B`. -/
def IsUniversalElement {D : Type u₁} [Category.{v₁} D] (F : D ⥤ Type w) (X : D) (x : F.obj X) :
    Prop :=
  ∀ (B : D) (b : F.obj B), ∃! h : X ⟶ B, F.map h x = b

/-- `cat.universal.element`, for a contravariant functor: every `b ∈ F(B)` is `F(h)(x)` for exactly
one arrow `h : B → X` of `D`. -/
def IsUniversalElementOp {D : Type u₁} [Category.{v₁} D] (F : Dᵒᵖ ⥤ Type w) (X : D)
    (x : F.obj (op X)) : Prop :=
  ∀ (B : D) (b : F.obj (op B)), ∃! h : B ⟶ X, F.map h.op x = b

/-- `cat.cancel.initial`. For every object `B` there is exactly one arrow `X → B`. -/
def Initial {D : Type u₁} [Category.{v₁} D] (X : D) : Prop :=
  ∀ B : D, ∃! _h : X ⟶ B, True

/-- `cat.universal.element`, the last part: a universal element of `F` is a universal arrow from a
set with one element to `F`. -/
theorem universalElement_iff_arrow {D : Type u₁} [Category.{v₁} D] (F : D ⥤ Type w) (X : D)
    (x : F.obj X) :
    IsUniversalElement F X x ↔ IsUniversalArrow F PUnit.{w + 1} X (↾fun _ => x) := by
  have key : ∀ (B : D) (f : (PUnit.{w + 1} : Type w) ⟶ F.obj B) (h : X ⟶ B),
      f = (↾fun _ => x) ≫ F.map h ↔ F.map h x = f PUnit.unit := by
    intro B f h
    constructor
    · intro e
      rw [e]
      rfl
    · intro e
      ext a
      exact e.symm
  constructor
  · intro hx B f
    simpa only [key] using hx B (f PUnit.unit)
  · intro hx B b
    have h := hx B (↾fun _ => b)
    simp only [key] at h
    exact h

/-! ### How unique a universal arrow is -/

section Unique

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
  {G : D ⥤ C} {A : C} {X : D} {u : A ⟶ G.obj X}

/-- Step 1. The only arrow `h : X → X` with `G(h) ∘ u = u` is the identity: the identity satisfies
the equation, and by the property for `f = u` there is only one such arrow. -/
theorem only_identity (hu : IsUniversalArrow G A X u) (h : X ⟶ X) :
    u ≫ G.map h = u ↔ h = 𝟙 X := by
  have one : u ≫ G.map (𝟙 X) = u := by rw [G.map_id, Category.comp_id]
  constructor
  · intro hh
    exact (hu X u).unique hh.symm one.symm
  · rintro rfl
    exact one

/-- Step 2. The only arrow `k : X → Y` with `G(k) ∘ u = v` is an isomorphism. -/
theorem comparison (hu : IsUniversalArrow G A X u) {Y : D} {v : A ⟶ G.obj Y}
    (hv : IsUniversalArrow G A Y v) :
    (∃! k : X ⟶ Y, u ≫ G.map k = v) ∧ ∀ k : X ⟶ Y, u ≫ G.map k = v → IsIso k := by
  refine ⟨by simpa only [eq_comm] using hu Y v, fun k hk => ?_⟩
  obtain ⟨l, hl, -⟩ := hv X u
  have hl : v ≫ G.map l = u := hl.symm
  have back : k ≫ l = 𝟙 X := by
    refine (only_identity hu _).1 ?_
    rw [G.map_comp, ← Category.assoc, hk, hl]
  have forth : l ≫ k = 𝟙 Y := by
    refine (only_identity hv _).1 ?_
    rw [G.map_comp, ← Category.assoc, hl, hk]
  exact ⟨l, back, forth⟩

/-- Step 3. If `k : X → Y` is an isomorphism, then `(Y, G(k) ∘ u)` is universal. -/
theorem transport (hu : IsUniversalArrow G A X u) {Y : D} (k : X ≅ Y) :
    IsUniversalArrow G A Y (u ≫ G.map k.hom) := by
  intro B f
  obtain ⟨h, hh, only⟩ := hu B f
  -- `m` solves the equation if and only if `m ∘ k` is the one arrow `h`
  have key : ∀ m : Y ⟶ B, f = (u ≫ G.map k.hom) ≫ G.map m ↔ k.hom ≫ m = h := by
    intro m
    rw [Category.assoc, ← G.map_comp]
    constructor
    · intro e
      exact only _ e
    · intro e
      rw [e]
      exact hh
  refine ⟨k.inv ≫ h, (key _).2 (by rw [← Category.assoc, k.hom_inv_id, Category.id_comp]), ?_⟩
  intro m hm
  rw [← (key m).1 hm, ← Category.assoc, k.inv_hom_id, Category.id_comp]

/-- **`cat.universal.unique.proof`.** Let `(X, u)` be a universal arrow from `A` to `G`.
(a) The only arrow `h : X → X` with `G(h) ∘ u = u` is the identity. (b) If `(Y, v)` is universal too,
there is exactly one `k : X → Y` with `G(k) ∘ u = v`, and it is an isomorphism. (c) If `k : X → Y` is
an isomorphism, `(Y, G(k) ∘ u)` is universal. So `k ↦ G(k) ∘ u` is a one-to-one correspondence
between the isomorphisms `X → Y` and the universal arrows `(Y, v)`. -/
theorem unique (G : D ⥤ C) (A : C) (X : D) (u : A ⟶ G.obj X) (hu : IsUniversalArrow G A X u) :
    (∀ h : X ⟶ X, u ≫ G.map h = u ↔ h = 𝟙 X) ∧
    (∀ (Y : D) (v : A ⟶ G.obj Y), IsUniversalArrow G A Y v →
      (∃! k : X ⟶ Y, u ≫ G.map k = v) ∧ ∀ k : X ⟶ Y, u ≫ G.map k = v → IsIso k) ∧
    (∀ (Y : D) (k : X ≅ Y), IsUniversalArrow G A Y (u ≫ G.map k.hom)) ∧
    (∀ Y : D, Set.BijOn (fun k : X ≅ Y => u ≫ G.map k.hom) Set.univ
      {v | IsUniversalArrow G A Y v}) := by
  refine ⟨only_identity hu, fun Y v hv => comparison hu hv, fun Y k => transport hu k, fun Y => ?_⟩
  refine ⟨fun k _ => transport hu k, ?_, ?_⟩
  · intro k _ k' _ e
    have e : u ≫ G.map k.hom = u ≫ G.map k'.hom := e
    exact Iso.ext ((comparison hu (transport hu k')).1.unique e rfl)
  · intro v hv
    obtain ⟨⟨k, hk, -⟩, iso⟩ := comparison hu hv
    have := iso k hk
    exact ⟨asIso k, Set.mem_univ _, hk⟩

end Unique

/-! ### The integers with one chosen element -/

section Integers

/-- The group of the integers, in the universe `u`. `Multiplicative` says that its operation, which
Lean writes as a product, is the addition of integers. -/
abbrev Z : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative ℤ))

/-- The integer `n` as an element of the group. -/
abbrev int (n : ℤ) : Z.{u} := ⟨Multiplicative.ofAdd n⟩

/-- The homomorphism `n ↦ bⁿ`. -/
def powers {B : GrpCat.{u}} (b : B) : Z.{u} ⟶ B :=
  GrpCat.ofHom
    { toFun := fun n => b ^ (Multiplicative.toAdd n.down)
      map_one' := zpow_zero b
      map_mul' := fun m n => zpow_add b (Multiplicative.toAdd m.down) (Multiplicative.toAdd n.down) }

/-- For every element `b` there is exactly one homomorphism `h` with `h(1) = b`, namely `n ↦ bⁿ`. -/
theorem hom_iff {B : GrpCat.{u}} (b : B) (h : Z.{u} ⟶ B) : h (int 1) = b ↔ h = powers b := by
  constructor
  · intro e
    ext n
    have hn : n = (int 1 : Z.{u}) ^ (Multiplicative.toAdd n.down) := by
      apply ULift.ext
      apply Multiplicative.toAdd.injective
      simp [int]
    calc h n = h ((int 1 : Z.{u}) ^ (Multiplicative.toAdd n.down)) := by rw [← hn]
      _ = h (int 1) ^ (Multiplicative.toAdd n.down) := map_zpow h.hom _ _
      _ = b ^ (Multiplicative.toAdd n.down) := by rw [e]
  · rintro rfl
    exact zpow_one b

/-- The map `n ↦ -n` is an isomorphism; it is its own inverse. -/
def turn : Z.{u} ≅ Z.{u} where
  hom := GrpCat.ofHom
    { toFun := fun n => int (-Multiplicative.toAdd n.down)
      map_one' := rfl
      map_mul' := fun m n => congrArg int
        (neg_add (Multiplicative.toAdd m.down) (Multiplicative.toAdd n.down)) }
  inv := GrpCat.ofHom
    { toFun := fun n => int (-Multiplicative.toAdd n.down)
      map_one' := rfl
      map_mul' := fun m n => congrArg int
        (neg_add (Multiplicative.toAdd m.down) (Multiplicative.toAdd n.down)) }
  hom_inv_id := by
    ext n
    exact neg_neg (Multiplicative.toAdd n.down)
  inv_hom_id := by
    ext n
    exact neg_neg (Multiplicative.toAdd n.down)

/-- The map from a set with one element to the integers with the value `n`. -/
abbrev choose (n : ℤ) : (PUnit.{u + 1} : Type u) ⟶ (forget GrpCat.{u}).obj Z.{u} := ↾fun _ => int n

/-- The integers with the element `1` are a universal arrow. -/
theorem one_universal : IsUniversalArrow (forget GrpCat.{u}) PUnit.{u + 1} Z (choose 1) := by
  refine (universalElement_iff_arrow (forget GrpCat.{u}) Z (int 1)).1 fun B b => ?_
  exact ⟨powers b, (hom_iff b _).2 rfl, fun h hh => (hom_iff b h).1 hh⟩

/-- **`cat.universal.false-rigid.witness`.** For every group `B` and `b ∈ B` the map `n ↦ bⁿ` is the
only homomorphism from the integers with `h(1) = b`; so the integers with `1` are a universal arrow
from a set with one element to the functor of elements. The map `n ↦ -n` is an isomorphism, is not
the identity, and does not keep the chosen element: it sends `1` to `-1`. The integers with `-1` are
another universal arrow. Hence the claim is false. -/
theorem false_rigid :
    (∀ (B : GrpCat.{u}) (b : B),
      (∀ n : ℤ, powers b (int n) = b ^ n) ∧ ∀ h : Z.{u} ⟶ B, h (int 1) = b ↔ h = powers b) ∧
    IsUniversalArrow (forget GrpCat.{u}) PUnit.{u + 1} Z (choose 1) ∧
    (∀ n : ℤ, turn.{u}.hom (int n) = int (-n)) ∧
    turn.{u} ≠ Iso.refl Z ∧
    choose 1 ≫ (forget GrpCat.{u}).map turn.hom ≠ choose 1 ∧
    IsUniversalArrow (forget GrpCat.{u}) PUnit.{u + 1} Z (choose (-1)) ∧
    (choose.{u} (-1) ≠ choose 1) ∧
    ¬ ∀ (D : Type (u + 1)) [Category.{u} D] (C : Type (u + 1)) [Category.{u} C] (G : D ⥤ C) (A : C)
        (X : D) (u : A ⟶ G.obj X), IsUniversalArrow G A X u → ∀ k : X ≅ X, k = Iso.refl X := by
  have differ : (int (-1) : Z.{u}) ≠ int 1 := by
    intro e
    have e : (-1 : ℤ) = 1 := congrArg (fun n : Z.{u} => Multiplicative.toAdd n.down) e
    omega
  have moves : choose (-1) ≠ choose.{u} 1 := fun e =>
    differ (congrArg (fun f : (PUnit.{u + 1} : Type u) ⟶ _ => f PUnit.unit) e)
  have not_one : turn.{u} ≠ Iso.refl Z := fun e =>
    differ (congrArg (fun k : Z.{u} ≅ Z => k.hom (int 1)) e)
  exact ⟨fun B b => ⟨fun _ => rfl, hom_iff b⟩, one_universal, fun _ => rfl, not_one, moves,
    transport one_universal turn, moves,
    fun claim => not_one (claim _ _ _ _ _ _ one_universal turn)⟩

end Integers

/-! ### Universal arrows are the initial solutions -/

section InitialSolutions

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

/-- Step 1. An arrow `(X, u) → (B, f)` of the category of solutions is an arrow `h : X → B` with
`G(h) ∘ u = f`. So exactly one for every `(B, f)` is the definition of a universal arrow. -/
theorem initial_solution (G : D ⥤ C) (A : C) (X : D) (u : A ⟶ G.obj X) :
    Initial (StructuredArrow.mk u : StructuredArrow A G) ↔ IsUniversalArrow G A X u := by
  constructor
  · intro hX B f
    obtain ⟨h, -, only⟩ := hX (StructuredArrow.mk f)
    refine ⟨h.right, (StructuredArrow.w h).symm, fun h' e => ?_⟩
    exact congrArg (·.right) (only (StructuredArrow.homMk h' e.symm) trivial)
  · intro hu S
    obtain ⟨h, e, only⟩ := hu S.right S.hom
    refine ⟨StructuredArrow.homMk h e.symm, trivial, fun h' _ => ?_⟩
    exact StructuredArrow.ext _ _ (only h'.right (StructuredArrow.w h').symm)

/-- Step 2. In the category with one arrow every equation holds, so only the count of the arrows
`X → B` is left. -/
theorem initial_object (G : D ⥤ Discrete PUnit.{w + 1}) (X : D) :
    Initial X ↔ IsUniversalArrow G (G.obj X) X (𝟙 (G.obj X)) := by
  have all : ∀ (B : D) (f : G.obj X ⟶ G.obj B) (h : X ⟶ B), f = 𝟙 (G.obj X) ≫ G.map h :=
    fun B f h => Subsingleton.elim _ _
  constructor
  · intro hX B f
    obtain ⟨h, -, only⟩ := hX B
    exact ⟨h, all B f h, fun h' _ => only h' trivial⟩
  · intro hX B
    obtain ⟨h, -, only⟩ := hX B (eqToHom (Subsingleton.elim _ _))
    exact ⟨h, trivial, fun h' _ => only h' (all B _ h')⟩

/-- **`cat.universal.initial.proof`.** (a) `(X, u)` is a universal arrow from `A` to `G` if and only
if it is an initial object of the category `A ↓ G` of solutions. (b) For the only functor `G` to the
category with one object and one arrow, `X` is initial if and only if `(X, 1)` is a universal arrow
from the one object to `G`. In particular two initial objects of `A ↓ G` are joined by exactly one
isomorphism. -/
theorem initial :
    (∀ (G : D ⥤ C) (A : C) (X : D) (u : A ⟶ G.obj X),
      IsUniversalArrow G A X u ↔ Initial (StructuredArrow.mk u : StructuredArrow A G)) ∧
    ((∃! _G : D ⥤ Discrete PUnit.{w + 1}, True) ∧
      ∀ (G : D ⥤ Discrete PUnit.{w + 1}) (X : D),
        Initial X ↔ IsUniversalArrow G (G.obj X) X (𝟙 (G.obj X))) ∧
    (∀ (G : D ⥤ C) (A : C) (S T : StructuredArrow A G), Initial S → Initial T →
      ∃! _k : S ≅ T, True) := by
  refine ⟨fun G A X u => (initial_solution G A X u).symm, ⟨?_, initial_object⟩, ?_⟩
  · exact ⟨(Functor.const D).obj ⟨PUnit.unit⟩, trivial, fun G _ =>
      CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _⟩
  · intro G A S T hS hT
    obtain ⟨k, -, onlyk⟩ := hS T
    obtain ⟨l, -, -⟩ := hT S
    exact ⟨⟨k, l, (hS S).unique trivial trivial, (hT T).unique trivial trivial⟩, trivial,
      fun k' _ => Iso.ext (onlyk k'.hom trivial)⟩

end InitialSolutions

end Arche.Lessons.First.W3Universal.Arrows
