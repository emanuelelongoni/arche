import Mathlib.CategoryTheory.Groupoid
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic

/-!
# A reading in which an equation has many proofs

Certificates for `logic.typed.groupoids.proof` and `logic.typed.false-one-proof.witness`. Mathlib
gives the definitions of a groupoid and of a functor to sets. Its composition is written in the order
of the arrows, so `u ≫ v` is the arrow `v ∘ u` of the text.
-/

namespace Arche.Lessons.First.W1Types.Groupoids
open CategoryTheory

universe w v u

section Reading
variable (A : Type u) [Groupoid.{v} A]

/-- The objects of `E`: the triples `(x, y, q)` with `q ∈ Hom(x, y)` -/
structure Triple where
  x : A
  y : A
  q : x ⟶ y

variable {A}

/-- The arrows of `E`: the pairs `(u, v)` with `v ∘ q = q' ∘ u` -/
@[ext] structure Square (s t : Triple A) where
  u : s.x ⟶ t.x
  v : s.y ⟶ t.y
  comm : s.q ≫ v = u ≫ t.q

/-- `E` is a groupoid; composition, identities and inverses are formed in both members. -/
instance : Groupoid (Triple A) where
  Hom := Square
  id s := ⟨𝟙 _, 𝟙 _, by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.u ≫ g.u, f.v ≫ g.v, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  inv f := ⟨Groupoid.inv f.u, Groupoid.inv f.v, by
    rw [← cancel_epi f.u, ← Category.assoc, ← f.comm, Category.assoc, Groupoid.comp_inv,
      ← Category.assoc, Groupoid.comp_inv, Category.comp_id, Category.id_comp]⟩
  id_comp _ := Square.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Square.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Square.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
  inv_comp _ := Square.ext (Groupoid.inv_comp _) (Groupoid.inv_comp _)
  comp_inv _ := Square.ext (Groupoid.comp_inv _) (Groupoid.comp_inv _)

/-- An arrow of `E` from `s` to `t`, given by its two members -/
def sq {s t : Triple A} (u : s.x ⟶ t.x) (v : s.y ⟶ t.y) (h : s.q ≫ v = u ≫ t.q) : s ⟶ t :=
  Square.mk u v h

/-- An element of a family of sets: `b(x) ∈ B(x)` with `B(u)(b(x)) = b(y)` for all arrows `u` -/
def IsElement {X : Type*} [Category X] (B : X ⥤ Type w) (b : ∀ x, B.obj x) : Prop :=
  ∀ ⦃x y : X⦄ (u : x ⟶ y), B.map u (b x) = b y

variable (A) in
/-- `x ↦ (x, x, id_x)`, and `u ↦ (u, u)` for arrows -/
def diagonal : A ⥤ Triple A where
  obj x := ⟨x, x, 𝟙 x⟩
  map u := sq u u (by rw [Category.id_comp, Category.comp_id])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The family `x ↦ C(x, x, id_x)` over `A` -/
abbrev onDiagonal (C : Triple A ⥤ Type w) : A ⥤ Type w := diagonal A ⋙ C

/-- Step 1: `(id_x, q)` is an arrow from `(x, x, id_x)` to `(x, y, q)`. -/
def toTriple (t : Triple A) : (diagonal A).obj t.x ⟶ t := sq (𝟙 t.x) t.q rfl

/-- Step 2: the value at `(x, y, q)` is forced. -/
theorem forced (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x) (c : ∀ t, C.obj t)
    (hc : IsElement C c) (h : ∀ x, c ((diagonal A).obj x) = d x) (t : Triple A) :
    c t = C.map (toTriple t) (d t.x) := by
  rw [← h t.x]; exact (hc (toTriple t)).symm

/-- Step 3: `(u, v) ∘ (id_x, q) = (id_x', q') ∘ (u, u)` -/
theorem two_ways {s t : Triple A} (f : s ⟶ t) :
    toTriple s ≫ f = (diagonal A).map (Square.u f) ≫ toTriple t := by
  refine Square.ext ?_ (Square.comm f)
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Step 3: the formula defines an element. -/
theorem allowed (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x)
    (hd : IsElement (onDiagonal C) d) :
    IsElement C (fun t => C.map (toTriple t) (d t.x)) ∧
      ∀ x, C.map (toTriple ((diagonal A).obj x)) (d x) = d x := by
  constructor
  · intro s t f
    have h1 : C.map f (C.map (toTriple s) (d s.x)) = C.map (toTriple s ≫ f) (d s.x) := by
      rw [C.map_comp]; rfl
    have h2 : C.map ((diagonal A).map (Square.u f) ≫ toTriple t) (d s.x) =
        C.map (toTriple t) (C.map ((diagonal A).map (Square.u f)) (d s.x)) := by
      rw [C.map_comp]; rfl
    have h3 : C.map ((diagonal A).map (Square.u f)) (d s.x) = d t.x := hd (Square.u f)
    change C.map f (C.map (toTriple s) (d s.x)) = _
    rw [h1, two_ways, h2, h3]
  · intro x
    -- `(id_x, id_x)` is the identity of `(x, x, id_x)`
    exact congrArg (fun f => f (d x)) (C.map_id ((diagonal A).obj x))

variable (A) in
/-- The rule J in the reading of types as groupoids, for families of sets. An element `d` of
`x ↦ C(x, x, refl_x)` gives an element `c` of `C`, and `c(x, x, refl_x) = d(x)`. -/
def RuleJ : Prop :=
  ∀ (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x), IsElement (onDiagonal C) d →
    ∃ c : ∀ t, C.obj t, IsElement C c ∧ ∀ x, c ⟨x, x, 𝟙 x⟩ = d x

/-- Statement (a) -/
theorem exactly_one (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x)
    (hd : IsElement (onDiagonal C) d) :
    ∃! c : ∀ t, C.obj t, IsElement C c ∧ ∀ x, c ⟨x, x, 𝟙 x⟩ = d x :=
  ⟨_, allowed C d hd, fun c hc => funext fun t => forced C d c hc.1 hc.2 t⟩

variable (A) in
theorem ruleJ : RuleJ.{w} A := fun C d hd => (exactly_one C d hd).exists

end Reading

/-! ### A group as a groupoid -/

/-- The single object `*` for a group `G` -/
inductive Pt (G : Type v) : Type u
  | star

/-- Step 4: a group is a groupoid with one object. The arrow `v ∘ u` is the product `v u`. -/
instance (G : Type v) [Group G] : Groupoid.{v} (Pt.{v, u} G) where
  Hom _ _ := G
  id _ := (1 : G)
  comp u v := (v * u : G)
  inv u := (u⁻¹ : G)
  id_comp u := mul_one (M := G) u
  comp_id u := one_mul (M := G) u
  assoc u v w := (mul_assoc (G := G) w v u).symm
  inv_comp u := mul_inv_cancel (G := G) u
  comp_inv u := inv_mul_cancel (G := G) u

/-- **logic.typed.groupoids.proof.** `E` is the groupoid `Triple A` of all triples.
(a) If `C` is a family of sets over `E` and `d` an element of `x ↦ C(x, x, id_x)`, there is exactly one
element `c` of `C` with `c(x, x, id_x) = d(x)` for all `x`. So the rule J holds.
(b) For a group `G` with more than one element there is a groupoid with a single object `*`, in which
`Hom(*, *)` is `G`, with the product as composition and the neutral element as `refl_*`. Its arrows
from `*` to `*` correspond to the elements of `G`, and some are different from `refl_*`. -/
theorem groupoids :
    (∀ (A : Type u) [Groupoid.{v} A],
      (∀ (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x), IsElement (onDiagonal C) d →
        ∃! c : ∀ t, C.obj t, IsElement C c ∧ ∀ x, c ⟨x, x, 𝟙 x⟩ = d x) ∧ RuleJ.{w} A) ∧
    (∀ (G : Type v) [Group G] [Nontrivial G],
      (∀ x : Pt.{v, u} G, x = .star) ∧
      (∃ e : ((Pt.star : Pt.{v, u} G) ⟶ .star) ≃ G,
        e (𝟙 _) = 1 ∧ ∀ a b, e (a ≫ b) = e b * e a) ∧
      ∃ q : (Pt.star : Pt.{v, u} G) ⟶ .star, q ≠ 𝟙 _) := by
  refine ⟨fun A _ => ⟨exactly_one, ruleJ A⟩, fun G _ _ => ⟨fun x => ?_, ?_, ?_⟩⟩
  · cases x; rfl
  · exact ⟨Equiv.refl G, rfl, fun _ _ => rfl⟩
  · exact exists_ne (1 : G)

/-! ### A loop that is not trivial -/

/-- The groupoid of the example: one object `*`, and `Hom(*, *) = {1, -1}` -/
abbrev Loop : Type := Pt.{0, 0} ℤˣ

/-- The example: the rule J holds, `* = *` has exactly the two elements `1` and `-1`, they are
different, and `refl_* = 1`. -/
theorem loop : RuleJ.{w} Loop ∧
    ∃ one minus : (Pt.star : Loop) ⟶ .star, 𝟙 _ = one ∧ minus ≠ one ∧ minus ≫ minus = one ∧
      ∀ q : (Pt.star : Loop) ⟶ .star, q = one ∨ q = minus :=
  ⟨ruleJ Loop, (1 : ℤˣ), (-1 : ℤˣ), rfl,
    (by decide : (-1 : ℤˣ) ≠ 1), rfl, fun q => Int.units_eq_one_or q⟩

/-- **logic.typed.false-one-proof.witness.** It is false that in every reading of a type as a
groupoid in which the rule J holds, every element `q` of `a = a` is equal to `refl_a`. -/
theorem false_one_proof :
    ¬ ∀ (A : Type) [Groupoid.{0} A], RuleJ.{w} A → ∀ (a : A) (q : a ⟶ a), q = 𝟙 a := by
  intro h
  obtain ⟨hJ, one, minus, e, ne, -⟩ := loop.{w}
  exact ne ((h Loop hJ .star minus).trans e)

end Arche.Lessons.First.W1Types.Groupoids
