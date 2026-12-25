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

/-! ### The example: the turns of a square -/

lemma map_back {A : Type u} [Groupoid.{v} A] (B : A ⥤ Type w) {x y : A} (u : x ⟶ y) (b : B.obj y) :
    B.map u (B.map (Groupoid.inv u) b) = b := by
  rw [← CategoryTheory.comp_apply, ← B.map_comp, Groupoid.inv_comp]; simp

/-- The family `(x, y, q) ↦ (B(x) → B(y))` over `E`. The arrow `(u, v)` carries `f` to
`B(v) ∘ f ∘ B(u⁻¹)`. -/
def maps {A : Type u} [Groupoid.{v} A] (B : A ⥤ Type w) : Triple A ⥤ Type w where
  obj t := B.obj t.x → B.obj t.y
  map f := TypeCat.ofHom fun g b => B.map (Square.v f) (g (B.map (Groupoid.inv (Square.u f)) b))
  map_id t := by
    ext g b
    change B.map (𝟙 t.y) (g (B.map (Groupoid.inv (𝟙 t.x)) b)) = g b
    rw [show Groupoid.inv (𝟙 t.x) = 𝟙 t.x by rw [Groupoid.inv_eq_inv, IsIso.inv_id]]
    simp
  map_comp {r s t} f f' := by
    ext g b
    change B.map (Square.v f ≫ Square.v f') (g (B.map (Groupoid.inv (Square.u f ≫ Square.u f')) b))
      = B.map (Square.v f') (B.map (Square.v f) (g (B.map (Groupoid.inv (Square.u f))
        (B.map (Groupoid.inv (Square.u f')) b))))
    rw [Groupoid.inv_eq_inv, IsIso.inv_comp, ← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
    simp

/-- Transport in this reading. As in `logic.typed.paths` it is the element of
`(x, y, q) ↦ (B(x) → B(y))` which the rule J gives for `d(x) = id`: the only one with the value `id` at
`(x, x, id_x)`. Its value at `(x, y, q)` is `B(q)`. -/
theorem transport_eq {A : Type u} [Groupoid.{v} A] (B : A ⥤ Type w) :
    IsElement (onDiagonal (maps B)) (fun _ b => b) ∧
    ∀ c : ∀ t : Triple A, B.obj t.x → B.obj t.y,
      (IsElement (maps B) c ∧ ∀ x, c ⟨x, x, 𝟙 x⟩ = fun b => b) ↔ c = fun t b => B.map t.q b := by
  have hd : IsElement (onDiagonal (maps B)) (fun _ b => b) := by
    intro x y u; funext b
    exact map_back B u b
  have val : (fun t : Triple A => (maps B).map (toTriple t) (fun b => b)) =
      fun t b => B.map t.q b := by
    funext t b
    change B.map t.q (B.map (Groupoid.inv (𝟙 t.x)) b) = B.map t.q b
    rw [Groupoid.inv_eq_inv, IsIso.inv_id]; simp
  refine ⟨hd, fun c => ⟨fun h => ?_, ?_⟩⟩
  · rw [← val]; exact funext fun t => forced (maps B) _ c h.1 h.2 t
  · rintro rfl
    have := allowed (maps B) _ hd
    rw [val] at this
    exact ⟨this.1, fun x => by funext b; simp⟩

/-- The corners `(±1, ±1)` of a square with centre `(0, 0)` -/
abbrev Corner : Type := ℤˣ × ℤˣ

/-- The turn by a quarter: `(x, y) ↦ (-y, x)` -/
def quarter (p : Corner) : Corner := (-p.2, p.1)

/-- The group of the four turns; `k` stands for the turn by `k` quarters. -/
abbrev Turn : Type := Multiplicative (ZMod 4)

/-- The turn by `k` quarters: `k` times a quarter -/
def turn (k : Turn) : Corner → Corner := quarter^[(Multiplicative.toAdd k).val]

lemma turn_one : turn 1 = id := rfl
lemma turn_mul : ∀ (k l : Turn) (p : Corner), turn (k * l) p = turn k (turn l p) := by decide

/-- The family `B` with `B(*)` the set of the corners, on which each turn acts -/
def corners : Pt.{0, 0} Turn ⥤ Type where
  obj _ := Corner
  map k := TypeCat.ofHom (turn k)
  map_id _ := rfl
  map_comp k l := by
    apply ConcreteCategory.hom_ext; intro p; exact turn_mul l k p

/-- The example of `logic.typed.groupoids`: `* = *` has four elements, and different ones move the
corners differently. The rule J gives exactly one transport `c` in the family of the corners, and
along `k` it is the turn `k`. The turn `refl_*` moves no corner, and some turn moves one; in fact every
turn except `refl_*` moves all of them. -/
theorem square :
    Nat.card ((Pt.star : Pt.{0, 0} Turn) ⟶ .star) = 4 ∧ Function.Injective turn ∧
    (∃ c : ∀ t : Triple (Pt.{0, 0} Turn), corners.obj t.x → corners.obj t.y,
      (∀ c', (IsElement (maps corners) c' ∧ ∀ x, c' ⟨x, x, 𝟙 x⟩ = fun b => b) ↔ c' = c) ∧
        ∀ k : Turn, c ⟨.star, .star, k⟩ = turn k) ∧
    (∀ p : Corner, corners.map (𝟙 .star) p = p) ∧
    (∃ (k : (Pt.star : Pt.{0, 0} Turn) ⟶ .star) (p : Corner), corners.map k p ≠ p) ∧
    ∀ k : Turn, k ≠ 1 → ∀ p, turn k p ≠ p := by
  refine ⟨Nat.card_zmod 4, by decide,
    ⟨_, (transport_eq corners).2, fun _ => rfl⟩, fun _ => rfl, ?_, by decide⟩
  · exact ⟨Multiplicative.ofAdd (1 : ZMod 4), (1, 1),
      (by decide : turn (Multiplicative.ofAdd 1) (1, 1) ≠ (1, 1))⟩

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
