import Arche.Lessons.First.W3Natural.Equivalences
import Arche.Lessons.Category.FormalDuality
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
Relations and finite abelian groups form categories that are equivalent to their opposites.
In Lean `f ≫ g` is the prose `g ∘ f`. Mathlib's `RelCat.opFunctor` and `RelCat.opEquivalence`,
which are part (a), are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.Own

open CategoryTheory Opposite
open Arche.Lessons.First.W3Natural.Equivalences (Initial Terminal)

universe u v v' u'

/-! ### Step 1: relations -/

/-- The relation `{(b, a) : (a, b) ∈ R}`. -/
def turn {A B : RelCat.{u}} (R : A ⟶ B) : B ⟶ A := .ofRel {x | (x.2, x.1) ∈ R.rel}

@[simp] theorem mem_turn {A B : RelCat.{u}} (R : A ⟶ B) (b : B) (a : A) :
    (b, a) ∈ (turn R).rel ↔ (a, b) ∈ R.rel := Iff.rfl

/-- `(c, a)` is in `S` turned round and then `R` turned round, iff `(a, c)` is in `S ∘ R`. -/
theorem turn_comp {A B C : RelCat.{u}} (R : A ⟶ B) (S : B ⟶ C) :
    turn (R ≫ S) = turn S ≫ turn R := by
  ext ⟨c, a⟩
  constructor
  · rintro ⟨b, hR, hS⟩
    exact ⟨b, hS, hR⟩
  · rintro ⟨b, hS, hR⟩
    exact ⟨b, hR, hS⟩

/-- The equality relation stays as it is. -/
theorem turn_id (A : RelCat.{u}) : turn (𝟙 A) = 𝟙 A := by
  ext ⟨a, b⟩
  exact ⟨fun h => Eq.symm h, fun h => Eq.symm h⟩

/-- Doing it twice changes nothing. -/
theorem turn_turn {A B : RelCat.{u}} (R : A ⟶ B) : turn (turn R) = R := rfl

/-- Each set goes to itself, and each relation is turned round. -/
def turnFunctor : RelCat.{u} ⥤ RelCat.{u}ᵒᵖ where
  obj A := op A
  map R := (turn R).op
  map_id A := by rw [turn_id]; rfl
  map_comp R S := by rw [turn_comp]; rfl

/-- The same rule from the opposite category. -/
def turnBack : RelCat.{u}ᵒᵖ ⥤ RelCat.{u} where
  obj A := unop A
  map R := turn R.unop
  map_id _ := turn_id _
  map_comp _ _ := turn_comp _ _

/-! ### Step 2: finite abelian groups -/

/-- The category of finite abelian groups, a full subcategory of the abelian groups. -/
abbrev FinAb : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := CommGrpCat.{u}) fun G => Finite G

instance (G : FinAb.{u}) : Finite G.obj := G.property

/-- A finite abelian group as an object. -/
abbrev ob (G : Type u) [CommGroup G] [Finite G] : FinAb.{u} := ⟨CommGrpCat.of G, ‹Finite G›⟩

/-- A homomorphism as an arrow. -/
abbrev mor {G H : FinAb.{u}} (f : G.obj →* H.obj) : G ⟶ H :=
  ObjectProperty.homMk (CommGrpCat.ofHom f)

/-- The homomorphism of an arrow. -/
abbrev hom {G H : FinAb.{u}} (f : G ⟶ H) : G.obj →* H.obj := f.hom.hom

/-- The values of a character are roots of unity of the order `|G|`, so there are finitely many
characters. -/
instance finite_dual (G : Type u) [CommGroup G] [Finite G] : Finite (G →* ℂˣ) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have root (χ : G →* ℂˣ) (g : G) : χ g ∈ rootsOfUnity (Nat.card G) ℂ := by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  refine Finite.of_injective
    (fun (χ : G →* ℂˣ) (g : G) => (⟨χ g, root χ g⟩ : rootsOfUnity (Nat.card G) ℂ)) ?_
  intro χ ψ h
  ext g : 1
  exact congrArg Subtype.val (congrFun h g)

/-- `φ̂ : Ĥ → Ĝ` sends `ψ` to `ψ ∘ φ`. -/
def pull {G H : Type u} [CommGroup G] [CommGroup H] (φ : G →* H) : (H →* ℂˣ) →* (G →* ℂˣ) where
  toFun ψ := ψ.comp φ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The rule `G ↦ Ĝ`, `φ ↦ φ̂` is a functor on the opposite category. -/
def dual : FinAb.{u}ᵒᵖ ⥤ FinAb.{u} where
  obj G := ob (G.unop.obj →* ℂˣ)
  map φ := mor (pull (hom φ.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `φ ↦ φ̂` read into the opposite category. -/
def dualOp : FinAb.{u} ⥤ FinAb.{u}ᵒᵖ where
  obj G := op (dual.obj (op G))
  map φ := (dual.map φ.op).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The evaluation `g ↦ (χ ↦ χ(g))`. -/
def ev (G : Type u) [CommGroup G] : G →* ((G →* ℂˣ) →* ℂˣ) where
  toFun g :=
    { toFun := fun χ => χ g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_one' := by ext χ; simp
  map_mul' g h := by ext χ; simp

/-- `grp.abelian.double-dual`, cited: evaluation is an isomorphism. -/
theorem ev_bijective (G : Type u) [CommGroup G] [Finite G] : Function.Bijective (ev G) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have e : ⇑(ev G) = (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm := by
    funext g
    ext χ : 1
    exact (CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply G ℂ g χ).symm
  rw [e]
  exact (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm.bijective

/-- The evaluation as an isomorphism of the category. -/
noncomputable def evIso (G : FinAb.{u}) : G ≅ dual.obj (dualOp.obj G) where
  hom := mor (H := dual.obj (dualOp.obj G)) (ev G.obj)
  inv := mor (G := dual.obj (dualOp.obj G))
    (MulEquiv.ofBijective (ev G.obj) (ev_bijective G.obj)).symm.toMonoidHom
  hom_inv_id := by
    ext g
    exact (MulEquiv.ofBijective (ev G.obj) (ev_bijective G.obj)).symm_apply_apply g
  inv_hom_id := by
    ext g : 3
    exact (MulEquiv.ofBijective (ev G.obj) (ev_bijective G.obj)).apply_symm_apply g

/-- `ana.finfourier.bidual-natural`, for characters with values in `ℂˣ`: the evaluations fit every
homomorphism, since both ways send `g` to `ψ ↦ ψ(φ(g))`. -/
theorem ev_natural {G H : FinAb.{u}} (φ : G ⟶ H) :
    φ ≫ (evIso H).hom = (evIso G).hom ≫ dual.map (dualOp.map φ) := rfl

/-- The evaluations form a natural isomorphism from the identity to the double dual. -/
noncomputable def evNat : 𝟭 FinAb.{u} ≅ dualOp ⋙ dual :=
  NatIso.ofComponents evIso ev_natural

/-- The same family serves for the round trip in the opposite category. -/
noncomputable def evNatOp : 𝟭 FinAb.{u}ᵒᵖ ≅ dual ⋙ dualOp :=
  NatIso.ofComponents (fun G => (evIso G.unop).op.symm) fun {G H} φ => by
    change φ ≫ (evIso H.unop).inv.op = (evIso G.unop).inv.op ≫ dualOp.map (dual.map φ)
    apply Quiver.Hom.unop_inj
    change (evIso H.unop).inv ≫ φ.unop = dual.map (dualOp.map φ.unop) ≫ (evIso G.unop).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ev_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- Step 2. The dual is an equivalence. -/
noncomputable def dualEquivalence : FinAb.{u}ᵒᵖ ≌ FinAb.{u} :=
  CategoryTheory.Equivalence.mk dual dualOp evNatOp evNat.symm

theorem dual_isEquivalence : dual.{u}.IsEquivalence :=
  dualEquivalence.isEquivalence_functor

/-! ### Step 3: what follows from an equivalence -/

section Consequences

variable {C : Type u'} [Category.{v'} C] (D : Cᵒᵖ ⥤ C) [D.IsEquivalence]

/-- An arrow `f` is monic in `C` iff epic in `Cᵒᵖ`, iff `D(f)` is epic; and the same for epic. -/
theorem exchanges {A B : C} (f : A ⟶ B) :
    (Mono f ↔ Epi (D.map f.op)) ∧ (Epi f ↔ Mono (D.map f.op)) := by
  have notions := (Category.FormalDuality.notions f).1
  have keeps := (First.W3Natural.Equivalences.equivalence_keeps D f.op).2.1
  exact ⟨notions.1.trans keeps.2, notions.2.trans keeps.1⟩

/-- An initial `A` is terminal in `Cᵒᵖ`, so `D(A)` is terminal; and the other way round. -/
theorem initial_terminal (A : C) :
    (Initial A → Terminal (D.obj (op A))) ∧ (Terminal A → Initial (D.obj (op A))) := by
  have notions := (Category.FormalDuality.notions (𝟙 A)).2.2.2 A
  have keeps := (First.W3Natural.Equivalences.equivalence_keeps D (𝟙 (op A))).2.2
  exact ⟨fun h => keeps.2.1 (notions.1.1 h), fun h => keeps.1.1 (notions.2.1 h)⟩

end Consequences

/-- `cat.mirror.own.proof`. (a) Turning round is an isomorphism of categories from the sets with
relations to the opposite: it fixes the objects, `(b, a)` is in `R` turned round iff `(a, b) ∈ R`,
and both round trips are identity functors.
(b) The functor with `G ↦ (G →* ℂˣ)` and `φ ↦ (ψ ↦ ψ ∘ φ)` is an equivalence from the opposite of
the finite abelian groups to these groups, and there is one in the other direction with the same
values.
(c) An equivalence `D : Cᵒᵖ ⥤ C` exchanges monic and epic arrows, and `C` has an initial object
iff it has a terminal one. -/
theorem own :
    ((∀ A : RelCat.{u}, turnFunctor.obj A = op A) ∧
      (∀ (A B : RelCat.{u}) (R : A ⟶ B) (a : A) (b : B),
        (b, a) ∈ (turnFunctor.map R).unop.rel ↔ (a, b) ∈ R.rel) ∧
      turnFunctor.{u} ⋙ turnBack = 𝟭 _ ∧ turnBack.{u} ⋙ turnFunctor = 𝟭 _) ∧
    ((∀ G : FinAb.{v}, dual.obj (op G) = ob (G.obj →* ℂˣ)) ∧
      (∀ (G H : FinAb.{v}) (φ : G ⟶ H) (ψ : H.obj →* ℂˣ),
        (hom (dual.map φ.op) ψ : G.obj →* ℂˣ) = ψ.comp (hom φ)) ∧
      dual.{v}.IsEquivalence ∧ dualOp.{v}.IsEquivalence ∧
      ∀ (G H : FinAb.{v}) (φ : G ⟶ H), dualOp.map φ = (dual.map φ.op).op) ∧
    (∀ (C : Type u') [Category.{v'} C] (D : Cᵒᵖ ⥤ C) [D.IsEquivalence],
      (∀ (A B : C) (f : A ⟶ B),
        (Mono f ↔ Epi (D.map f.op)) ∧ (Epi f ↔ Mono (D.map f.op))) ∧
      ((∃ A : C, Initial A) ↔ ∃ A : C, Terminal A)) :=
  ⟨⟨fun _ => rfl, fun _ _ _ _ _ => Iff.rfl, rfl, rfl⟩,
    ⟨fun _ => rfl, fun _ _ _ _ => rfl, dual_isEquivalence,
      dualEquivalence.isEquivalence_inverse, fun _ _ _ => rfl⟩,
    fun _ _ D _ => ⟨fun _ _ f => exchanges D f,
      fun ⟨A, h⟩ => ⟨_, (initial_terminal D A).1 h⟩, fun ⟨A, h⟩ => ⟨_, (initial_terminal D A).2 h⟩⟩⟩

end Arche.Lessons.Next.N6Mirror.Own
