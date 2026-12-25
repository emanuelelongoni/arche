import Arche.Developments.ComputerMisses.Claim2
import Arche.Developments.ComputerMisses.Claim3
import Arche.Lessons.First.W3Natural.Equivalences
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Core
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.cat.adjunction.equivalence.what-a-computer-misses`. In a category of
Mathlib `f ≫ g` is the prose `g ∘ f`: first `f` and then `g`. A preordered set is read as a category by Mathlib's
instance, with one arrow `a ⟶ b` if `a ≤ b` and none otherwise. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ComputerMisses

open CategoryTheory Opposite
open Arche.Developments.ComputerMisses.Claim2
open Arche.Developments.ComputerMisses.Claim3 (upTo Kept card_upTo card_eq inclusion_isEquivalence)
open Arche.Lessons.First.W3Natural.Equivalences (Initial initial_iff)

universe u v u₁ v₁ u₂ v₂

/-! ### Which of them loses nothing? -/

/-- The test of the question: `F` matches the arrows `A → A'` one to one with the arrows `F(A) → F(A')`, and every
object of the second category is isomorphic to some `F(A)`. -/
def LosesNothing {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) : Prop :=
  (∀ A A' : C, Function.Bijective (fun f : A ⟶ A' => F.map f)) ∧ ∀ B : D, ∃ A : C, Nonempty (F.obj A ≅ B)

theorem losesNothing_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    LosesNothing F ↔ F.IsEquivalence := by
  constructor
  · rintro ⟨arrows, objects⟩
    exact { faithful := ⟨fun h => (arrows _ _).1 h⟩, full := ⟨fun g => (arrows _ _).2 g⟩, essSurj := ⟨objects⟩ }
  · intro _
    exact ⟨fun A A' => ⟨F.map_injective, F.map_surjective⟩, fun B => Functor.EssSurj.mem_essImage F B⟩

/-- The integers `≠ 0`. -/
structure NonZero where
  /-- The integer. -/
  val : ℤ
  /-- It is not `0`. -/
  ne : val ≠ 0

/-- The integers `≥ 1`. -/
@[ext]
structure Positive where
  /-- The integer. -/
  val : ℤ
  /-- It is at least `1`. -/
  pos : 1 ≤ val

/-- `a ≤ b` means here that `a` divides `b`. -/
instance : Preorder NonZero where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans

/-- `a ≤ b` means here that `a` divides `b`. -/
instance : Preorder Positive where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans

/-- `a ↦ |a|`. -/
def size (a : NonZero) : Positive := ⟨|a.val|, Int.one_le_abs a.ne⟩

theorem size_le (a b : NonZero) : size a ≤ size b ↔ a ≤ b := abs_dvd_abs a.val b.val

/-- The functor `a ↦ |a|`. -/
def sizeFunctor : NonZero ⥤ Positive := Monotone.functor (f := size) fun a b h => (size_le a b).mpr h

/-- A functor between ordered sets passes the test if `F(a) ≤ F(b)` only for `a ≤ b` and if everything is reached
up to isomorphism. -/
theorem order_test {P : Type u₁} {Q : Type u₂} [Preorder P] [Preorder Q] (F : P ⥤ Q)
    (back : ∀ a b : P, F.obj a ≤ F.obj b → a ≤ b) (objects : ∀ q : Q, ∃ p : P, Nonempty (F.obj p ≅ q)) :
    LosesNothing F :=
  ⟨fun a b => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun g => ⟨homOfLE (back a b (leOfHom g)), Subsingleton.elim _ _⟩⟩, objects⟩

/-- The rearrangements of three things, a group that is not commutative. -/
abbrev Six : GrpCat.{u} := GrpCat.of (ULift.{u} (Equiv.Perm (Fin 3)))

/-- A group that is not commutative is not isomorphic to a commutative one. -/
theorem commutative_of_iso {A : CommGrpCat.{u}} {G : GrpCat.{u}} (i : (forget₂ CommGrpCat.{u} GrpCat.{u}).obj A ≅ G)
    (x y : G) : x * y = y * x := by
  let e : A ≃* G := i.groupIsoToMulEquiv
  apply e.symm.injective
  rw [map_mul, map_mul, mul_comm]

/-- `three-properties`. First, the test of the question is the same as the existence of a functor back with natural
isomorphisms. Then the five functors: the second and the third are equivalences, the first, fourth and fifth are not.
`Kept.ι` is the inclusion of the sets `∅, {1}, {1, 2}, …`, and `Core.inclusion` is the inclusion of the finite sets
with their isomorphisms, which are the bijections. The fifth is stated for each category with one object and one arrow
and each functor from `0 < 1` to it. The last parts are the reasons of the explanation. -/
theorem three_properties :
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (F : C ⥤ D),
      LosesNothing F ↔ ∃ G : D ⥤ C, Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)) ∧
    ¬ LosesNothing (forget₂ CommGrpCat.{u} GrpCat.{u}) ∧
    LosesNothing Kept.{u}.ι ∧
    ((∀ a : NonZero, (sizeFunctor.obj a).val = |a.val|) ∧ LosesNothing sizeFunctor) ∧
    ((∀ (X Y : FintypeCat.{u}) (f : X ⟶ Y), IsIso f ↔ Function.Bijective f) ∧
      ¬ LosesNothing (Core.inclusion FintypeCat.{u})) ∧
    ((∀ (D : Type u₂) [Category.{v₂} D], OneObject D → OneArrowEach D →
      ∀ F : Fin 2 ⥤ D, ¬ LosesNothing F) ∧ OneObject E ∧ OneArrowEach E) ∧
    (∀ (A : CommGrpCat.{u}) (G : GrpCat.{u}), (∃ x y : G, x * y ≠ y * x) →
      ¬ Nonempty ((forget₂ CommGrpCat.{u} GrpCat.{u}).obj A ≅ G)) ∧
    (∀ a b : NonZero, a.val ∣ b.val ↔ |a.val| ∣ |b.val|) ∧
    IsEmpty ((1 : Fin 2) ⟶ 0) := by
  have groups (A : CommGrpCat.{u}) (G : GrpCat.{u}) (h : ∃ x y : G, x * y ≠ y * x) :
      ¬ Nonempty ((forget₂ CommGrpCat.{u} GrpCat.{u}).obj A ≅ G) := fun ⟨i⟩ => by
    obtain ⟨x, y, ne⟩ := h
    exact ne (commutative_of_iso i x y)
  have bij (X Y : FintypeCat.{u}) (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f := by
    constructor
    · intro _
      exact (FintypeCat.equivEquivIso.symm (asIso f)).bijective
    · intro h
      exact (FintypeCat.equivEquivIso (Equiv.ofBijective f h)).isIso_hom
  have none : IsEmpty ((1 : Fin 2) ⟶ 0) := ⟨fun f => absurd (leOfHom f) (by decide)⟩
  refine ⟨fun C _ D _ F => ?_, fun h => ?_, (losesNothing_iff _).mpr inclusion_isEquivalence,
    ⟨fun _ => rfl, ?_⟩, ⟨bij, fun h => ?_⟩, ⟨fun D _ hD oneD F h => ?_, one_E, points_one _⟩, groups,
    fun a b => (abs_dvd_abs a.val b.val).symm, none⟩
  · rw [losesNothing_iff]
    constructor
    · intro _
      exact ⟨F.inv, ⟨F.asEquivalence.unitIso.symm⟩, ⟨F.asEquivalence.counitIso⟩⟩
    · rintro ⟨G, ⟨i⟩, ⟨j⟩⟩
      exact (CategoryTheory.Equivalence.mk F G i.symm j).isEquivalence_functor
  · obtain ⟨A, i⟩ := h.2 Six
    refine groups A Six ⟨⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩, fun e => ?_⟩ i
    exact absurd (congrArg ULift.down e) (by decide)
  · refine order_test _ (fun a b => (size_le a b).mp) fun b => ?_
    have hb := b.pos
    refine ⟨⟨b.val, by omega⟩, ⟨eqToIso ?_⟩⟩
    exact Positive.ext (abs_of_pos (Int.lt_of_lt_of_le Int.zero_lt_one hb))
  · let B : FintypeCat.{u} := FintypeCat.of (ULift.{u} Bool)
    let f : B ⟶ B := FintypeCat.homMk fun _ => ⟨false⟩
    obtain ⟨g, hg⟩ := (h.1 ⟨B⟩ ⟨B⟩).2 f
    have iso : IsIso f := by
      rw [← hg]
      exact g.iso.isIso_hom
    have e : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := ((bij B B f).mp iso).1 rfl
    exact Bool.noConfusion (congrArg ULift.down e)
  · obtain ⟨f, -⟩ := oneD (F.obj 1) (F.obj 0)
    obtain ⟨g, -⟩ := (h.1 1 0).2 f
    exact none.false g

/-! ### How many are left? -/

/-- From each class of isomorphic objects exactly one object is kept: each object is isomorphic to exactly one of the
objects in `S`. -/
def OneOfEach {C : Type u₁} [Category.{v₁} C] (S : Set C) : Prop := ∀ X : C, ∃! Y : C, Y ∈ S ∧ Nonempty (X ≅ Y)

/-- One can keep one object of each kind, and however one does it, `n` objects are left. -/
def Left (C : Type u₁) [Category.{v₁} C] (n : ℕ) : Prop :=
  (∃ S : Set C, OneOfEach S) ∧ ∀ S : Set C, OneOfEach S → Nat.card S = n

/-- Give each object a label, so that each label occurs, and two objects have the same label exactly if they are
isomorphic. Then as many objects are left as there are labels. -/
theorem left_of_label {C : Type u₁} [Category.{v₁} C] {L : Type*} (label : C → L) (all : Function.Surjective label)
    (same : ∀ X Y : C, label X = label Y ↔ Nonempty (X ≅ Y)) : Left C (Nat.card L) := by
  constructor
  · refine ⟨Set.range (Function.surjInv all), fun X => ⟨Function.surjInv all (label X), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
    · exact (same _ _).mp (Function.surjInv_eq all _).symm
    · rintro _ ⟨⟨l, rfl⟩, i⟩
      rw [(same _ _).mpr i, Function.surjInv_eq all l]
  · intro S hS
    refine Nat.card_congr (Equiv.ofBijective (fun X : S => label X.1) ⟨fun X Y h => ?_, fun l => ?_⟩)
    · exact Subtype.ext ((hS X.1).unique ⟨X.2, ⟨Iso.refl _⟩⟩ ⟨Y.2, (same _ _).mp h⟩)
    · obtain ⟨X, rfl⟩ := all l
      obtain ⟨Y, ⟨hY, i⟩, -⟩ := hS X
      exact ⟨⟨Y, hY⟩, ((same _ _).mpr i).symm⟩

/-- The sets with at most three elements. -/
def AtMostThree : ObjectProperty (Type u) := fun X => Finite X ∧ Nat.card X ≤ 3

/-- The groups with four elements. -/
def FourElements : ObjectProperty GrpCat.{u} := fun G => Nat.card G = 4

/-- The integers `-3, -2, -1, 1, 2, 3`. -/
structure SixNumbers where
  /-- The integer. -/
  val : ℤ
  /-- It is one of the six. -/
  mem : val ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ)

/-- `a ≤ b` means here that `a` divides `b`. -/
instance : Preorder SixNumbers where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans

/-- Isomorphic in an ordered set means: `a ≤ b` and `b ≤ a`. -/
theorem order_iso {P : Type u} [Preorder P] (a b : P) : Nonempty (a ≅ b) ↔ a ≤ b ∧ b ≤ a :=
  ⟨fun ⟨i⟩ => ⟨leOfHom i.hom, leOfHom i.inv⟩, fun h =>
    ⟨⟨homOfLE h.1, homOfLE h.2, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

theorem six_iso (a b : SixNumbers) : Nonempty (a ≅ b) ↔ a.val = b.val ∨ a.val = -b.val := by
  rw [order_iso, ← Int.natAbs_eq_natAbs_iff]
  exact ⟨fun h => Int.natAbs_eq_of_dvd_dvd h.1 h.2,
    fun h => ⟨Int.natAbs_dvd_natAbs.mp h.dvd, Int.natAbs_dvd_natAbs.mp h.symm.dvd⟩⟩

theorem sets_iso (X Y : AtMostThree.{u}.FullSubcategory) :
    Nonempty (X ≅ Y) ↔ Nat.card X.obj = Nat.card Y.obj := by
  constructor
  · rintro ⟨i⟩
    exact Nat.card_congr (AtMostThree.ι.mapIso i).toEquiv
  · intro h
    have := X.property.1
    have := Y.property.1
    exact (Finite.card_eq.mp h).map fun e => ObjectProperty.isoMk _ e.toIso

/-- A group with four elements that is not cyclic has `x² = 1` for all `x`. -/
theorem klein {G : Type u} [Group G] (h : Nat.card G = 4) (no : ¬ IsCyclic G) : IsKleinFour G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have square (x : G) : x ^ 2 = 1 := by
    have d : orderOf x ∣ 2 ^ 2 := by simpa [h] using orderOf_dvd_natCard x
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    have : k ≠ 2 := by
      rintro rfl
      exact no (isCyclic_of_orderOf_eq_card x (by omega))
    exact orderOf_dvd_iff_pow_eq_one.mp (e ▸ pow_dvd_pow 2 (show k ≤ 1 by omega))
  refine ⟨h, ((Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one square)).resolve_left ?_⟩
  intro one
  have := Monoid.exp_eq_one_iff.mp one
  have := Nat.card_of_subsingleton (1 : G)
  omega

/-- `ℤ/4`, written as multiplication. -/
abbrev Four : Type := Multiplicative (ZMod 4)

/-- `ℤ/2 × ℤ/2`, written as multiplication. -/
abbrev TwoTwo : Type := Multiplicative (ZMod 2 × ZMod 2)

theorem four_kinds (G : Type u) [Group G] (h : Nat.card G = 4) :
    (IsCyclic G ∧ Nonempty (G ≃* Four)) ∨ (¬ IsCyclic G ∧ Nonempty (G ≃* TwoTwo)) := by
  by_cases c : IsCyclic G
  · exact .inl ⟨c, ⟨mulEquivOfCyclicCardEq (by simp [h])⟩⟩
  · have := klein h c
    exact .inr ⟨c, IsKleinFour.nonempty_mulEquiv⟩

theorem not_both (G : Type u) [Group G] : ¬ (Nonempty (G ≃* Four) ∧ Nonempty (G ≃* TwoTwo)) := by
  rintro ⟨⟨e⟩, ⟨f⟩⟩
  have : IsCyclic TwoTwo := isCyclic_of_surjective (e.symm.trans f) (e.symm.trans f).surjective
  exact IsKleinFour.not_isCyclic this

theorem groups_iso (G H : FourElements.{u}.FullSubcategory) :
    Nonempty (G ≅ H) ↔ (IsCyclic G.obj ↔ IsCyclic H.obj) := by
  constructor
  · rintro ⟨i⟩
    exact (FourElements.ι.mapIso i).groupIsoToMulEquiv.isCyclic
  · intro same
    have e : Nonempty (G.obj ≃* H.obj) := by
      rcases four_kinds G.obj G.property with ⟨c, ⟨e⟩⟩ | ⟨c, ⟨e⟩⟩ <;>
        rcases four_kinds H.obj H.property with ⟨d, ⟨f⟩⟩ | ⟨d, ⟨f⟩⟩
      · exact ⟨e.trans f.symm⟩
      · exact absurd (same.mp c) d
      · exact absurd (same.mpr d) c
      · exact ⟨e.trans f.symm⟩
    exact e.map fun e => ObjectProperty.isoMk _ e.toGrpIso

/-- `one-of-each-kind`: the four numbers are `4`, `2`, `3` and `1`, whichever objects are kept. The first two are
counted in the full subcategories of the category of sets and of the category of groups, in any universe. The last is
stated for each category with `100` objects and exactly one arrow from each object to each object, and there is one.
The other parts are what the explanation says. -/
theorem one_of_each_kind :
    Left AtMostThree.{u}.FullSubcategory 4 ∧
    Left FourElements.{u}.FullSubcategory 2 ∧
    Left SixNumbers 3 ∧
    (∀ (C : Type u₁) [Category.{v₁} C], Nat.card C = 100 → OneArrowEach C →
      Left C 1 ∧ ∀ X Y : C, Nonempty (X ≅ Y)) ∧
    (Nat.card (Points (Fin 100)) = 100 ∧ OneArrowEach (Points (Fin 100))) ∧
    (∀ X Y : AtMostThree.{u}.FullSubcategory, Nonempty (X ≅ Y) ↔ Nat.card X.obj = Nat.card Y.obj) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 4 →
      (Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
      ¬ (Nonempty (G ≃* Multiplicative (ZMod 4)) ∧ Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)))) ∧
    ∀ a b : SixNumbers, Nonempty (a ≅ b) ↔ a.val = b.val ∨ a.val = -b.val := by
  refine ⟨?_, ?_, ?_, fun C _ hC one => ⟨?_, one.iso⟩, ⟨?_, points_one _⟩, sets_iso, fun G _ h => ⟨?_, not_both G⟩,
    six_iso⟩
  · have count := left_of_label (C := AtMostThree.{u}.FullSubcategory) (L := Fin 4)
      (fun X => ⟨Nat.card X.obj, Nat.lt_succ_of_le X.property.2⟩) (fun k => ?_) (fun X Y => ?_)
    · rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at count
    · have hk : Nat.card (ULift.{u} (Fin k)) = k := by simp
      exact ⟨⟨ULift.{u} (Fin k), inferInstance, by rw [hk]; omega⟩, Fin.ext hk⟩
    · rw [sets_iso, Fin.mk.injEq]
  · have count := left_of_label (C := FourElements.{u}.FullSubcategory) (L := Prop)
      (fun G => IsCyclic G.obj) (fun p => ?_) (fun G H => by rw [groups_iso, eq_iff_iff])
    · rwa [Nat.card_eq_fintype_card, Fintype.card_prop] at count
    · by_cases hp : p
      · refine ⟨⟨GrpCat.of (ULift.{u} Four), ?_⟩, eq_true ?_ |>.trans (eq_true hp).symm⟩
        · change Nat.card (ULift.{u} Four) = 4
          simp
        · exact MulEquiv.ulift.isCyclic.mpr inferInstance
      · refine ⟨⟨GrpCat.of (ULift.{u} TwoTwo), ?_⟩, eq_false ?_ |>.trans (eq_false hp).symm⟩
        · change Nat.card (ULift.{u} TwoTwo) = 4
          simp
        · exact fun c => IsKleinFour.not_isCyclic (MulEquiv.ulift.isCyclic.mp c)
  · have sizes : ∀ z ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ), z.natAbs ∈ ({1, 2, 3} : Finset ℕ) := by decide
    have back : ∀ k ∈ ({1, 2, 3} : Finset ℕ), (k : ℤ) ∈ ({-3, -2, -1, 1, 2, 3} : Finset ℤ) := by decide
    have count := left_of_label (C := SixNumbers) (L := ({1, 2, 3} : Finset ℕ))
      (fun a => ⟨a.val.natAbs, sizes _ a.mem⟩) (fun k => ⟨⟨(k.1 : ℤ), back _ k.2⟩, Subtype.ext (Int.natAbs_natCast _)⟩)
      (fun a b => by rw [six_iso, Subtype.mk.injEq, Int.natAbs_eq_natAbs_iff])
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at count
  · have : Nonempty C := (Nat.card_pos_iff.mp (by omega)).1
    have count := left_of_label (C := C) (L := Unit) (fun _ => ()) (fun _ => ⟨Classical.arbitrary C, rfl⟩)
      (fun _ _ => ⟨fun _ => one.iso _ _, fun _ => rfl⟩)
    rwa [Nat.card_unique] at count
  · rw [Nat.card_congr (show Points (Fin 100) ≃ Fin 100 from ⟨Points.val, Points.mk, fun _ => rfl, fun _ => rfl⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · exact (four_kinds G h).imp And.right And.right

/-! ### Which sentences are carried over? -/

/-- There are functors in both directions, and both ways there and back are naturally isomorphic to doing nothing. -/
def Equivalent (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] : Prop :=
  ∃ (F : C ⥤ D) (G : D ⥤ C), Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

section Sentences

variable (C : Type u₁) [Category.{v₁} C]

/-- Every arrow is an isomorphism. -/
def AllIso : Prop := ∀ (X Y : C) (f : X ⟶ Y), IsIso f

/-- There is an object with exactly three arrows to itself. -/
def ThreeLoops : Prop := ∃ X : C, Nat.card (X ⟶ X) = 3

/-- Any two objects have a product: an object `P` with arrows `p : P → A` and `q : P → B`, so that for all arrows
`f : X → A` and `g : X → B` there is exactly one `h : X → P` with `p ∘ h = f` and `q ∘ h = g`. -/
def Products : Prop := ∀ A B : C, ∃ (P : C) (p : P ⟶ A) (q : P ⟶ B),
  ∀ (X : C) (f : X ⟶ A) (g : X ⟶ B), ∃! h : X ⟶ P, h ≫ p = f ∧ h ≫ q = g

/-- There are two different objects that are isomorphic. -/
def TwoCopies : Prop := ∃ X Y : C, X ≠ Y ∧ Nonempty (X ≅ Y)

end Sentences

section Carried

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

theorem allIso_carried (F : D ⥤ C) [F.IsEquivalence] (h : AllIso C) : AllIso D := fun _ _ f =>
  have := h _ _ (F.map f)
  isIso_of_reflects_iso f F

theorem threeLoops_carried (F : C ⥤ D) [F.IsEquivalence] : ThreeLoops C → ThreeLoops D := by
  rintro ⟨X, h⟩
  refine ⟨F.obj X, ?_⟩
  rw [← h]
  exact (Nat.card_congr (Equiv.ofBijective _ (((losesNothing_iff F).mpr inferInstance).1 X X))).symm

theorem products_carried (F : D ⥤ C) [F.IsEquivalence] (h : Products C) : Products D := by
  intro A B
  obtain ⟨P, p, q, only⟩ := h (F.obj A) (F.obj B)
  obtain ⟨P', ⟨i⟩⟩ := Functor.EssSurj.mem_essImage F P
  obtain ⟨p', hp⟩ := F.map_surjective (i.hom ≫ p)
  obtain ⟨q', hq⟩ := F.map_surjective (i.hom ≫ q)
  refine ⟨P', p', q', fun X f g => ?_⟩
  obtain ⟨k, ⟨hf, hg⟩, unique⟩ := only (F.obj X) (F.map f) (F.map g)
  obtain ⟨k', hk⟩ := F.map_surjective (k ≫ i.inv)
  refine ⟨k', ⟨F.map_injective ?_, F.map_injective ?_⟩, ?_⟩
  · rw [F.map_comp, hk, hp, Category.assoc, i.inv_hom_id_assoc, hf]
  · rw [F.map_comp, hk, hq, Category.assoc, i.inv_hom_id_assoc, hg]
  · rintro l ⟨lf, lg⟩
    apply F.map_injective
    rw [hk, ← unique (F.map l ≫ i.hom) ⟨?_, ?_⟩, Category.assoc, i.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, ← hp, ← F.map_comp, lf]
    · rw [Category.assoc, ← hq, ← F.map_comp, lg]

end Carried

/-- `sentences-carried-over`. If `C` and `D` are equivalent, the first, third and fourth sentence are true in `D` when
they are true in `C`. The categories `I`, with two objects, and `E`, with one object, both with exactly one arrow from
each object to each object, are equivalent. "There is exactly one object" is true in `E` and false in `I`, and "there
are two different objects that are isomorphic" is true in `I` and false in `E`. -/
theorem sentences_carried_over :
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D], Equivalent C D →
      (AllIso C → AllIso D) ∧ (ThreeLoops C → ThreeLoops D) ∧ (Products C → Products D)) ∧
    (TwoObjects I ∧ OneArrowEach I ∧ OneObject E ∧ OneArrowEach E) ∧
    (Equivalent E I ∧ OneObject E ∧ ¬ OneObject I) ∧
    (Equivalent I E ∧ TwoCopies I ∧ ¬ TwoCopies E) := by
  obtain ⟨X, Y, ne, -⟩ := two_I
  obtain ⟨Z, only⟩ := one_E
  obtain ⟨e⟩ : Nonempty (I ≌ E) := equivalent (points_one _) (points_one _) X Z
  refine ⟨?_, ⟨two_I, points_one _, one_E, points_one _⟩, ⟨?_, one_E, ?_⟩, ?_, ?_, ?_⟩
  · rintro C _ D _ ⟨F, G, ⟨i⟩, ⟨j⟩⟩
    have : F.IsEquivalence := (CategoryTheory.Equivalence.mk F G i.symm j).isEquivalence_functor
    have : G.IsEquivalence := (CategoryTheory.Equivalence.mk G F j.symm i).isEquivalence_functor
    exact ⟨allIso_carried G, threeLoops_carried F, products_carried G⟩
  · exact ⟨e.inverse, e.functor, ⟨e.counitIso⟩, ⟨e.unitIso.symm⟩⟩
  · rintro ⟨W, all⟩
    exact ne ((all X).trans (all Y).symm)
  · exact ⟨e.functor, e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩
  · exact ⟨X, Y, ne, (points_one _).iso X Y⟩
  · rintro ⟨A, B, h, -⟩
    exact h ((only A).trans (only B).symm)

/-! ### Does it look the same in the mirror? -/

/-- If `σ` turns the order round and `σ(σ(a)) = a`, then `a ↦ σ(a)` is a functor to the mirror image. -/
def turnRound {P : Type u} [Preorder P] (σ : P → P) (h : ∀ a b, a ≤ b → σ b ≤ σ a) : P ⥤ Pᵒᵖ where
  obj a := op (σ a)
  map f := (homOfLE (h _ _ (leOfHom f))).op

/-- It is an equivalence. -/
theorem turnRound_isEquivalence {P : Type u} [Preorder P] (σ : P → P) (h : ∀ a b, a ≤ b → σ b ≤ σ a)
    (twice : ∀ a, σ (σ a) = a) : (turnRound σ h).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {a b} g => ⟨homOfLE (by
    have back : σ (σ a) ≤ σ (σ b) := h _ _ (leOfHom g.unop)
    rwa [twice, twice] at back), Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun b => ⟨σ b.unop, ⟨eqToIso (congrArg op (twice b.unop))⟩⟩⟩

/-- An order with a map as above is equivalent to its mirror image, by a functor that is this map on the objects. -/
theorem order_mirror {P : Type u} [Preorder P] (σ : P → P) (h : ∀ a b, a ≤ b → σ b ≤ σ a) (twice : ∀ a, σ (σ a) = a) :
    ∃ F : P ⥤ Pᵒᵖ, F.IsEquivalence ∧ ∀ a, F.obj a = op (σ a) :=
  ⟨turnRound σ h, turnRound_isEquivalence σ h twice, fun _ => rfl⟩

/-- The functor `g ↦ g⁻¹` from a group to its mirror image. -/
def inversion (G : Type u) [Group G] : SingleObj G ⥤ (SingleObj G)ᵒᵖ where
  obj X := op X
  map g := Quiver.Hom.op (g⁻¹ : G)
  map_id _ := congrArg Quiver.Hom.op (inv_one (G := G))
  map_comp g h := congrArg Quiver.Hom.op (mul_inv_rev (h : G) (g : G))

theorem inversion_isEquivalence (G : Type u) [Group G] : (inversion G).IsEquivalence where
  faithful := ⟨fun h => inv_injective (G := G) (congrArg Quiver.Hom.unop h)⟩
  full := ⟨fun g => ⟨(g.unop⁻¹ : G), congrArg Quiver.Hom.op (inv_inv (g.unop : G))⟩⟩
  essSurj := ⟨fun X => ⟨X.unop, ⟨Iso.refl X⟩⟩⟩

/-- An initial object of an order is a least element. -/
theorem initial_order {P : Type u} [Preorder P] (a : P) : Initial a ↔ ∀ b, a ≤ b :=
  ⟨fun h b => leOfHom (h b).choose, fun h b => ⟨homOfLE (h b), fun _ => Subsingleton.elim _ _⟩⟩

/-- An initial object of the mirror image is a greatest element. -/
theorem initial_mirror {P : Type u} [Preorder P] (a : P) : Initial (op a) ↔ ∀ b, b ≤ a :=
  ⟨fun h b => leOfHom (h (op b)).choose.unop,
    fun h b => ⟨(homOfLE (h b.unop)).op, fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩⟩

/-- `own-mirror-image`. `Cᵒᵖ` is the category `C` with all arrows turned round. The integers, the subsets of
`{1, 2, 3}`, every group as a category with one object, and the numbers `0, 1, …, 9` are equivalent to their mirror
images, by the maps of the explanation. The numbers `0, 1, 2, …` are not: `0` is initial, and an initial object of the
mirror image would be a greatest number. -/
theorem own_mirror_image :
    (Nonempty (ℤ ≌ ℤᵒᵖ) ∧ ∃ F : ℤ ⥤ ℤᵒᵖ, F.IsEquivalence ∧ ∀ a, F.obj a = op (-a)) ∧
    ¬ Nonempty (ℕ ≌ ℕᵒᵖ) ∧
    (Nonempty (Set ({1, 2, 3} : Set ℕ) ≌ (Set ({1, 2, 3} : Set ℕ))ᵒᵖ) ∧
      ∃ F : Set ({1, 2, 3} : Set ℕ) ⥤ (Set ({1, 2, 3} : Set ℕ))ᵒᵖ, F.IsEquivalence ∧ ∀ A, F.obj A = op Aᶜ) ∧
    (∀ (G : Type u) [Group G], Nonempty (SingleObj G ≌ (SingleObj G)ᵒᵖ) ∧ (inversion G).IsEquivalence ∧
      ∀ g : G, ((inversion G).map (X := SingleObj.star G) (Y := SingleObj.star G) g).unop = g⁻¹) ∧
    (Nonempty (Fin 10 ≌ (Fin 10)ᵒᵖ) ∧
      ∃ F : Fin 10 ⥤ (Fin 10)ᵒᵖ, F.IsEquivalence ∧ ∀ a, ((F.obj a).unop : ℕ) = 9 - a) ∧
    (∀ a : ℕ, Initial a ↔ a = 0) ∧ (∀ a : ℕ, Initial (op a) ↔ ∀ b, b ≤ a) ∧ ∀ a : ℕ, ¬ Initial (op a) := by
  have least (a : ℕ) : Initial a ↔ a = 0 :=
    (initial_order a).trans ⟨fun h => Nat.le_zero.mp (h 0), fun h b => h ▸ Nat.zero_le b⟩
  have no_greatest (a : ℕ) : ¬ Initial (op a) := fun h =>
    absurd ((initial_mirror a).mp h (a + 1)) (Nat.not_succ_le_self a)
  have integers := order_mirror (P := ℤ) (fun a => -a) (fun _ _ => neg_le_neg) neg_neg
  have subsets := order_mirror (P := Set ({1, 2, 3} : Set ℕ)) (fun A => Aᶜ)
    (fun _ _ => Set.compl_subset_compl.mpr) compl_compl
  have ten := order_mirror (P := Fin 10) Fin.rev (fun _ _ => Fin.rev_le_rev.mpr) Fin.rev_rev
  refine ⟨⟨?_, integers⟩, ?_, ⟨?_, subsets⟩, fun G _ => ⟨?_, inversion_isEquivalence G, fun _ => rfl⟩, ⟨?_, ?_⟩,
    least, initial_mirror, no_greatest⟩
  · obtain ⟨F, _, -⟩ := integers
    exact ⟨F.asEquivalence⟩
  · rintro ⟨e⟩
    exact no_greatest (e.functor.obj 0).unop ((initial_iff e.functor 0).mp ((least 0).mpr rfl))
  · obtain ⟨F, _, -⟩ := subsets
    exact ⟨F.asEquivalence⟩
  · have := inversion_isEquivalence G
    exact ⟨(inversion G).asEquivalence⟩
  · obtain ⟨F, _, -⟩ := ten
    exact ⟨F.asEquivalence⟩
  · obtain ⟨F, e, values⟩ := ten
    refine ⟨F, e, fun a => ?_⟩
    rw [values a, unop_op, Fin.val_rev]
    omega

end Arche.Drills.Items.ComputerMisses
