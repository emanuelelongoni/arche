import Arche.Developments.ThroughAndBack.Claim5
import Arche.Developments.ThroughAndBack.Claim7
import Arche.Developments.ThroughAndBack.Claim9
import Arche.Lessons.First.W3Natural.WhichFunctors
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.cat.natural.preserves.through-and-back`. In a category of
Mathlib `f ≫ g` is the prose `g ∘ f`: first `f` and then `g`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ThroughAndBack

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

/-! ### Are both laws kept? -/

/-- The identity goes to the identity, for a rule that sends the set `X` to `T X`. -/
def KeepsIdentity (T : Type u → Type u) (map : ∀ {X Y : Type u}, (X → Y) → T X → T Y) : Prop :=
  ∀ X : Type u, map (id : X → X) = id

/-- `g ∘ f` always goes to the composite of the two results. -/
def KeepsComposites (T : Type u → Type u) (map : ∀ {X Y : Type u}, (X → Y) → T X → T Y) : Prop :=
  ∀ (X Y Z : Type u) (f : X → Y) (g : Y → Z), map (g ∘ f) = map g ∘ map f

/-- `both-laws`: the pairs entry by entry, the images of subsets, and the set with one new point keep both
laws. The pairs with exchanged entries and the complements of the images do not keep the identity, and do
not keep all composites either. Their identities become `(x, y) ↦ (y, x)` and `A ↦ Aᶜ`. -/
theorem both_laws :
    (KeepsIdentity.{u} (fun X => X × X) (fun f p => (f p.1, f p.2)) ∧
      KeepsComposites.{u} (fun X => X × X) (fun f p => (f p.1, f p.2))) ∧
    (KeepsIdentity.{u} Set (fun f A => f '' A) ∧ KeepsComposites.{u} Set (fun f A => f '' A)) ∧
    ((KeepsIdentity.{u} Option (fun f => Option.map f) ∧ KeepsComposites.{u} Option (fun f => Option.map f)) ∧
      ∀ (X Y : Type u) (f : X → Y), Option.map f none = none ∧ ∀ x, Option.map f (some x) = some (f x)) ∧
    (¬ KeepsIdentity.{u} (fun X => X × X) (fun f p => (f p.2, f p.1)) ∧
      ¬ KeepsComposites.{u} (fun X => X × X) (fun f p => (f p.2, f p.1))) ∧
    (¬ KeepsIdentity.{u} Set (fun f A => (f '' A)ᶜ) ∧ ¬ KeepsComposites.{u} Set (fun f A => (f '' A)ᶜ)) ∧
    ∀ X : Type u, (∀ p : X × X, ((id p.2, id p.1) : X × X) = (p.2, p.1)) ∧
      ∀ A : Set X, (id '' A)ᶜ = {x | x ∉ A} := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩,
    ⟨fun X => funext Set.image_id, fun _ _ _ f g => funext (Set.image_comp g f)⟩,
    ⟨⟨fun _ => Option.map_id, fun _ _ _ f g => (Option.map_comp_map f g).symm⟩,
      fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun X => ⟨fun _ => rfl, fun A => by rw [Set.image_id]; rfl⟩⟩
  · have e := congrArg (fun p => p.1.down) (congrFun (h (ULift.{u} Bool)) (⟨true⟩, ⟨false⟩))
    exact Bool.noConfusion e
  · have e := congrArg (fun p => p.1.down)
      (congrFun (h (ULift.{u} Bool) (ULift.{u} Bool) (ULift.{u} Bool) id id) (⟨true⟩, ⟨false⟩))
    exact Bool.noConfusion e
  · have e := congrFun (h PUnit) ∅
    simp only [Set.image_empty, Set.compl_empty, id_eq] at e
    exact Set.empty_ne_univ e.symm
  · have e := congrFun (h PUnit PUnit PUnit id id) ∅
    simp only [Set.image_empty, Set.compl_empty, Function.comp_apply, Set.image_id, Set.compl_univ] at e
    exact Set.empty_ne_univ e.symm

/-! ### How many functors are there? -/

/-- The homomorphisms from `ℤ/n` to `N` correspond to the elements `y` with `y ^ n = 1`, the image of `1`. -/
def fromCyclic (n : ℕ) [NeZero n] (N : Type*) [Monoid N] :
    (Multiplicative (ZMod n) →* N) ≃ {y : N // y ^ n = 1} where
  toFun f := ⟨f (Multiplicative.ofAdd 1), by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]⟩
  invFun y :=
    { toFun := fun k : Multiplicative (ZMod n) => y.1 ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ y.2] }
  left_inv f := by
    refine MonoidHom.ext fun k => ?_
    change f (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd k).val = f k
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  right_inv y := Subtype.ext (by
    change y.1 ^ (1 : ZMod n).val = y.1
    rcases eq_or_ne n 1 with rfl | h
    · have h1 : y.1 = 1 := by simpa using y.2
      rw [h1, one_pow]
    · have : Fact (1 < n) := ⟨by have := NeZero.ne n; omega⟩
      rw [ZMod.val_one, pow_one])

/-- The functors from an ordered set to an ordered set are the maps that keep the order. -/
def orderFunctors (P Q : Type*) [Preorder P] [Preorder Q] : (P ⥤ Q) ≃ (P →o Q) where
  toFun F := ⟨F.obj, F.monotone⟩
  invFun f := f.monotone.functor
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functors from a group to the sets that send the one object to `X` are the homomorphisms to the maps
from `X` to itself. -/
def functorsOn (G : Type) [Group G] (X : Type) :
    {F : SingleObj G ⥤ Type // F.obj (SingleObj.star G) = X} ≃ (G →* (Function.End X)) where
  toFun F :=
    { toFun := fun g x => cast F.2 (F.1.map (X := SingleObj.star G) (Y := SingleObj.star G) g (cast F.2.symm x))
      map_one' := by
        obtain ⟨F, rfl⟩ := F
        funext x
        exact ConcreteCategory.congr_hom (F.map_id (SingleObj.star G)) x
      map_mul' := by
        obtain ⟨F, rfl⟩ := F
        intro g h
        funext x
        exact ConcreteCategory.congr_hom
          (F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g) x }
  invFun f := ⟨
    { obj := fun _ => X
      map := fun g => TypeCat.ofHom (f g)
      map_id := fun _ => congrArg TypeCat.ofHom (map_one f)
      map_comp := fun g h => congrArg TypeCat.ofHom (map_mul f h g) }, rfl⟩
  left_inv F := by
    obtain ⟨F, rfl⟩ := F
    rfl
  right_inv _ := rfl

/-- A functor from `0 < 1` to a category with one object is the choice of one arrow. -/
def arrowFunctors (M : Type) [Monoid M] : (Fin 2 ⥤ SingleObj M) ≃ M where
  toFun F := F.map (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
  invFun m :=
    { obj := fun _ => SingleObj.star M
      map := fun {a b} _ => (if a = b then 1 else m : M)
      map_id := fun a => ite_eq_left rfl
      map_comp := fun {a b c} f g => by
        have f := leOfHom f
        have g := leOfHom g
        change (if a = c then 1 else m : M) = (if b = c then 1 else m) * (if a = b then 1 else m)
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all }
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have h := leOfHom f
    fin_cases a <;> fin_cases b
    · exact (F.map_id 0).symm
    · rfl
    · exact absurd h (by decide)
    · exact (F.map_id 1).symm
  right_inv _ := rfl

/-- `count-functors`: the four numbers are `6`, `2`, `4` and `5`. `Fin n` is the ordered set
`0 < 1 < … < n - 1`, `SingleObj` makes a category with one object from a group, and `Fin 3` stands for the
set with the three elements `1`, `2`, `3`. The other parts are what the explanation says: the six pairs of
values; the images of `1` in `ℤ/4`, which are `0` and `2`; the maps `t` with `t ∘ t = 1`, which are the
identity and the three exchanges; and any of the five elements for the arrow `0 → 1`. -/
theorem count_functors :
    Nat.card (Fin 2 ⥤ Fin 3) = 6 ∧
    Nat.card (SingleObj (Multiplicative (ZMod 6)) ⥤ SingleObj (Multiplicative (ZMod 4))) = 2 ∧
    Nat.card {F : SingleObj (Multiplicative (ZMod 2)) ⥤ Type // F.obj (SingleObj.star _) = Fin 3} = 4 ∧
    Nat.card (Fin 2 ⥤ SingleObj (Multiplicative (ZMod 5))) = 5 ∧
    (∀ a b : Fin 3, (∃! F : Fin 2 ⥤ Fin 3, F.obj 0 = a ∧ F.obj 1 = b) ↔
      (a, b) ∈ [((0 : Fin 3), (0 : Fin 3)), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]) ∧
    (∀ y : ZMod 4, (∃! f : ZMod 6 →+ ZMod 4, f 1 = y) ↔ y = 0 ∨ y = 2) ∧
    (∀ y : ZMod 4, 6 • y = 0 ↔ y = 0 ∨ y = 2) ∧
    (∀ t : Fin 3 → Fin 3, t ∘ t = id ↔
      t = id ∨ t = Equiv.swap 0 1 ∨ t = Equiv.swap 0 2 ∨ t = Equiv.swap 1 2) ∧
    ∀ y : Multiplicative (ZMod 5), ∃! F : Fin 2 ⥤ SingleObj (Multiplicative (ZMod 5)),
      F.map (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) = y := by
  have six : ∀ y : ZMod 4, 6 • y = 0 ↔ y = 0 ∨ y = 2 := by decide
  have pairs : ∀ a b : Fin 3, (∃! F : Fin 2 ⥤ Fin 3, F.obj 0 = a ∧ F.obj 1 = b) ↔ a ≤ b := by
    intro a b
    constructor
    · rintro ⟨F, ⟨rfl, rfl⟩, -⟩
      exact F.monotone (by decide)
    · intro h
      have mono : Monotone ![a, b] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      refine ⟨mono.functor, ⟨rfl, rfl⟩, fun F hF => ?_⟩
      refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
      fin_cases i
      · exact hF.1
      · exact hF.2
  refine ⟨?_, ?_, ?_, ?_, fun a b => (pairs a b).trans (by revert a b; decide), fun y => ?_, six, by decide,
    fun y => (arrowFunctors (Multiplicative (ZMod 5))).bijective.existsUnique y⟩
  · rw [Nat.card_congr (orderFunctors (Fin 2) (Fin 3)), Nat.card_congr
      (show (Fin 2 →o Fin 3) ≃ {f : Fin 2 → Fin 3 // ∀ i j, i ≤ j → f i ≤ f j} from
        ⟨fun f => ⟨f, fun _ _ h => f.monotone h⟩, fun f => ⟨f.1, fun i j h => f.2 i j h⟩,
          fun _ => rfl, fun _ => rfl⟩), Nat.card_eq_fintype_card]
    decide
  · rw [← Nat.card_congr (SingleObj.mapHom (Multiplicative (ZMod 6)) (Multiplicative (ZMod 4))),
      Nat.card_congr (fromCyclic 6 (Multiplicative (ZMod 4))), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (functorsOn (Multiplicative (ZMod 2)) (Fin 3)),
      Nat.card_congr (fromCyclic 2 (Function.End (Fin 3))), Nat.card_congr
      (show {y : Function.End (Fin 3) // y ^ 2 = 1} ≃ {t : Fin 3 → Fin 3 // ∀ i, t (t i) = i} from
        Equiv.subtypeEquivRight fun y => by rw [pow_two]; exact funext_iff), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (arrowFunctors (Multiplicative (ZMod 5)))]
    exact Nat.card_zmod 5
  · rw [← six y]
    constructor
    · rintro ⟨f, rfl, -⟩
      rw [← map_nsmul, show (6 • (1 : ZMod 6)) = 0 by decide, map_zero]
    · intro h
      let e := fromCyclic 6 (Multiplicative (ZMod 4))
      let f := e.symm ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd h⟩
      have hf : f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd y :=
        congrArg Subtype.val (e.apply_symm_apply _)
      refine ⟨AddMonoidHom.toMultiplicative.symm f, hf, fun g hg => ?_⟩
      apply AddMonoidHom.toMultiplicative.injective
      apply e.injective
      exact Subtype.ext ((congrArg Multiplicative.ofAdd hg).trans hf.symm)

/-! ### What survives? -/

/-- The functor that sends every object to the only object and every arrow to its identity. -/
abbrev forgetAll (C : Type u₁) [Category.{v₁} C] : C ⥤ Discrete PUnit.{1} :=
  (Functor.const C).obj ⟨PUnit.unit⟩

/-- The map of the set `{true, false}` that sends both elements to `true`. -/
def constant : (Bool : Type) ⟶ Bool := TypeCat.ofHom fun _ => true

/-- `what-survives`: the first, the second and the fourth sentence hold for all functors between all
categories. The third and the last do not: the functor that forgets everything sends the identity of a set
with two elements and a constant map to the same arrow, which has an inverse, and the constant map has
none. -/
theorem what_survives :
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] (F : C ⥤ D) (A : C) (f g : A ⟶ A),
      (f ≫ f = f → F.map f ≫ F.map f = F.map f) ∧
      (g ≫ f = f ≫ g → F.map g ≫ F.map f = F.map f ≫ F.map g) ∧
      ((∃ h : A ⟶ A, f ≫ h = 𝟙 A ∧ h ≫ f = 𝟙 A) →
        ∃ h : F.obj A ⟶ F.obj A, F.map f ≫ h = 𝟙 _ ∧ h ≫ F.map f = 𝟙 _)) ∧
    (𝟙 (Bool : Type) ≠ constant ∧ (forgetAll Type).map (𝟙 (Bool : Type)) = (forgetAll Type).map constant) ∧
    (∃ h, (forgetAll Type).map constant ≫ h = 𝟙 _ ∧ h ≫ (forgetAll Type).map constant = 𝟙 _) ∧
    ¬ ∃ h : (Bool : Type) ⟶ Bool, constant ≫ h = 𝟙 _ ∧ h ≫ constant = 𝟙 _ := by
  refine ⟨fun C _ D _ F A f g => ⟨fun h => ?_, fun h => ?_, ?_⟩, ⟨fun h => ?_, rfl⟩,
    ⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩
  · rw [← F.map_comp, h]
  · rw [← F.map_comp, h, F.map_comp]
  · rintro ⟨h, a, b⟩
    exact ⟨F.map h, by rw [← F.map_comp, a, F.map_id], by rw [← F.map_comp, b, F.map_id]⟩
  · have e : false = true := congrArg (fun k : (Bool : Type) ⟶ Bool => k false) h
    exact Bool.noConfusion e
  · rintro ⟨h, -, b⟩
    have e : true = false := congrArg (fun k : (Bool : Type) ⟶ Bool => k false) b
    exact Bool.noConfusion e

/-! ### What is left of it? -/

open Arche.Lessons.First.W3Natural.Groups (abel induced proj derived card_rotations rotations_commute)

/-- In the group of the square the derived subgroup consists of the identity and the half turn. -/
theorem derived_square (x : DihedralGroup 4) :
    x ∈ commutator (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2 := by
  constructor
  · let K : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.r 2}
        one_mem' := .inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl) <;> decide
        inv_mem' := by
          rintro a (rfl | rfl) <;> decide }
    have all : ∀ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = DihedralGroup.r 2 := by
      decide
    have le : commutator (DihedralGroup 4) ≤ K :=
      Subgroup.commutator_le.mpr fun a _ b _ => all a b
    exact fun h => le h
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (DihedralGroup.r 1))
        (Subgroup.mem_top (DihedralGroup.sr 0))

theorem card_square : Nat.card (Group.Abelianization (DihedralGroup 4)) = 4 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator (DihedralGroup 4))
  have eight : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have two : Nat.card (commutator (DihedralGroup 4)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight derived_square), Nat.card_eq_fintype_card]
    decide
  rw [eight, two] at h
  change Nat.card (DihedralGroup 4 ⧸ commutator (DihedralGroup 4)) = 4
  omega

/-- `largest-commutative-quotient`: the numbers are `2`, `3`, `1` and `4`. `commutator G` is the subgroup
generated by all `x y x⁻¹ y⁻¹`, and `Group.Abelianization G` is the quotient by it. The third number is stated
for every homomorphism that sends the class of `x` to the class of `x`; there is exactly one. The group of the
square is Mathlib's `DihedralGroup 4`. The derived subgroups are those of the explanation. -/
theorem largest_commutative_quotient :
    ((∀ (G : Type u) [Group G], commutator G = Subgroup.closure {z | ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z}) ∧
      ∀ (G : Type u) [Group G], Group.Abelianization G = (G ⧸ commutator G)) ∧
    Nat.card (Group.Abelianization (Equiv.Perm (Fin 3))) = 2 ∧
    Nat.card (Group.Abelianization (alternatingGroup (Fin 3))) = 3 ∧
    (∃! f : Group.Abelianization (alternatingGroup (Fin 3)) →* Group.Abelianization (Equiv.Perm (Fin 3)),
      ∀ x : alternatingGroup (Fin 3), f (Group.Abelianization.of x) = Group.Abelianization.of (x : Equiv.Perm (Fin 3))) ∧
    (∀ f : Group.Abelianization (alternatingGroup (Fin 3)) →* Group.Abelianization (Equiv.Perm (Fin 3)),
      (∀ x : alternatingGroup (Fin 3), f (Group.Abelianization.of x) = Group.Abelianization.of (x : Equiv.Perm (Fin 3))) →
        Set.range f = {1} ∧ (Set.range f).ncard = 1) ∧
    Nat.card (Group.Abelianization (DihedralGroup 4)) = 4 ∧
    (commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      commutator (alternatingGroup (Fin 3)) = ⊥ ∧ Nat.card (DihedralGroup 4) = 8 ∧
      ∀ x : DihedralGroup 4, x ∈ commutator (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2) := by
  refine ⟨⟨fun G _ => ?_, fun _ _ => rfl⟩, Arche.Developments.ThroughAndBack.Claim5.card_ab, card_rotations,
    ?_, fun f hf => ?_, card_square, derived, by rw [Nat.card_eq_fintype_card]; decide, ?_,
    DihedralGroup.nat_card, derived_square⟩
  · rw [commutator_eq_closure]
    rfl
  · refine ⟨induced (alternatingGroup (Fin 3)).subtype, fun _ => rfl, fun g hg => ?_⟩
    exact Group.Abelianization.hom_ext _ _ (MonoidHom.ext hg)
  · have one : Set.range f = {1} := by
      ext z
      constructor
      · rintro ⟨c, rfl⟩
        obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of _ c
        rw [hf]
        refine (QuotientGroup.eq_one_iff _).mpr ?_
        rw [derived]
        exact x.2
      · rintro rfl
        exact ⟨1, map_one f⟩
    exact ⟨one, by rw [one, Set.ncard_singleton]⟩
  · rw [eq_bot_iff]
    refine Subgroup.commutator_le.mpr fun a _ b _ => ?_
    rw [Subgroup.mem_bot, commutatorElement_def, rotations_commute a b, mul_inv_cancel_right, mul_inv_cancel]

/-! ### Can it come along? -/

/-- The classes of conjugate elements, with the class of `x` going to the class of `f(x)`. -/
def classes : GrpCat.{u} ⥤ Type u where
  obj G := ConjClasses G
  map f := TypeCat.ofHom (ConjClasses.map f.hom)
  map_id _ := congrArg TypeCat.ofHom (funext fun c => by
    induction c using Quotient.inductionOn
    rfl)
  map_comp _ _ := congrArg TypeCat.ofHom (funext fun c => by
    induction c using Quotient.inductionOn
    rfl)

/-- The group with the two elements `1` and `-1`, in the universe `u`. -/
abbrev Two : Type u := ULift.{u} ℤˣ

/-- `-1` generates the group with two elements. -/
theorem two_generated : Subgroup.zpowers (⟨-1⟩ : Two.{u}) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rcases Int.units_eq_one_or x.down with h | h
  · exact ⟨0, ULift.ext (by rw [h]; rfl)⟩
  · exact ⟨1, ULift.ext (by rw [h]; rfl)⟩

/-- The group with four elements in which every `x ^ 2` is `e` is not generated by one element. -/
theorem four_not_generated (x : Two.{u} × Two.{u}) : Subgroup.zpowers x ≠ ⊤ := by
  intro h
  have all : ∀ x : ℤˣ × ℤˣ, ∃ y : ℤˣ × ℤˣ, y ≠ 1 ∧ y ≠ x := by decide
  obtain ⟨y, h1, hx⟩ := all (x.1.down, x.2.down)
  have mem : ((⟨y.1⟩, ⟨y.2⟩) : Two.{u} × Two.{u}) ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_top _
  have sq : x ^ (2 : ℤ) = 1 :=
    Prod.ext (ULift.ext (Int.units_sq x.1.down)) (ULift.ext (Int.units_sq x.2.down))
  obtain ⟨k, hk⟩ := mem
  have hk : x ^ k = ((⟨y.1⟩, ⟨y.2⟩) : Two.{u} × Two.{u}) := hk
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, sq, one_zpow] at hk
    exact h1 (congrArg (fun p : Two.{u} × Two.{u} => (p.1.down, p.2.down)) hk).symm
  · rw [zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one] at hk
    exact hx (congrArg (fun p : Two.{u} × Two.{u} => (p.1.down, p.2.down)) hk).symm

/-- `sets-from-groups`: functors with the first, the third and the fifth sets as values exist, and the values
on the homomorphisms are those of the explanation. For the second and the fourth no functor has these
values, not even up to bijections, whatever it does with the homomorphisms. -/
theorem sets_from_groups :
    (∃ F : GrpCat.{u} ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj G = {x : G // x ^ 2 = 1},
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (x : F.obj G),
        (cast (value H) (F.map f x)).1 = f (cast (value G) x).1) ∧
    (¬ ∃ F : GrpCat.{u} ⥤ Type u, ∀ G : GrpCat.{u}, Nonempty (F.obj G ≃ {x : G // x ^ 2 = 1 ∧ x ≠ 1})) ∧
    (∃ F : GrpCat.{u} ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj G = Subgroup G,
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (K : F.obj G),
        ((cast (value H) (F.map f K) : Subgroup H) : Set H) = f '' (cast (value G) K : Subgroup G)) ∧
    (¬ ∃ F : GrpCat.{u} ⥤ Type u, ∀ G : GrpCat.{u},
      Nonempty (F.obj G ≃ {x : G // Subgroup.zpowers x = ⊤})) ∧
    ∃ F : GrpCat.{u} ⥤ Type u, ∃ value : ∀ G : GrpCat.{u}, F.obj G = ConjClasses G,
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (x : G),
        cast (value H) (F.map f (cast (value G).symm (ConjClasses.mk x))) = ConjClasses.mk (f x) := by
  obtain ⟨roots, -, subgroups, -⟩ := Arche.Lessons.First.W3Natural.WhichFunctors.whichAreFunctors.{u}
  refine ⟨roots, ?_, subgroups, ?_, ⟨classes, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩
  · rintro ⟨F, hF⟩
    obtain ⟨a⟩ := hF (GrpCat.of Two.{u})
    obtain ⟨b⟩ := hF (GrpCat.of PUnit.{u + 1})
    let f : GrpCat.of Two.{u} ⟶ GrpCat.of PUnit.{u + 1} := GrpCat.ofHom 1
    let start : F.obj (GrpCat.of Two.{u}) :=
      a.symm ⟨⟨-1⟩, ULift.ext (by decide), fun h => absurd (congrArg ULift.down h) (by decide)⟩
    exact (b (F.map f start)).2.2 rfl
  · rintro ⟨F, hF⟩
    obtain ⟨a⟩ := hF (GrpCat.of Two.{u})
    obtain ⟨b⟩ := hF (GrpCat.of (Two.{u} × Two.{u}))
    let f : GrpCat.of Two.{u} ⟶ GrpCat.of (Two.{u} × Two.{u}) := GrpCat.ofHom (MonoidHom.inl _ _)
    let start : F.obj (GrpCat.of Two.{u}) := a.symm ⟨⟨-1⟩, two_generated⟩
    exact four_not_generated _ (b (F.map f start)).2

/-! ### Which arrows can one tell apart? -/

/-- The definition in the question: different arrows with the same ends become different arrows. -/
def IsFaithful {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) : Prop :=
  ∀ (A B : C) (f g : A ⟶ B), f ≠ g → F.map f ≠ F.map g

/-- The pairs of elements, with `f` on both entries. -/
def pairs : Type u ⥤ Type u where
  obj X := X × X
  map f := TypeCat.ofHom fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The three rotations of a triangle and its six symmetries, as rearrangements of the corners, in the
universe `u`. -/
abbrev Rotations : GrpCat.{u} := GrpCat.of (ULift.{u} (alternatingGroup (Fin 3)))
/-- See `Rotations`. -/
abbrev Symmetries : GrpCat.{u} := GrpCat.of (ULift.{u} (Equiv.Perm (Fin 3)))

/-- The inclusion of the rotations in the symmetries. -/
def inclusion : Rotations.{u} ⟶ Symmetries :=
  GrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp
    ((alternatingGroup (Fin 3)).subtype.comp MulEquiv.ulift.toMonoidHom))

/-- The homomorphism that sends all three rotations to the identity. -/
def trivial : Rotations.{u} ⟶ Symmetries := GrpCat.ofHom 1

theorem inclusion_ne : inclusion.{u} ≠ trivial := by
  intro h
  have all : ¬ ∀ x : alternatingGroup (Fin 3), (x : Equiv.Perm (Fin 3)) = 1 := by decide
  refine all fun x => ?_
  have e : inclusion.{u}.hom (ULift.up x) = trivial.hom (ULift.up x) := by rw [h]
  exact congrArg ULift.down e

theorem same_on_quotients : abel.map inclusion.{u} = abel.map trivial := by
  apply CommGrpCat.hom_ext
  refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun x => ?_)
  change proj _ (inclusion.hom x) = proj _ (1 : ULift.{u} (Equiv.Perm (Fin 3)))
  rw [map_one]
  refine (QuotientGroup.eq_one_iff _).mpr ?_
  have found : ∀ y : alternatingGroup (Fin 3), ∃ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ = y := by decide
  obtain ⟨a, b, h⟩ := found x.down
  have e : inclusion.hom x = ULift.up.{u} a * ULift.up.{u} b * (ULift.up.{u} a)⁻¹ * (ULift.up.{u} b)⁻¹ :=
    ULift.ext h.symm
  rw [e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- `tell-arrows-apart`: the functor from groups to sets, every functor from an ordered set to any category,
and the pairs of elements are faithful. The commutative quotients, where `abel` sends `f` to the
homomorphism between the quotients, and the functor to the category with one object and one arrow are not.
The last parts are the reasons of the explanation. -/
theorem tell_arrows_apart :
    IsFaithful (forget GrpCat.{u}) ∧ ¬ IsFaithful abel.{u} ∧
    (∀ (P : Type u₁) [PartialOrder P] (C : Type u₂) [Category.{v₂} C] (F : P ⥤ C), IsFaithful F) ∧
    IsFaithful pairs.{u} ∧
    (∀ F : Type u ⥤ Discrete PUnit.{1}, ¬ IsFaithful F) ∧
    ((∀ G : GrpCat.{u}, abel.obj G = CommGrpCat.of (Group.Abelianization G)) ∧
      ∀ (G H : GrpCat.{u}) (f : G ⟶ H) (x : G),
        abel.map f (Group.Abelianization.of x) = Group.Abelianization.of (f x)) ∧
    (inclusion.{u} ≠ trivial ∧ abel.map inclusion.{u} = abel.map trivial) ∧
    ∀ (X Y : Type u) (f : X ⟶ Y) (x : X), pairs.map f (x, x) = (f x, f x) := by
  refine ⟨(Arche.Developments.ThroughAndBack.Claim9.certificate.{u}).1.1,
    fun h => h _ _ _ _ inclusion_ne same_on_quotients, fun _ _ _ _ _ _ _ f g ne => (ne (Subsingleton.elim f g)).elim,
    fun X Y f g ne same => ne ?_, fun F h => ?_, ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨inclusion_ne, same_on_quotients⟩, fun _ _ _ _ => rfl⟩
  · ext x
    exact congrArg Prod.fst (ConcreteCategory.congr_hom same ((x, x) : X × X))
  · let t : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨true⟩
    refine h _ _ (𝟙 (ULift.{u} Bool)) t (fun e => ?_) (Subsingleton.elim _ _)
    exact Bool.noConfusion (congrArg ULift.down (ConcreteCategory.congr_hom e (⟨false⟩ : ULift.{u} Bool)))

end Arche.Drills.Items.ThroughAndBack
