import Arche.Lessons.Category.OneObjectMonoids
import Arche.Lessons.Topology.ClosedTest
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.UnitInterval

/-!
Subcategories, products and quotients of categories (issue 483). In Lean `f ≫ g` is the prose `g ∘ f`.
Mathlib's `ObjectProperty.FullSubcategory`, `WideSubcategory`, product category, `HomRel`, `Quotient`
of categories and `ContinuousMap.Homotopy` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.BuildCategories

open CategoryTheory Arche.Lessons.Category Arche.Lessons.Category.OneObjectMonoids

universe u v u' v' w t

/-! ### cat.build.subcategory -/

section Subcategories

variable {C : Type u} [Category.{v} C]

/-- cat.build.subcategory. A choice of objects and arrows with conditions (i), (ii) and (iii). -/
structure Subcategory (C : Type u) [Category.{v} C] where
  obj : C → Prop
  arr : ∀ {A B : C}, (A ⟶ B) → Prop
  ends : ∀ {A B : C} (f : A ⟶ B), arr f → obj A ∧ obj B
  id : ∀ A, obj A → arr (𝟙 A)
  comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), arr f → arr g → arr (f ≫ g)

/-- Every arrow between chosen objects is chosen. -/
def Subcategory.Full (S : Subcategory C) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), S.obj A → S.obj B → S.arr f

/-- Every object is chosen. -/
def Subcategory.Wide (S : Subcategory C) : Prop := ∀ A, S.obj A

theorem Subcategory.ext {S T : Subcategory C} (ho : ∀ A, S.obj A ↔ T.obj A)
    (ha : ∀ {A B : C} (f : A ⟶ B), S.arr f ↔ T.arr f) : S = T := by
  cases S
  cases T
  cases funext fun A => propext (ho A)
  congr 1
  funext A B f
  exact propext (ha f)

/-- cat.build.subcategory-laws.proof steps 1–2. The chosen objects and arrows are a category. -/
@[reducible] def Subcategory.category (S : Subcategory C) : Category.{v} {A : C // S.obj A} where
  Hom A B := {f : A.1 ⟶ B.1 // S.arr f}
  id A := ⟨𝟙 A.1, S.id A.1 A.2⟩
  comp f g := ⟨f.1 ≫ g.1, S.comp f.1 g.1 f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- cat.build.subcategory-laws.proof step 3. The inclusion. -/
def Subcategory.inclusion (S : Subcategory C) : @Functor _ S.category C _ :=
  letI := S.category
  { obj := fun A => A.1
    map := fun f => f.1
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- cat.build.subcategory-laws.proof step 4. All arrows between the chosen objects. -/
def fullOn (P : C → Prop) : Subcategory C where
  obj := P
  arr {A B} _ := P A ∧ P B
  ends _ h := h
  id _ h := ⟨h, h⟩
  comp _ _ h k := ⟨h.1, k.2⟩

/-- cat.build.subcategory-laws.proof step 4. There is no other full subcategory on these objects. -/
theorem fullUnique (P : C → Prop) (S : Subcategory C) (h : S.Full) (ho : ∀ A, S.obj A ↔ P A) :
    S = fullOn P :=
  Subcategory.ext ho fun f => ⟨fun hf => ⟨(ho _).1 (S.ends f hf).1, (ho _).1 (S.ends f hf).2⟩,
    fun hf => h f ((ho _).2 hf.1) ((ho _).2 hf.2)⟩

/-- The arrow is an identity arrow. -/
inductive IsIdentity : ∀ {A B : C}, (A ⟶ B) → Prop
  | refl (A : C) : IsIdentity (𝟙 A)

/-- cat.build.subcategory-laws.proof step 5. Only the identity arrows. -/
def identitiesOnly (C : Type u) [Category.{v} C] : Subcategory C where
  obj _ := True
  arr f := IsIdentity f
  ends _ _ := ⟨trivial, trivial⟩
  id A _ := .refl A
  comp f g hf hg := by
    cases hf
    rw [Category.id_comp]
    exact hg

/-- cat.build.subcategory-laws, all four parts. Part 1 is `Subcategory.category`. -/
theorem subcategoryLaws (C : Type u) [Category.{v} C] :
    (∀ S : Subcategory C,
      (∀ A : {A : C // S.obj A}, (S.category.id A).1 = 𝟙 A.1) ∧
      (∀ {A B D : {A : C // S.obj A}} (f : S.category.Hom A B) (g : S.category.Hom B D),
        (S.category.comp f g).1 = f.1 ≫ g.1) ∧
      @CategoryTheory.Functor.toPrefunctor _ S.category C _ S.inclusion =
        @Prefunctor.mk _ S.category.toQuiver C _ (fun A => A.1) fun f => f.1) ∧
    (∀ P : C → Prop, (fullOn P).Full ∧ (∀ A, (fullOn P).obj A ↔ P A) ∧
      ∀ S : Subcategory C, S.Full → (∀ A, S.obj A ↔ P A) → S = fullOn P) ∧
    ((identitiesOnly C).Wide ∧
      (∀ A, ∀ f : A ⟶ A, (identitiesOnly C).arr f ↔ f = 𝟙 A) ∧
      ∀ {A B : C} (f : A ⟶ B), (identitiesOnly C).arr f → A = B) := by
  refine ⟨fun S => ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩,
    fun P => ⟨fun _ hA hB => ⟨hA, hB⟩, fun _ => Iff.rfl, fullUnique P⟩,
    fun _ => trivial, fun A f => ⟨?_, ?_⟩, ?_⟩
  · have key : ∀ {X Y : C} (g : X ⟶ Y), IsIdentity g → ∀ h : X = Y, g = eqToHom h := by
      rintro X Y g ⟨⟩ _
      rfl
    exact fun h => key f h rfl
  · rintro rfl
    exact .refl A
  · rintro A B f ⟨⟩
    rfl

end Subcategories

/-! ### cat.build.subcategory-examples -/

/-- All sets with the injective functions. -/
def injections : Subcategory (Type u) where
  obj _ := True
  arr f := Function.Injective f
  ends _ _ := ⟨trivial, trivial⟩
  id _ _ := fun _ _ h => h
  comp _ _ hf hg := fun _ _ h => hf (hg h)

/-- Sets with partial functions. `none` means that the function is not defined at `x`. -/
structure PartialSet : Type (u + 1) where
  carrier : Type u

/-- `g ∘ f` is defined at `x` when `f x` is defined and `g` is defined at `f x`. -/
instance PartialSet.category : Category.{u} PartialSet.{u} where
  Hom X Y := X.carrier → Option Y.carrier
  id _ := fun x => some x
  comp f g := fun x => (f x).bind g
  id_comp _ := rfl
  comp_id f := funext fun x => by cases f x <;> rfl
  assoc f g h := funext fun x => by
    change ((f x).bind g).bind h = (f x).bind fun y => (g y).bind h
    cases f x <;> rfl

/-- The partial functions that are defined everywhere. -/
def totalFunctions : Subcategory PartialSet.{u} where
  obj _ := True
  arr {X _} f := ∀ x : X.carrier, ∃ y, f x = some y
  ends _ _ := ⟨trivial, trivial⟩
  id _ _ := fun x => ⟨x, rfl⟩
  comp {X Y Z} f g hf hg := fun x => by
    obtain ⟨y, hy⟩ := hf x
    obtain ⟨z, hz⟩ := hg y
    exact ⟨z, by change (f x).bind g = some z; rw [hy]; exact hz⟩

/-- The even numbers in the one-object category of `(ℕ, +, 0)`. -/
def evens : @Subcategory Unit (ofMonoid Unit (Multiplicative ℕ)) :=
  letI := ofMonoid Unit (Multiplicative ℕ)
  { obj := fun _ => True
    arr := fun f => ∃ k : ℕ, Multiplicative.toAdd f = k + k
    ends := fun _ _ => ⟨trivial, trivial⟩
    id := fun _ _ => ⟨0, rfl⟩
    comp := by
      rintro _ _ _ f g ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b + a, ?_⟩
      change Multiplicative.toAdd g + Multiplicative.toAdd f = _
      rw [ha, hb]
      omega }

/-- cat.build.subcategory-examples. The wide subcategories that are not full, the identities, and the
choice of `0` and `1` that is not closed under composition. -/
theorem subcategoryExamples :
    (injections.{u}.Wide ∧ ¬ injections.{u}.Full) ∧
    (totalFunctions.{u}.Wide ∧ ¬ totalFunctions.{u}.Full) ∧
    (∀ (C : Type u) [Category.{v} C], (identitiesOnly C).Full ↔
      ∀ {A B : C} (f : A ⟶ B), IsIdentity f) ∧
    (¬ ∃ S : @Subcategory Unit (ofMonoid Unit (Multiplicative ℕ)), ∀ f : Multiplicative ℕ,
      @Subcategory.arr Unit (ofMonoid Unit (Multiplicative ℕ)) S () () f ↔
        f = Multiplicative.ofAdd 0 ∨ f = Multiplicative.ofAdd 1) := by
  refine ⟨⟨fun _ => trivial, fun h => ?_⟩, ⟨fun _ => trivial, fun h => ?_⟩, ?_, ?_⟩
  · have i : Function.Injective (TypeCat.ofHom fun _ : ULift.{u} Bool => PUnit.unit.{u + 1}) :=
      h (A := ULift.{u} Bool) (B := PUnit.{u + 1}) (TypeCat.ofHom fun _ => PUnit.unit) trivial trivial
    exact Bool.noConfusion (congrArg ULift.down (i (a₁ := ⟨true⟩) (a₂ := ⟨false⟩) rfl))
  · obtain ⟨y, hy⟩ := h (A := ⟨PUnit⟩) (B := ⟨PUnit⟩) (fun _ => none) trivial trivial PUnit.unit
    exact absurd hy (by simp)
  · exact fun C _ => ⟨fun h _ _ f => h f trivial trivial, fun h _ _ f _ _ => h f⟩
  · rintro ⟨S, hS⟩
    have one := (hS (Multiplicative.ofAdd 1)).2 (.inr rfl)
    have two := (hS _).1 (@Subcategory.comp Unit (ofMonoid Unit (Multiplicative ℕ)) S () () () _ _ one one)
    have two' : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 := two
    omega

/-! ### cat.build.groups-in-sets -/

/-- A function between groups that respects products. -/
def IsHom {G : Type u} {H : Type v} (g : Group G) (h : Group H) (f : G → H) : Prop :=
  ∀ a b, f (g.mul a b) = h.mul (f a) (f b)

/-- cat.build.groups-in-sets.witness step 1. Addition modulo 2, with identity element `0 = false`. -/
@[reducible] def plus : Group Bool where
  mul := xor
  one := false
  inv x := x
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- cat.build.groups-in-sets.witness step 1. `x + y + 1` modulo 2, with identity element `1 = true`. -/
@[reducible] def plusOne : Group Bool where
  mul x y := xor (xor x y) true
  one := true
  inv x := x
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- A homomorphism sends the identity element to the identity element. -/
theorem homIdentity {G : Type u} {H : Type v} (g : Group G) (h : Group H) (f : G → H)
    (hf : IsHom g h f) : f g.one = h.one := by
  have e : h.mul (f g.one) (f g.one) = f g.one :=
    (hf _ _).symm.trans (congrArg f (g.one_mul g.one))
  exact mul_left_cancel (a := f g.one) (e.trans (h.mul_one _).symm)

/-- cat.build.groups-in-sets.witness steps 1–2. Two groups on one set, the clash of the arrows, and so
no choice of functions between sets that contains exactly the homomorphisms. -/
theorem groupsNotInSets :
    plus.one = false ∧ plusOne.one = true ∧ plus ≠ plusOne ∧
    IsHom plus plus id ∧ ¬ IsHom plus plusOne id ∧
    ¬ ∃ arr : ∀ A B : Type, (A → B) → Prop, ∀ (A B : Type) (g : Group A) (h : Group B) (f : A → B),
      arr A B f ↔ IsHom g h f := by
  have no : ¬ IsHom plus plusOne id := fun h => Bool.noConfusion (homIdentity _ _ _ h)
  have yes : IsHom plus plus id := fun _ _ => rfl
  refine ⟨rfl, rfl, fun e => ?_, yes, no, ?_⟩
  · exact no (e ▸ yes)
  · rintro ⟨arr, h⟩
    exact no ((h _ _ plus plusOne id).1 ((h _ _ plus plus id).2 yes))

/-- cat.build.groups-in-sets.witness, the last paragraph. The function determines the homomorphism. -/
theorem functionDetermines {G : Type u} {H : Type v} [Group G] [Group H] (f k : G →* H)
    (h : (f : G → H) = k) : f = k := DFunLike.coe_injective h

/-! ### cat.build.product -/

/-- cat.build.product.proof steps 1–3. Each law is proved in both places. -/
@[reducible] def product (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    Category.{max v v'} (C × D) where
  Hom X Y := (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)
  id X := (𝟙 X.1, 𝟙 X.2)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (Category.id_comp f.2)
  comp_id f := Prod.ext (Category.comp_id f.1) (Category.comp_id f.2)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (Category.assoc f.2 g.2 h.2)

/-- cat.build.product, the example. Without objects of `C` there are no pairs. -/
theorem productEmpty (C : Type u) (D : Type u') [IsEmpty C] : IsEmpty (C × D) :=
  ⟨fun x => isEmptyElim x.1⟩

/-! ### cat.build.congruence and cat.build.quotient -/

/-- cat.build.congruence. Condition (i) is in the type: only arrows with the same ends are related. -/
structure Congruence (C : Type u) (K : Category.{v} C) where
  rel : ∀ {A B : C}, (A ⟶ B) → (A ⟶ B) → Prop
  equiv : ∀ A B : C, Equivalence (@rel A B)
  before : ∀ {A B D : C} (h : D ⟶ A) {f g : A ⟶ B}, rel f g → rel (h ≫ f) (h ≫ g)
  after : ∀ {A B D : C} {f g : A ⟶ B} (j : B ⟶ D), rel f g → rel (f ≫ j) (g ≫ j)

section Quotients

variable {C : Type u} [K : Category.{v} C] (r : Congruence C K)

/-- The classes of arrows from `A` to `B`. -/
def Classes (A B : C) : Type v := _root_.Quotient (⟨r.rel, r.equiv A B⟩ : Setoid (A ⟶ B))

/-- The class `[f]`. -/
def Congruence.cls {A B : C} (f : A ⟶ B) : Classes r A B := Quotient.mk _ f

theorem Congruence.cls_eq {A B : C} {f g : A ⟶ B} : r.cls f = r.cls g ↔ r.rel f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- cat.build.quotient.proof step 1. Change first `f`, then `g`. -/
theorem oneAtATime {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D} (hf : r.rel f f') (hg : r.rel g g') :
    r.rel (f ≫ g) (f' ≫ g') :=
  (r.equiv A D).trans (r.after g hf) (r.before f' hg)

/-- cat.build.quotient.proof step 2. The class of the composite depends on the classes only. -/
def Congruence.comp {A B D : C} : Classes r A B → Classes r B D → Classes r A D :=
  Quotient.lift₂ (fun f g => r.cls (f ≫ g)) fun _ _ _ _ hf hg => r.cls_eq.2 (oneAtATime r hf hg)

/-- cat.build.quotient.proof step 3. The laws, computed with representatives. -/
@[reducible] def quotientCategory : Category.{v} C where
  Hom := Classes r
  id A := r.cls (𝟙 A)
  comp := r.comp
  id_comp := by
    rintro A B ⟨f⟩
    exact congrArg r.cls (Category.id_comp f)
  comp_id := by
    rintro A B ⟨f⟩
    exact congrArg r.cls (Category.comp_id f)
  assoc := by
    rintro A B D E ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact congrArg r.cls (Category.assoc f g h)

/-- cat.build.quotient.proof step 4. The functor `Q`. -/
def quotientFunctor : @Functor C _ C (quotientCategory r) :=
  @CategoryTheory.Functor.mk C K C (quotientCategory r)
    (fun A => A) (fun f => r.cls f) (fun _ => rfl) (fun _ _ => rfl)

end Quotients

/-- Equality, the smallest congruence. -/
def equality (C : Type u) [K : Category.{v} C] : Congruence C K where
  rel f g := f = g
  equiv _ _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  before _ _ _ h := by rw [h]
  after _ h := by rw [h]

/-- All arrows with the same ends are related, the largest congruence. -/
def sameEnds (C : Type u) [K : Category.{v} C] : Congruence C K where
  rel _ _ := True
  equiv _ _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  before _ _ _ _ := trivial
  after _ _ := trivial

/-- cat.build.quotient, all three parts and the two extremes. -/
theorem quotientLaws (C : Type u) [K : Category.{v} C] :
    (∀ r : Congruence C K,
      (∀ {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}, r.rel f f' → r.rel g g' →
        r.rel (f ≫ g) (f' ≫ g')) ∧
      (∀ A, (quotientCategory r).id A = r.cls (𝟙 A)) ∧
      (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
        (quotientCategory r).comp (r.cls f) (r.cls g) = r.cls (f ≫ g)) ∧
      @CategoryTheory.Functor.toPrefunctor C K C (quotientCategory r) (quotientFunctor r) =
        @Prefunctor.mk C _ C (quotientCategory r).toQuiver (fun A => A) (fun f => r.cls f) ∧
      ∀ op : ∀ {A B D : C}, Classes r A B → Classes r B D → Classes r A D,
        (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), r.cls (f ≫ g) = op (r.cls f) (r.cls g)) →
        ∀ {A B D : C} (x : Classes r A B) (y : Classes r B D),
          op x y = (quotientCategory r).comp x y) ∧
    (∀ {A B : C} (f g : A ⟶ B), (equality C).cls f = (equality C).cls g ↔ f = g) ∧
    (∀ A B : C, Subsingleton (Classes (sameEnds C) A B) ∧
      (Nonempty (Classes (sameEnds C) A B) ↔ Nonempty (A ⟶ B))) := by
  refine ⟨fun r => ⟨oneAtATime r, fun _ => rfl, fun _ _ => rfl, rfl, ?_⟩,
    fun f g => (equality C).cls_eq, fun A B => ⟨⟨?_⟩, ?_, ?_⟩⟩
  · rintro op h A B D ⟨f⟩ ⟨g⟩
    exact (h f g).symm
  · rintro ⟨f⟩ ⟨g⟩
    exact (sameEnds C).cls_eq.2 trivial
  · rintro ⟨⟨f⟩⟩
    exact ⟨f⟩
  · rintro ⟨f⟩
    exact ⟨(sameEnds C).cls f⟩

/-! ### cat.build.homotopy -/

section Homotopy

open Set unitInterval

variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- top.homotopy.equivalence. A continuous map on the cylinder that is `p` at time 0 and `q` at 1. -/
def Homotopic (p q : X → Y) : Prop :=
  ∃ H : X × I → Y, Continuous H ∧ (∀ x, H (x, 0) = p x) ∧ ∀ x, H (x, 1) = q x

/-- cat.build.homotopy.proof step 1. Stand still. -/
theorem still {p : X → Y} (hp : Continuous p) : Homotopic p p :=
  ⟨fun z => p z.1, hp.comp continuous_fst, fun _ => rfl, fun _ => rfl⟩

/-- cat.build.homotopy.proof step 2. Run backwards. -/
theorem backwards {p q : X → Y} (h : Homotopic p q) : Homotopic q p := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  refine ⟨fun z => H (z.1, σ z.2),
    hH.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd)), fun x => ?_, fun x => ?_⟩
  · change H (x, σ 0) = q x
    rw [symm_zero, h₁]
  · change H (x, σ 1) = p x
    rw [symm_one, h₀]

/-- The time `min (2 t) 1` of the first film. -/
def firstTime (t : I) : I := ⟨min (2 * (t : ℝ)) 1, le_min (by have := t.2.1; linarith) zero_le_one,
  min_le_right _ _⟩

/-- The time `max (2 t - 1) 0` of the second film. -/
def secondTime (t : I) : I := ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
  max_le (by have := t.2.2; linarith) zero_le_one⟩

theorem firstTime_continuous : Continuous firstTime :=
  ((continuous_const.mul continuous_subtypeVal).min continuous_const).subtype_mk _

theorem secondTime_continuous : Continuous secondTime :=
  (((continuous_const.mul continuous_subtypeVal).sub continuous_const).max
    continuous_const).subtype_mk _

/-- cat.build.homotopy.proof step 3. Two maps that agree on the overlap of two closed parts of the
cylinder join to a continuous map, by the closed-set criterion. -/
theorem joinContinuous {a b : X × I → Y} (ha : Continuous a) (hb : Continuous b)
    (agree : ∀ x (t : I), (t : ℝ) = 1 / 2 → a (x, t) = b (x, t)) :
    Continuous (fun z : X × I => if (z.2 : ℝ) ≤ 1 / 2 then a z else b z) := by
  let P : Set (X × I) := {z | (z.2 : ℝ) ≤ 1 / 2}
  let R : Set (X × I) := {z | 1 / 2 ≤ (z.2 : ℝ)}
  have time : Continuous fun z : X × I => (z.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  have hP : IsClosed P := by
    have e : Pᶜ = (fun z : X × I => (z.2 : ℝ)) ⁻¹' Ioi (1 / 2) := by
      ext z
      exact not_le (a := (z.2 : ℝ)) (b := 1 / 2)
    exact ⟨by rw [e]; exact isOpen_Ioi.preimage time⟩
  have hR : IsClosed R := by
    have e : Rᶜ = (fun z : X × I => (z.2 : ℝ)) ⁻¹' Iio (1 / 2) := by
      ext z
      exact not_le (a := (1 / 2 : ℝ)) (b := z.2)
    exact ⟨by rw [e]; exact isOpen_Iio.preimage time⟩
  apply Topology.ClosedTest.continuousOfClosed
  intro F hF
  have e : (fun z : X × I => if (z.2 : ℝ) ≤ 1 / 2 then a z else b z) ⁻¹' F =
      (a ⁻¹' F ∩ P) ∪ (b ⁻¹' F ∩ R) := by
    ext ⟨x, t⟩
    change (if (t : ℝ) ≤ 1 / 2 then a (x, t) else b (x, t)) ∈ F ↔
      (a (x, t) ∈ F ∧ (t : ℝ) ≤ 1 / 2) ∨ (b (x, t) ∈ F ∧ 1 / 2 ≤ (t : ℝ))
    split_ifs with h
    · refine ⟨fun m => .inl ⟨m, h⟩, ?_⟩
      rintro (m | ⟨m, k⟩)
      · exact m.1
      · rw [agree x t (le_antisymm h k)]
        exact m
    · refine ⟨fun m => .inr ⟨m, (not_le.1 h).le⟩, ?_⟩
      rintro (m | m)
      · exact absurd m.2 h
      · exact m.1
  rw [e]
  have hA : IsClosed (a ⁻¹' F ∩ P) := ⟨by
    rw [compl_inter]
    exact (Topology.ClosedTest.closedPullback a ha F hF).isOpen_compl.union hP.isOpen_compl⟩
  have hB : IsClosed (b ⁻¹' F ∩ R) := ⟨by
    rw [compl_inter]
    exact (Topology.ClosedTest.closedPullback b hb F hF).isOpen_compl.union hR.isOpen_compl⟩
  exact ⟨by rw [compl_union]; exact hA.isOpen_compl.inter hB.isOpen_compl⟩

/-- cat.build.homotopy.proof step 3. One film after the other, at double speed. -/
theorem oneAfterTheOther {p q s : X → Y} (h : Homotopic p q) (k : Homotopic q s) :
    Homotopic p s := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  obtain ⟨L, hL, l₀, l₁⟩ := k
  refine ⟨fun z => if (z.2 : ℝ) ≤ 1 / 2 then H (z.1, firstTime z.2) else L (z.1, secondTime z.2),
    joinContinuous (a := fun z => H (z.1, firstTime z.2)) (b := fun z => L (z.1, secondTime z.2))
      (hH.comp (continuous_fst.prodMk (firstTime_continuous.comp continuous_snd)))
      (hL.comp (continuous_fst.prodMk (secondTime_continuous.comp continuous_snd))) ?_,
    fun x => ?_, fun x => ?_⟩
  · intro x t ht
    have e₁ : firstTime t = 1 := Subtype.ext (by change min (2 * (t : ℝ)) 1 = 1; rw [ht]; norm_num)
    have e₂ : secondTime t = 0 :=
      Subtype.ext (by change max (2 * (t : ℝ) - 1) 0 = 0; rw [ht]; norm_num)
    change H (x, firstTime t) = L (x, secondTime t)
    rw [e₁, e₂, h₁, l₀]
  · have e : firstTime 0 = 0 := Subtype.ext (by change min (2 * (0 : ℝ)) 1 = 0; norm_num)
    change (if (0 : ℝ) ≤ 1 / 2 then H (x, firstTime 0) else _) = p x
    rw [ite_eq_left (by norm_num), e, h₀]
  · have e : secondTime 1 = 1 := Subtype.ext (by change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)
    change (if (1 : ℝ) ≤ 1 / 2 then _ else L (x, secondTime 1)) = s x
    rw [ite_eq_right (by norm_num), e, l₁]

/-- cat.build.homotopy.proof step 4. Compose with a map on either side. -/
theorem composeFilm {p q : X → Y} (k : Homotopic p q) :
    (∀ h : W → X, Continuous h → Homotopic (p ∘ h) (q ∘ h)) ∧
    ∀ j : Y → Z, Continuous j → Homotopic (j ∘ p) (j ∘ q) := by
  obtain ⟨H, hH, h₀, h₁⟩ := k
  exact ⟨fun h hh => ⟨fun z => H (h z.1, z.2),
      hH.comp ((hh.comp continuous_fst).prodMk continuous_snd), fun _ => h₀ _, fun _ => h₁ _⟩,
    fun j hj => ⟨fun z => j (H z), hj.comp hH, fun x => congrArg j (h₀ x),
      fun x => congrArg j (h₁ x)⟩⟩

/-- cat.build.homotopy.proof step 5. Homotopy is a congruence on the category of spaces. -/
def homotopy : Congruence TopCat.{u} inferInstance where
  rel {A B} f g := Homotopic (X := A) (Y := B) f g
  equiv _ _ := ⟨fun f => still f.hom.continuous, backwards, oneAfterTheOther⟩
  before h _ _ k := (composeFilm (Z := PUnit) k).1 h h.hom.continuous
  after j k := (composeFilm (W := PUnit) k).2 j j.hom.continuous

/-- cat.build.homotopy. The homotopy category `hTop`. -/
@[reducible] def hTop : Category.{u} TopCat.{u} := quotientCategory homotopy

/-- cat.build.homotopy, both parts and the description of `hTop`. -/
theorem homotopyCategory :
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y],
      (∀ p : X → Y, Continuous p → Homotopic p p) ∧
      (∀ p q : X → Y, Homotopic p q → Homotopic q p) ∧
      ∀ p q s : X → Y, Homotopic p q → Homotopic q s → Homotopic p s) ∧
    (∀ (W X Y Z : Type u) [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] (p q : X → Y), Homotopic p q →
      (∀ h : W → X, Continuous h → Homotopic (p ∘ h) (q ∘ h)) ∧
      ∀ j : Y → Z, Continuous j → Homotopic (j ∘ p) (j ∘ q)) ∧
    (∀ {A B : TopCat.{u}} (f g : A ⟶ B),
      homotopy.cls f = homotopy.cls g ↔ Homotopic (X := A) (Y := B) f g) ∧
    (∀ A, hTop.{u}.id A = homotopy.cls (𝟙 A)) ∧
    ∀ {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D),
      hTop.comp (homotopy.cls f) (homotopy.cls g) = homotopy.cls (f ≫ g) :=
  ⟨fun _ _ _ _ => ⟨fun _ => still, fun _ _ => backwards, fun _ _ _ => oneAfterTheOther⟩,
    fun _ _ _ _ _ _ _ _ _ _ k => composeFilm k, fun _ _ => homotopy.cls_eq, fun _ => rfl,
    fun _ _ => rfl⟩

end Homotopy

/-! ### cat.build.monoid-quotient -/

section MonoidQuotient

variable {M : Type w} [Monoid M]

/-- grp.order.well-defined-operation (b). An equivalence relation that respects products. -/
structure MonoidCongruence (M : Type w) [Monoid M] where
  rel : M → M → Prop
  equiv : Equivalence rel
  mul : ∀ {a a' b b' : M}, rel a a' → rel b b' → rel (a * b) (a' * b')

/-- The quotient monoid, with `[a] [b] = [a * b]`. -/
def MonoidCongruence.Quot (s : MonoidCongruence M) : Type w :=
  _root_.Quotient (⟨s.rel, s.equiv⟩ : Setoid M)

def MonoidCongruence.cls (s : MonoidCongruence M) (a : M) : s.Quot := Quotient.mk _ a

instance MonoidCongruence.monoid (s : MonoidCongruence M) : Monoid s.Quot where
  one := s.cls 1
  mul := Quotient.lift₂ (fun a b => s.cls (a * b)) fun _ _ _ _ ha hb => Quotient.sound (s.mul ha hb)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg s.cls (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg s.cls (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg s.cls (mul_one a)

/-- cat.build.monoid-quotient.proof step 1. A congruence on the monoid is one on its category. -/
def MonoidCongruence.toCategory (P : Type u) (s : MonoidCongruence M) :
    Congruence P (ofMonoid P M) :=
  letI := ofMonoid P M
  { rel := fun f g => s.rel f g
    equiv := fun _ _ => s.equiv
    before := fun h _ _ k => s.mul k (s.equiv.refl h)
    after := fun j k => s.mul (s.equiv.refl j) k }

/-- cat.build.monoid-quotient.proof step 1. The relation is a congruence on `M` exactly when it is one
on the category with the object `p`. -/
theorem congruencesAgree (P : Type u) (p : P) (rel : M → M → Prop) :
    (∃ s : MonoidCongruence M, s.rel = rel) ↔
      ∃ r : Congruence P (ofMonoid P M), @Congruence.rel P (ofMonoid P M) r p p = rel := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.toCategory P, rfl⟩
  · rintro ⟨r, rfl⟩
    let := ofMonoid P M
    exact ⟨⟨r.rel (A := p) (B := p), r.equiv p p, fun {a a' b b'} ha hb =>
      (r.equiv p p).trans (r.after (A := p) (B := p) (D := p) a hb)
        (r.before (A := p) (B := p) (D := p) b' ha)⟩, rfl⟩

/-- cat.build.monoid-quotient.proof steps 2–4. With the same object the two categories are equal. -/
theorem twoWays (P : Type u) (s : MonoidCongruence M) :
    @quotientCategory P (ofMonoid P M) (s.toCategory P) = ofMonoid P s.Quot := by
  unfold quotientCategory ofMonoid
  congr 2
  funext A B D x y
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rfl

/-- cat.build.monoid-quotient.proof step 4. Another name for the object: `p ↦ q`, `[a] ↦ [a]`. -/
def newName (P : Type u) {Q : Type v} (q : Q) (s : MonoidCongruence M) :
    @Functor P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q (ofMonoid Q s.Quot) :=
  letI := @quotientCategory P (ofMonoid P M) (s.toCategory P)
  letI := ofMonoid Q s.Quot
  { obj := fun _ => q
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := by
      rintro _ _ _ ⟨f⟩ ⟨g⟩
      rfl }

/-- cat.build.monoid-quotient.proof step 4. The assignment in the other direction. -/
def oldName {P : Type u} (p : P) (Q : Type v) (s : MonoidCongruence M) :
    @Functor Q (ofMonoid Q s.Quot) P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) :=
  letI := @quotientCategory P (ofMonoid P M) (s.toCategory P)
  letI := ofMonoid Q s.Quot
  { obj := fun _ => p
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := by
      rintro _ _ _ ⟨f⟩ ⟨g⟩
      rfl }

/-- A functor that leaves the only object and all arrows alone is the identity functor. -/
theorem functorIsIdentity {P : Type u} [Category.{v} P] (one : OneObjectOnly P) (p : P) (F : P ⥤ P)
    (ho : ∀ A, F.obj A = p) (hm : ∀ f : p ⟶ p, HEq (F.map f) f) : F = 𝟭 P := by
  refine CategoryTheory.Functor.hext (fun A => (ho A).trans (one.eq p A)) fun A B f => ?_
  cases one.eq p A
  cases one.eq p B
  exact hm f

/-- cat.build.monoid-quotient.proof step 4. The two functors undo each other. -/
theorem namesRoundTrip {P : Type u} {Q : Type v} (oneP : OneObjectOnly P) (oneQ : OneObjectOnly Q)
    (p : P) (q : Q) (s : MonoidCongruence M) :
    @Functor.comp P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q (ofMonoid Q s.Quot) P
        (@quotientCategory P (ofMonoid P M) (s.toCategory P)) (newName P q s) (oldName p Q s) =
      @Functor.id P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) ∧
    @Functor.comp Q (ofMonoid Q s.Quot) P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q
        (ofMonoid Q s.Quot) (oldName p Q s) (newName P q s) = @Functor.id Q (ofMonoid Q s.Quot) := by
  exact ⟨@functorIsIdentity P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) oneP p _
      (fun _ => rfl) fun _ => HEq.rfl,
    @functorIsIdentity Q (ofMonoid Q s.Quot) oneQ q _ (fun _ => rfl) fun _ => HEq.rfl⟩

/-- cat.build.monoid-quotient, all three parts. -/
theorem monoidQuotient (M : Type w) [Monoid M] :
    (∀ (P : Type u) (p : P) (rel : M → M → Prop), (∃ s : MonoidCongruence M, s.rel = rel) ↔
      ∃ r : Congruence P (ofMonoid P M), @Congruence.rel P (ofMonoid P M) r p p = rel) ∧
    (∀ (P : Type u) (s : MonoidCongruence M),
      @quotientCategory P (ofMonoid P M) (s.toCategory P) = ofMonoid P s.Quot) ∧
    (∀ (P : Type u) (Q : Type v), OneObjectOnly P → OneObjectOnly Q → ∀ (p : P) (q : Q)
      (s : MonoidCongruence M),
      @Functor.comp P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q (ofMonoid Q s.Quot) P
          (@quotientCategory P (ofMonoid P M) (s.toCategory P)) (newName P q s) (oldName p Q s) =
        @Functor.id P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) ∧
      @Functor.comp Q (ofMonoid Q s.Quot) P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q
          (ofMonoid Q s.Quot) (oldName p Q s) (newName P q s) =
        @Functor.id Q (ofMonoid Q s.Quot)) :=
  ⟨congruencesAgree, twoWays, fun _ _ oneP oneQ p q s => namesRoundTrip oneP oneQ p q s⟩

/-- cat.build.monoid-quotient.proof step 5. The congruence of a normal subgroup. -/
def normalCongruence {G : Type w} [Group G] (N : Subgroup G) [N.Normal] : MonoidCongruence G where
  rel a b := a⁻¹ * b ∈ N
  equiv := ⟨fun a => by rw [inv_mul_cancel]; exact N.one_mem,
    fun {a b} h => by
      have := N.inv_mem h
      rwa [mul_inv_rev, inv_inv] at this,
    fun {a b c} h k => by
      have := N.mul_mem h k
      rwa [mul_assoc, mul_inv_cancel_left] at this⟩
  mul {a a' b b'} h k := by
    have e : (a * b)⁻¹ * (a' * b') = b⁻¹ * (a⁻¹ * a') * b⁻¹⁻¹ * (b⁻¹ * b') := by
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    rw [e]
    exact N.mul_mem (‹N.Normal›.conj_mem _ h b⁻¹) k

/-- cat.build.monoid-quotient.proof step 5. Its quotient monoid is the group `G ⧸ N`, by `[a] ↦ aN`. -/
theorem normalQuotient {G : Type w} [Group G] (N : Subgroup G) [N.Normal] :
    ∃ e : (normalCongruence N).Quot ≃* G ⧸ N, ∀ a, e ((normalCongruence N).cls a) = (a : G ⧸ N) := by
  refine ⟨{ toFun := Quotient.lift (fun a => (a : G ⧸ N)) fun _ _ h => QuotientGroup.eq.2 h
            invFun := Quotient.lift (fun a => (normalCongruence N).cls a) fun _ _ h =>
              Quotient.sound (QuotientGroup.leftRel_apply.1 h)
            left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, fun _ => rfl⟩
  · rintro ⟨a⟩
    rfl
  · rintro ⟨a⟩
    rfl
  · rintro ⟨a⟩ ⟨b⟩
    rfl

/-- x.cat.build.monoid-quotient.solution. A congruence on `M` is one on the category of `M`, with the
same object the two ways give equal categories, and with two objects they give isomorphic ones. -/
theorem solution (s : MonoidCongruence M) (P : Type u) (Q : Type v) (oneP : OneObjectOnly P)
    (oneQ : OneObjectOnly Q) (p : P) (q : Q) :
    (∃ r : Congruence P (ofMonoid P M), @Congruence.rel P (ofMonoid P M) r p p = s.rel) ∧
    @quotientCategory P (ofMonoid P M) (s.toCategory P) = ofMonoid P s.Quot ∧
    @Functor.comp P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q (ofMonoid Q s.Quot) P
        (@quotientCategory P (ofMonoid P M) (s.toCategory P)) (newName P q s) (oldName p Q s) =
      @Functor.id P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) ∧
    @Functor.comp Q (ofMonoid Q s.Quot) P (@quotientCategory P (ofMonoid P M) (s.toCategory P)) Q
        (ofMonoid Q s.Quot) (oldName p Q s) (newName P q s) = @Functor.id Q (ofMonoid Q s.Quot) :=
  ⟨⟨s.toCategory P, rfl⟩, twoWays P s, namesRoundTrip oneP oneQ p q s⟩

end MonoidQuotient

end Arche.Lessons.Category.BuildCategories
