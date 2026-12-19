import Arche.Lessons.Category.OneObject
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-!
Monoids as categories with one object (issue 481). In Lean `f ≫ g` is the prose `g ∘ f`, so the
category of a monoid has `f ≫ g = g * f`. Mathlib's `SingleObj`, `CategoryTheory.End` and `MonCat`
are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.OneObjectMonoids

open CategoryTheory Arche.Lessons.Category

universe u v w t u' v'

/-! ### cat.group.monoid -/

section Monoid

variable (P : Type u) (M : Type w) [Monoid M]

/-- cat.group.monoid steps 1–2. The elements of `M` are the arrows, and `f ≫ g = g * f`. The laws are
`OneObject.associative` and `OneObject.identities`, stated there for any monoid. -/
@[reducible] def ofMonoid : Category.{w} P := (OneObject.oneObject P M).toCategory

/-- cat.group.monoid step 5. The other order: `f ≫ g = f * g`, that is `a ∘' b = b * a`. -/
@[reducible] def ofMonoidReversed : Category.{w} P where
  Hom _ _ := M
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

/-- cat.square.opposite. The same arrows with their ends exchanged. -/
@[reducible] def opposite {C : Type u} (K : Category.{v} C) : Category.{v} C where
  Hom A B := K.Hom B A
  id A := K.id A
  comp f g := K.comp g f
  id_comp f := K.comp_id f
  comp_id f := K.id_comp f
  assoc f g h := (K.assoc h g f).symm

/-- cat.group.monoid step 3. With one object every arrow goes from `c` to `c`, so any two arrows can
be composed. -/
theorem endsMatch {C : Type u} [Category.{v} C] (one : ∃! _ : C, True) (c : C) {a b : C}
    (_ : a ⟶ b) : a = c ∧ b = c :=
  ⟨one.unique trivial trivial, one.unique trivial trivial⟩

/-- cat.group.monoid step 3. Composition is the operation and `𝟙 c` the identity element. -/
@[reducible] def arrows {C : Type u} [Category.{v} C] (c : C) : Monoid (c ⟶ c) where
  one := 𝟙 c
  mul g f := f ≫ g
  mul_assoc h g f := (Category.assoc f g h).symm
  one_mul f := Category.comp_id f
  mul_one f := Category.id_comp f

/-- cat.group.monoid step 4. From the monoid and back. -/
theorem monoidRoundTrip (p : P) : @arrows P (ofMonoid P M) p = (inferInstance : Monoid M) :=
  Monoid.ext rfl

/-- cat.group.monoid step 4. With the same object nothing has changed. -/
theorem categoryRoundTrip {C : Type u} (K : Category.{v} C) (one : ∃! _ : C, True) (c : C) :
    @ofMonoid C (c ⟶ c) (arrows c) = K := by
  have all (a : C) : a = c := one.unique trivial trivial
  have hc : K.Hom = fun _ _ => K.Hom c c := by
    funext a b
    rw [all a, all b]
  rcases K with @⟨@⟨⟨Hom⟩, i, o⟩, l₁, l₂, l₃⟩
  change Hom = fun _ _ => Hom c c at hc
  obtain ⟨A, hA⟩ : ∃ A, A = Hom c c := ⟨_, rfl⟩
  rw [← hA] at hc
  subst hc
  obtain ⟨i₀, rfl⟩ : ∃ i₀ : A, i = fun _ => i₀ := ⟨i c, funext fun a => by rw [all a]⟩
  obtain ⟨o₀, rfl⟩ : ∃ o₀ : A → A → A, @o = fun {_ _ _} f g => o₀ f g :=
    ⟨@o c c c, by funext a b d; rw [all a, all b, all d]⟩
  rfl

/-- Exactly one object, as the prose says it. -/
def OneObjectOnly (C : Type u) : Prop := ∃! _ : C, True

theorem OneObjectOnly.eq {C : Type u} (h : OneObjectOnly C) (a b : C) : a = b :=
  ExistsUnique.unique h trivial trivial

variable {P M}

/-- cat.group.monoid step 4. `c ↦ p`, `f ↦ f`. The ends of `f` equal `c`, and `eqToHom` records this
and nothing else. -/
@[reducible] def rename {C : Type u'} [Category.{v} C] (one : OneObjectOnly C) (c : C) (p : P) :
    @Functor C _ P (@ofMonoid P (c ⟶ c) (arrows c)) :=
  letI := @ofMonoid P (c ⟶ c) (arrows c)
  { obj := fun _ => p
    map := fun {a b} f => (eqToHom (one.eq c a) ≫ f ≫ eqToHom (one.eq b c) : c ⟶ c)
    map_id := fun a => by
      cases one.eq c a
      exact (Category.id_comp _).trans (Category.id_comp _)
    map_comp := fun {a b d} f g => by
      cases one.eq c a
      cases one.eq c b
      cases one.eq c d
      change 𝟙 c ≫ (f ≫ g) ≫ 𝟙 c = (𝟙 c ≫ f ≫ 𝟙 c) ≫ (𝟙 c ≫ g ≫ 𝟙 c)
      simp only [Category.id_comp, Category.comp_id] }

/-- cat.group.monoid step 4. `p ↦ c`, `f ↦ f`, the other way. -/
@[reducible] def renameBack {C : Type u'} [Category.{v} C] (c : C) (P : Type u) :
    @Functor P (@ofMonoid P (c ⟶ c) (arrows c)) C _ :=
  letI := @ofMonoid P (c ⟶ c) (arrows c)
  { obj := fun _ => c
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- cat.group.monoid step 4. Both composites of the two functors are identity functors. -/
theorem renameRoundTrips {C : Type u'} [Category.{v} C] (one : OneObjectOnly C) (c : C)
    (oneP : OneObjectOnly P) (p : P) :
    letI := @ofMonoid P (c ⟶ c) (arrows c)
    (∀ f : c ⟶ c, (rename one c p).map f = f) ∧
    rename one c p ⋙ renameBack c P = 𝟭 C ∧ renameBack c P ⋙ rename one c p = 𝟭 P := by
  let := @ofMonoid P (c ⟶ c) (arrows c)
  have same (f : c ⟶ c) : (rename one c p).map f = f :=
    (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨same, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun a => one.eq c a) fun a b f => ?_
    rfl
  · refine CategoryTheory.Functor.ext (fun a => oneP.eq p a) fun a b f => ?_
    cases oneP.eq p a
    cases oneP.eq p b
    refine (same f).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- cat.group.monoid step 5. The other order is the opposite, and the orders agree exactly when the
monoid is commutative. -/
theorem otherOrder (P : Type u) (M : Type w) [Monoid M] (p : P) :
    ofMonoidReversed P M = opposite (ofMonoid P M) ∧
    (∀ a b : M, (ofMonoidReversed P M).comp (X := p) (Y := p) (Z := p) b a = b * a) ∧
    ((ofMonoid P M).id p = (1 : M) ∧ (ofMonoidReversed P M).id p = (1 : M)) ∧
    ((∀ a b : M, (ofMonoid P M).comp (X := p) (Y := p) (Z := p) b a =
        (ofMonoidReversed P M).comp (X := p) (Y := p) (Z := p) b a) ↔ ∀ a b : M, a * b = b * a) :=
  ⟨rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, Iff.rfl⟩

/-- cat.group.monoid, all four parts. -/
theorem monoidsAreOneObjectCategories :
    (∀ (P : Type u) (p : P) (M : Type w) [Monoid M],
      ((ofMonoid P M).Hom p p = M ∧ (ofMonoid P M).id p = (1 : M) ∧
        ∀ a b : M, (ofMonoid P M).comp (X := p) (Y := p) (Z := p) b a = a * b) ∧
      @arrows P (ofMonoid P M) p = (inferInstance : Monoid M)) ∧
    (∀ (C : Type u') [Category.{v} C], OneObjectOnly C → ∀ c : C,
      (∀ a b : C, (a ⟶ b) → a = c ∧ b = c) ∧
      ((arrows c).one = 𝟙 c ∧ ∀ g f : c ⟶ c, (arrows c).mul g f = f ≫ g)) ∧
    (∀ (C : Type u') [Category.{v} C] (one : OneObjectOnly C) (c : C) (P : Type u)
      (_ : OneObjectOnly P) (p : P), letI := @ofMonoid P (c ⟶ c) (arrows c)
      (∀ f : c ⟶ c, (rename one c p).map f = f) ∧
      rename one c p ⋙ renameBack c P = 𝟭 C ∧ renameBack c P ⋙ rename one c p = 𝟭 P) ∧
    (∀ (C : Type u') (K : Category.{v} C), OneObjectOnly C → ∀ c : C,
      @ofMonoid C (c ⟶ c) (arrows c) = K) ∧
    (∀ (P : Type u) (p : P) (M : Type w) [Monoid M],
      ofMonoidReversed P M = opposite (ofMonoid P M) ∧
      ((∀ a b : M, (ofMonoid P M).comp (X := p) (Y := p) (Z := p) b a =
        (ofMonoidReversed P M).comp (X := p) (Y := p) (Z := p) b a) ↔ ∀ a b : M, a * b = b * a)) :=
  ⟨fun P p M _ => ⟨⟨rfl, rfl, fun _ _ => rfl⟩, monoidRoundTrip P M p⟩,
    fun _ _ one c => ⟨fun _ _ f => endsMatch one c f, rfl, fun _ _ => rfl⟩,
    fun _ _ one c _ oneP p => renameRoundTrips one c oneP p,
    fun _ K one c => categoryRoundTrip K one c,
    fun P p M _ => ⟨(otherOrder P M p).1, (otherOrder P M p).2.2.2⟩⟩

/-- x.cat.group.one-object.solution. (a) `a ∘ b = a * b` and (b) `a ∘ b = b * a` satisfy the axioms.
Every product is again an element of `M`, so the ends need no check. -/
theorem solution (M : Type w) [Monoid M] :
    (∀ o : M → M → M, (∀ a b, o a b = a * b) →
      (∀ a b c, o a (o b c) = o (o a b) c) ∧ ∀ a, o 1 a = a ∧ o a 1 = a) ∧
    (∀ o : M → M → M, (∀ a b, o a b = b * a) →
      (∀ a b c, o a (o b c) = o (o a b) c) ∧ ∀ a, o 1 a = a ∧ o a 1 = a) := by
  refine ⟨fun o h => ⟨fun a b c => ?_, fun a => ?_⟩, fun o h => ⟨fun a b c => ?_, fun a => ?_⟩⟩
  · rw [h b c, h a, h a b, h]
    exact (mul_assoc a b c).symm
  · exact ⟨(h 1 a).trans (one_mul a), (h a 1).trans (mul_one a)⟩
  · calc
      o a (o b c) = (c * b) * a := by rw [h b c, h a]
      _ = c * (b * a) := mul_assoc c b a
      _ = o (o a b) c := by rw [h a b, h]
  · exact ⟨(h 1 a).trans (mul_one a), (h a 1).trans (one_mul a)⟩

end Monoid

/-! ### cat.group.invertible -/

/-- The monoid is a group: some group structure has it as underlying monoid. -/
def IsAGroup {M : Type w} (m : Monoid M) : Prop := ∃ G : Group M, G.toMonoid = m

/-- cat.group.invertible step 2. A group is a monoid in which every element has an inverse. -/
theorem isAGroup_iff {M : Type w} (m : Monoid M) :
    IsAGroup m ↔ ∀ a : M, ∃ b : M, b * a = 1 ∧ a * b = 1 := by
  constructor
  · rintro ⟨G, rfl⟩ a
    exact ⟨a⁻¹, inv_mul_cancel a, mul_inv_cancel a⟩
  · intro h
    choose i hi using h
    exact ⟨{ m with inv := i, inv_mul_cancel := fun a => (hi a).1 }, rfl⟩

/-- cat.group.invertible step 1. The same two equations, read for arrows and for elements. -/
theorem inverseArrowIffElement {C : Type u} [Category.{v} C] (c : C) (f : c ⟶ c) :
    letI := arrows c
    (∀ g : c ⟶ c, (f ≫ g = 𝟙 c ∧ g ≫ f = 𝟙 c) ↔ (g * f = 1 ∧ f * g = 1)) ∧
    (IsIso f ↔ ∃ g : c ⟶ c, g * f = 1 ∧ f * g = 1) :=
  ⟨fun _ => Iff.rfl, ⟨fun h => h.out, fun h => ⟨h⟩⟩⟩

/-- cat.group.invertible step 2. All arrows at once. -/
theorem groupIffAllIso {C : Type u} [Category.{v} C] (one : OneObjectOnly C) (c : C) :
    IsAGroup (arrows c) ↔ ∀ (a b : C) (f : a ⟶ b), IsIso f := by
  rw [isAGroup_iff]
  constructor
  · intro h a b f
    cases one.eq c a
    cases one.eq c b
    exact (inverseArrowIffElement c f).2.2 (h f)
  · exact fun h f => (inverseArrowIffElement c f).2.1 (h c c f)

/-- cat.group.invertible, both parts. In part 1 the inverse element is the inverse arrow. -/
theorem groupsAreInvertible :
    (∀ (C : Type u) [Category.{v} C] (_ : OneObjectOnly C) (c : C),
      (IsAGroup (arrows c) ↔ ∀ (a b : C) (f : a ⟶ b), IsIso f) ∧
      ∀ G : Group (c ⟶ c), G.toMonoid = arrows c → ∀ (f : c ⟶ c) [IsIso f], f⁻¹ = inv f) ∧
    (∀ (P : Type u) (_ : OneObjectOnly P) (M : Type w) (m : Monoid M),
      IsAGroup m ↔ ∀ (a b : P) (f : @Quiver.Hom P (ofMonoid P M).toQuiver a b),
        @IsIso P (ofMonoid P M) a b f) := by
  refine ⟨fun C _ one c => ⟨groupIffAllIso one c, ?_⟩, fun P one M m => ?_⟩
  · intro G hG f _
    have e : f⁻¹ * f = 1 := inv_mul_cancel f
    have e' : f ≫ f⁻¹ = 𝟙 c := by
      have hm : ∀ g h : c ⟶ c, g * h = h ≫ g := fun g h => congrArg (fun m => m.mul g h) hG
      have h1 : (1 : c ⟶ c) = 𝟙 c := congrArg (fun m : Monoid (c ⟶ c) => m.one) hG
      rw [← hm, e, h1]
    exact (IsIso.eq_inv_of_hom_inv_id e')
  · let := ofMonoid P M
    obtain ⟨p, _⟩ := id one
    have back : @arrows P (ofMonoid P M) p = m := monoidRoundTrip P M p
    have h := groupIffAllIso one p
    rw [back] at h
    exact h

/-! ### cat.group.composition-is-data -/

/-- Two different arrows `1` and `a`. -/
inductive Two | one | a
  deriving DecidableEq

/-- The composites, with `x` for the composite of `a` with itself. First factor: the later arrow. -/
def Two.table (x : Two) : Two → Two → Two
  | one, g => g
  | a, one => a
  | a, a => x

/-- cat.group.composition-is-data.witness step 1. Every other composite is forced. -/
theorem forced (o : Two → Two → Two) (l : ∀ g, o .one g = g) (r : ∀ g, o g .one = g) :
    o = Two.table (o .a .a) := by
  funext g h
  cases g
  · exact l h
  · cases h
    · exact r .a
    · rfl

/-- The numbers that the arrows are read as: `1` for `1` and `k` for `a`. -/
def Two.read (k : ℤ) : Two → ℤ
  | one => 1
  | a => k

/-- cat.group.composition-is-data.witness step 2. The table is multiplication of numbers, so it is a
monoid. -/
@[reducible] def numbers (k : ℤ) (x : Two) (hk : k ≠ 1) (h : k * k = Two.read k x) : Monoid Two :=
  have inj : Function.Injective (Two.read k) := by
    rintro (_ | _) (_ | _) e
    · rfl
    · exact absurd e.symm hk
    · exact absurd e hk
    · rfl
  have mul : ∀ f g, Two.read k (Two.table x f g) = Two.read k f * Two.read k g := by
    rintro (_ | _) (_ | _)
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact h.symm
  { one := .one
    mul := Two.table x
    mul_assoc := fun f g h => inj (by
      change Two.read k (Two.table x (Two.table x f g) h) =
        Two.read k (Two.table x f (Two.table x g h))
      rw [mul, mul, mul, mul, mul_assoc])
    one_mul := fun f => inj ((mul _ _).trans (one_mul _))
    mul_one := fun f => inj ((mul _ _).trans (mul_one _)) }

/-- `a ∘ a = 1`, read as `-1`. -/
@[reducible] def flip : Monoid Two := numbers (-1) .one (by decide) rfl
/-- `a ∘ a = a`, read as `0`. -/
@[reducible] def stay : Monoid Two := numbers 0 .a (by decide) rfl

/-- cat.group.composition-is-data.witness step 3. With `a ∘ a = 1` every arrow is its own inverse. -/
theorem flipIso (P : Type u) (q r : P) (f : Two) : @IsIso P (@ofMonoid P Two flip) q r f := by
  let := @ofMonoid P Two flip
  refine ⟨f, ?_⟩
  cases f <;> exact ⟨rfl, rfl⟩

/-- cat.group.composition-is-data.witness step 3. With `a ∘ a = a` no composite with `a` is `1`. -/
theorem stayNoInverse (P : Type u) (p : P) :
    (∀ g : Two, (@ofMonoid P Two stay).comp (X := p) (Y := p) (Z := p) Two.a g ≠ Two.one) ∧
    ¬ @IsIso P (@ofMonoid P Two stay) p p Two.a := by
  have no (g : Two) :
      (@ofMonoid P Two stay).comp (X := p) (Y := p) (Z := p) Two.a g ≠ Two.one := by
    cases g <;> exact Two.noConfusion
  let := @ofMonoid P Two stay
  refine ⟨no, ?_⟩
  rintro ⟨g, h, _⟩
  exact no g h

/-- cat.group.composition-is-data.witness steps 1–3. Two categories with the same object, arrows,
ends and identity arrow. In the first every arrow is an isomorphism, and in the second `a` is not. -/
theorem compositionIsData (P : Type u) (p : P) :
    let K := @ofMonoid P Two flip
    let L := @ofMonoid P Two stay
    (∀ o : Two → Two → Two, (∀ g, o .one g = g) → (∀ g, o g .one = g) →
      o = Two.table (o .a .a)) ∧
    K.toQuiver = L.toQuiver ∧ (∀ q, K.id q = L.id q) ∧
    K.comp (X := p) (Y := p) (Z := p) Two.a Two.a = Two.one ∧
    L.comp (X := p) (Y := p) (Z := p) Two.a Two.a = Two.a ∧
    (∀ (q r : P) (f : K.Hom q r), @IsIso P K q r f) ∧
    (∀ g : Two, L.comp (X := p) (Y := p) (Z := p) Two.a g ≠ Two.one) ∧
    ¬ @IsIso P L p p Two.a :=
  ⟨forced, rfl, fun _ => rfl, rfl, rfl, flipIso P, (stayNoInverse P p).1, (stayNoInverse P p).2⟩

/-- cat.group.composition-is-data. The claim fails over any one object. -/
theorem compositionNotDetermined (P : Type u) (p : P) :
    ¬ ∀ K L : Category.{0} P, ∀ _ : K.toQuiver = L.toQuiver,
      (∀ q, HEq (K.id q) (L.id q)) → K = L := by
  intro h
  have w := (compositionIsData P p).2
  have e := h _ _ w.1 fun q => heq_of_eq (w.2.1 q)
  have hi : @IsIso P (@ofMonoid P Two flip) p p Two.a := w.2.2.2.2.1 p p Two.a
  have key : ∀ (K : Category.{0} P), @ofMonoid P Two flip = K →
      ∃ g : K.Hom p p, HEq (K.comp (X := p) (Y := p) (Z := p) g g) (K.id p) ∧ HEq g Two.a := by
    rintro _ rfl
    exact ⟨Two.a, HEq.rfl, HEq.rfl⟩
  obtain ⟨g, hg, ha⟩ := key _ e
  cases ha
  exact w.2.2.2.2.2.1 Two.a (eq_of_heq hg)

/-! ### cat.group.one-arrow -/

/-- Exactly one object and exactly one arrow, with its ends. -/
def OneArrowOnly (C : Type u) [Category.{v} C] : Prop :=
  OneObjectOnly C ∧ ∃! _ : (Σ a b : C, a ⟶ b), True

/-- cat.group.one-arrow step 1. Parallel arrows are equal, since there is only one arrow. -/
theorem OneArrowOnly.eq {C : Type u} [Category.{v} C] (h : OneArrowOnly C) {a b : C}
    (f g : a ⟶ b) : f = g := by
  have e : (⟨a, b, f⟩ : Σ a b : C, a ⟶ b) = ⟨a, b, g⟩ := h.2.unique trivial trivial
  simpa using e

/-- cat.group.one-arrow step 2. Object and arrow are forced. -/
theorem atMostOneFunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (hD : OneArrowOnly D) (F G : C ⥤ D) : F = G :=
  CategoryTheory.Functor.ext (fun _ => hD.1.eq _ _) fun _ _ _ => hD.eq _ _

/-- cat.group.one-arrow step 3. Send everything to `d` and `𝟙 d`. -/
def toOne {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (d : D) : C ⥤ D where
  obj _ := d
  map _ := 𝟙 d
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 d)).symm

/-- cat.group.one-arrow step 5. The only possible composite. -/
@[reducible] def oneArrow (P : Type u) (U : Type w) (x : U) (h : ∀ y : U, y = x) :
    Category.{w} P where
  Hom _ _ := U
  id _ := x
  comp _ _ := x
  id_comp f := (h f).symm
  comp_id f := (h f).symm
  assoc _ _ _ := rfl

/-- cat.group.one-arrow, all three parts. -/
theorem oneArrowCategories :
    (∀ (C : Type u) [Category.{v} C], OneArrowOnly C → ∀ c : C,
      (∀ f : c ⟶ c, f = 𝟙 c) ∧ 𝟙 c ≫ 𝟙 c = 𝟙 c) ∧
    (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D],
      OneArrowOnly C → OneArrowOnly D →
      ∃ (F : C ⥤ D) (G : D ⥤ C), (∀ F', F' = F) ∧ (∀ G', G' = G) ∧ F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D) ∧
    (∀ (P : Type u) (U : Type w) (_ : OneObjectOnly P) (x : U) (h : ∀ y : U, y = x),
      @OneArrowOnly P (oneArrow P U x h)) := by
  refine ⟨fun C _ h c => ⟨fun f => h.eq f _, Category.id_comp _⟩, fun C _ D _ hC hD => ?_,
    fun P U one x h => ?_⟩
  · obtain ⟨c, _⟩ := hC.1
    obtain ⟨d, _⟩ := hD.1
    exact ⟨toOne d, toOne c, fun _ => atMostOneFunctor hD _ _, fun _ => atMostOneFunctor hC _ _,
      atMostOneFunctor hC _ _, atMostOneFunctor hD _ _⟩
  · let := oneArrow P U x h
    refine ⟨one, ?_⟩
    obtain ⟨p, _⟩ := id one
    refine ⟨⟨p, p, x⟩, trivial, ?_⟩
    rintro ⟨a, b, f⟩ _
    cases OneObjectOnly.eq one p a
    cases OneObjectOnly.eq one p b
    cases h f
    rfl

/-! ### cat.group.monoids -/

/-- cat.group.monoids. A map that respects products and sends the identity element to the identity
element. -/
structure MonoidMap (M : Type u) (N : Type v) [Monoid M] [Monoid N] where
  val : M → N
  product : ∀ x y, val (x * y) = val x * val y
  unit : val 1 = 1

theorem MonoidMap.ext {M : Type u} {N : Type v} [Monoid M] [Monoid N] {f g : MonoidMap M N}
    (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

section Monoids

variable {M : Type u} {N : Type v} {O : Type w} {Q : Type t}
  [Monoid M] [Monoid N] [Monoid O] [Monoid Q]

/-- cat.group.monoids steps 1–2. The composite `g ∘ f`. -/
def MonoidMap.after (g : MonoidMap N O) (f : MonoidMap M N) : MonoidMap M O where
  val x := g.val (f.val x)
  product x y := (congrArg g.val (f.product x y)).trans (g.product _ _)
  unit := (congrArg g.val f.unit).trans g.unit

/-- cat.group.monoids step 3. The identity map. -/
def MonoidMap.same (M : Type u) [Monoid M] : MonoidMap M M := ⟨fun x => x, fun _ _ => rfl, rfl⟩

/-- cat.group.monoids step 4. The laws, at each element. -/
theorem mapLaws (f : MonoidMap M N) (g : MonoidMap N O) (h : MonoidMap O Q) :
    h.after (g.after f) = (h.after g).after f ∧
    f.after (MonoidMap.same M) = f ∧ (MonoidMap.same N).after f = f :=
  ⟨MonoidMap.ext fun _ => rfl, MonoidMap.ext fun _ => rfl, MonoidMap.ext fun _ => rfl⟩

end Monoids

/-- cat.group.monoids step 5. Any choice of monoids `M i` and of homomorphisms between them that
contains identities and composites is a category. -/
@[reducible] def chosenMonoids {I : Type u} (M : I → Type w) [∀ i, Monoid (M i)]
    (chosen : ∀ i j, MonoidMap (M i) (M j) → Prop)
    (same : ∀ i, chosen i i (MonoidMap.same (M i)))
    (after : ∀ i j k g f, chosen i j f → chosen j k g → chosen i k (g.after f)) :
    Category.{w} I where
  Hom i j := {f : MonoidMap (M i) (M j) // chosen i j f}
  id i := ⟨MonoidMap.same (M i), same i⟩
  comp f g := ⟨g.1.after f.1, after _ _ _ _ _ f.2 g.2⟩
  id_comp f := Subtype.ext (mapLaws f.1 (MonoidMap.same _) (MonoidMap.same _)).2.1
  comp_id f := Subtype.ext (mapLaws f.1 (MonoidMap.same _) (MonoidMap.same _)).2.2
  assoc f g h := Subtype.ext (mapLaws f.1 g.1 h.1).1

/-- A monoid whose elements form a type of one fixed universe. -/
structure Mon : Type (w + 1) where
  carrier : Type w
  [monoid : Monoid carrier]

attribute [instance] Mon.monoid

/-- cat.group.monoids step 5. All monoids of one universe with all homomorphisms. -/
instance Mon.category : Category.{w} Mon.{w} where
  Hom M N := MonoidMap M.carrier N.carrier
  id M := MonoidMap.same M.carrier
  comp f g := g.after f
  id_comp f := (mapLaws f (MonoidMap.same _) (MonoidMap.same _)).2.1
  comp_id f := (mapLaws f (MonoidMap.same _) (MonoidMap.same _)).2.2
  assoc f g h := (mapLaws f g h).1

/-- cat.group.monoids, the example. The length of a word. -/
def length (A : Type u) : @MonoidMap (List A) (Multiplicative ℕ)
    { one := [], mul := (· ++ ·), mul_assoc := List.append_assoc, one_mul := List.nil_append,
      mul_one := List.append_nil } _ :=
  letI : Monoid (List A) :=
    { one := [], mul := (· ++ ·), mul_assoc := List.append_assoc, one_mul := List.nil_append,
      mul_one := List.append_nil }
  ⟨fun w => Multiplicative.ofAdd w.length, fun u v =>
    congrArg Multiplicative.ofAdd (List.length_append (as := u) (bs := v)), rfl⟩

/-! ### cat.group.nat-int. The sum is the operation, so both monoids are written multiplicatively
through `Multiplicative`. -/

open Multiplicative

/-- cat.group.nat-int step 1. The inclusion keeps sums and zero. -/
def inclusion : MonoidMap (Multiplicative ℕ) (Multiplicative ℤ) where
  val n := ofAdd ((toAdd n : ℕ) : ℤ)
  product x y := congrArg ofAdd (Int.natCast_add (toAdd x) (toAdd y))
  unit := rfl

/-- cat.group.nat-int step 2. Equal integers come from equal natural numbers. -/
theorem inclusionCancelLeft {M : Type u} [Monoid M] (g h : MonoidMap M (Multiplicative ℕ))
    (e : inclusion.after g = inclusion.after h) : g = h := by
  apply MonoidMap.ext
  intro m
  have em : ((toAdd (g.val m) : ℕ) : ℤ) = (toAdd (h.val m) : ℕ) :=
    congrArg (fun k : MonoidMap M (Multiplicative ℤ) => toAdd (k.val m)) e
  exact toAdd.injective (Int.ofNat.inj em)

/-- cat.group.nat-int step 3. The value at `-n` is determined by the value at `n`. -/
theorem inclusionCancelRight {M : Type u} [Monoid M] (g h : MonoidMap (Multiplicative ℤ) M)
    (e : g.after inclusion = h.after inclusion) : g = h := by
  have agree (n : ℕ) : g.val (ofAdd (n : ℤ)) = h.val (ofAdd (n : ℤ)) :=
    congrArg (fun k : MonoidMap (Multiplicative ℕ) M => k.val (ofAdd n)) e
  have negative (n : ℕ) : g.val (ofAdd (-(n : ℤ))) = h.val (ofAdd (-(n : ℤ))) := by
    have split : (1 : Multiplicative ℤ) = ofAdd (n : ℤ) * ofAdd (-(n : ℤ)) :=
      congrArg ofAdd (Int.add_right_neg (n : ℤ)).symm
    have join : ofAdd (-(n : ℤ)) * ofAdd (n : ℤ) = (1 : Multiplicative ℤ) :=
      congrArg ofAdd (Int.add_left_neg (n : ℤ))
    calc
      g.val (ofAdd (-(n : ℤ))) = g.val (ofAdd (-(n : ℤ))) * h.val 1 := by rw [h.unit, mul_one]
      _ = g.val (ofAdd (-(n : ℤ))) * (h.val (ofAdd (n : ℤ)) * h.val (ofAdd (-(n : ℤ)))) := by
        rw [split, h.product]
      _ = g.val (ofAdd (-(n : ℤ))) * (g.val (ofAdd (n : ℤ)) * h.val (ofAdd (-(n : ℤ)))) := by
        rw [agree n]
      _ = g.val 1 * h.val (ofAdd (-(n : ℤ))) := by rw [← mul_assoc, ← g.product, join]
      _ = h.val (ofAdd (-(n : ℤ))) := by rw [g.unit, one_mul]
  apply MonoidMap.ext
  intro k
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (toAdd k)
  · have hk : k = ofAdd (n : ℤ) := toAdd.injective hn
    rw [hk, agree n]
  · have hk : k = ofAdd (-(n : ℤ)) := toAdd.injective hn
    rw [hk, negative n]

/-- cat.group.nat-int step 4. `-1` is not a natural number. -/
theorem inclusionNotSurjective : ¬ Function.Surjective inclusion.val := by
  intro s
  obtain ⟨n, hn⟩ := s (ofAdd (-1))
  have e : ((toAdd n : ℕ) : ℤ) = -1 := congrArg toAdd hn
  have := Int.natCast_nonneg (toAdd n)
  rw [e] at this
  exact absurd this (by decide)

/-- cat.group.nat-int, all three parts, in the category of monoids. Parts 1 and 2 hold for monoids `M`
in every universe. -/
theorem natInt :
    (∀ (M : Type u) [Monoid M] (g h : MonoidMap M (Multiplicative ℕ)),
      inclusion.after g = inclusion.after h → g = h) ∧
    (∀ (M : Type u) [Monoid M] (g h : MonoidMap (Multiplicative ℤ) M),
      (∀ n : ℕ, g.val (ofAdd (n : ℤ)) = h.val (ofAdd (n : ℤ))) → g = h) ∧
    ¬ Function.Surjective inclusion.val ∧
    (let i : Mon.mk (Multiplicative ℕ) ⟶ Mon.mk (Multiplicative ℤ) := inclusion;
      Mono i ∧ Epi i ∧ ¬ IsIso i) := by
  refine ⟨fun _ _ => inclusionCancelLeft,
    fun _ _ g h e => inclusionCancelRight g h (MonoidMap.ext fun n => e (toAdd n)),
    inclusionNotSurjective, ⟨fun g h => inclusionCancelLeft g h⟩,
    ⟨fun g h => inclusionCancelRight g h⟩, ?_⟩
  rintro ⟨r, _, hr⟩
  apply inclusionNotSurjective
  intro k
  exact ⟨r.val k, congrArg
    (fun f : MonoidMap (Multiplicative ℤ) (Multiplicative ℤ) => f.val k) hr⟩

end Arche.Lessons.Category.OneObjectMonoids
