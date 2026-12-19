import Arche.Lessons.Category.Thin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
Categories built from sets with structure (issues 487 and 486). Conditions (I) and (II) of
cat.examples.concrete are the two fields of `IsConcrete`. `K.comp f g` is the prose `g ∘ f`.
Functions are composed and compared by hand. Mathlib's concrete categories are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ConcreteCategories

open CategoryTheory Arche.Lessons.Category.Thin

universe u v w t

/-- cat.examples.concrete. `U A` is the underlying set of `A`, and `Adm A B f` says that `f` is
admissible from `A` to `B`. The two fields are conditions (I) and (II). -/
structure IsConcrete {Ob : Type u} (U : Ob → Type v)
    (Adm : ∀ A B : Ob, (U A → U B) → Prop) : Prop where
  one : ∀ A, Adm A A (fun x => x)
  comp : ∀ A B C (f : U A → U B) (g : U B → U C), Adm A B f → Adm B C g → Adm A C (g ∘ f)

/-- cat.examples.concrete. The indices record the two ends of the triple (A, f, B). -/
structure Arrow {Ob : Type u} {U : Ob → Type v} (Adm : ∀ A B : Ob, (U A → U B) → Prop)
    (A B : Ob) : Type v where
  fn : U A → U B
  adm : Adm A B fn

variable {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}

/-- Triples with the same ends and the same function are equal. -/
theorem Arrow.eq {A B : Ob} {f g : Arrow Adm A B} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := funext h
  rfl

/-- cat.examples.concrete-laws.proof step 1. Conditions (I) and (II) supply the arrows. -/
theorem closure (K : IsConcrete U Adm) :
    (∀ A, ∃ i : Arrow Adm A A, ∀ x, i.fn x = x) ∧
    ∀ A B C (f : Arrow Adm A B) (g : Arrow Adm B C),
      ∃ k : Arrow Adm A C, ∀ x, k.fn x = g.fn (f.fn x) :=
  ⟨fun A => ⟨⟨_, K.one A⟩, fun _ => rfl⟩,
    fun A B C f g => ⟨⟨_, K.comp A B C f.fn g.fn f.adm g.adm⟩, fun _ => rfl⟩⟩

/-- cat.examples.concrete-laws.proof steps 1–3. Every law is checked at one element. -/
def cat (K : IsConcrete U Adm) : CatOn (Arrow Adm) where
  id A := ⟨_, K.one A⟩
  comp {A B C} f g := ⟨g.fn ∘ f.fn, K.comp A B C f.fn g.fn f.adm g.adm⟩
  id_comp f := Arrow.eq fun x => Eq.refl (f.fn x)
  comp_id f := Arrow.eq fun x => Eq.refl (f.fn x)
  assoc f g h := Arrow.eq fun x => Eq.refl (h.fn (g.fn (f.fn x)))

/-- cat.examples.concrete-laws.proof step 4. Forget the two ends. -/
def forget (K : IsConcrete U Adm) : @Functor Ob (cat K).toCategory (Type v) _ :=
  let _ := (cat K).toCategory
  { obj := U
    map := fun {A B} (f : Arrow Adm A B) => ↾f.fn
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- cat.examples.concrete-laws.proof steps 1–4. The category, the functor and faithfulness. -/
theorem laws {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}
    (K : IsConcrete U Adm) :
    ∃ C : CatOn (Arrow Adm),
      (∀ A x, (C.id A).fn x = x) ∧
      (∀ A B D (f : Arrow Adm A B) (g : Arrow Adm B D), (C.comp f g).fn = g.fn ∘ f.fn) ∧
      (letI := C.toCategory
        ∃ F : Ob ⥤ Type v, (∀ A, F.obj A = U A) ∧
          (∀ (A B : Ob) (f : A ⟶ B), HEq (F.map f) (↾(Arrow.fn f))) ∧
          ∀ (A B : Ob) (f g : A ⟶ B), F.map f = F.map g → f = g) := by
  refine ⟨cat K, fun _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  let _ := (cat K).toCategory
  refine ⟨forget K, fun _ => rfl, fun _ _ _ => HEq.rfl, ?_⟩
  intro A B f g h
  exact Arrow.eq fun x => congrArg (fun k : U A ⟶ U B => k x) h

/-- cat.examples.concrete, the last example. Over one-element sets, (I) is reflexivity and (II) is
transitivity of the relation. -/
theorem preorder_as_concrete {P : Type u} (r : P → P → Prop) :
    IsConcrete (fun _ : P => PUnit.{v + 1}) (fun a b _ => r a b) ↔
      (∀ a, r a a) ∧ ∀ a b c, r a b → r b c → r a c :=
  ⟨fun K => ⟨K.one, fun a b c h k => K.comp a b c id id h k⟩,
    fun h => ⟨h.1, fun a b c _ _ => h.2 a b c⟩⟩

section Operations

variable {Om : Type w} {I : Om → Type t}

/-- cat.examples.operations. Both sides of the condition are evaluated at one family. -/
def Preserves {X Y : Type*} (a : ∀ o, (I o → X) → X) (b : ∀ o, (I o → Y) → Y)
    (f : X → Y) : Prop :=
  ∀ (o : Om) (x : I o → X), f (a o x) = b o (fun i => f (x i))

/-- cat.examples.operations.proof step 1. -/
theorem preserves_id {X : Type*} (a : ∀ o, (I o → X) → X) : Preserves a a (fun x => x) :=
  fun _ _ => rfl

/-- cat.examples.operations.proof step 2. Pass through `f`, then through `g`. -/
theorem preserves_comp {X Y Z : Type*} {a : ∀ o, (I o → X) → X} {b : ∀ o, (I o → Y) → Y}
    {c : ∀ o, (I o → Z) → Z} {f : X → Y} {g : Y → Z}
    (hf : Preserves a b f) (hg : Preserves b c g) : Preserves a c (g ∘ f) := by
  intro o x
  calc
    g (f (a o x)) = g (b o fun i => f (x i)) := congrArg g (hf o x)
    _ = c o fun i => g (f (x i)) := hg o fun i => f (x i)

/-- cat.examples.operations.proof steps 1–3. `Ob` with `U` and `op` is any choice of Ω-sets. -/
theorem operations {Om : Type w} {I : Om → Type t} :
    (∀ (X : Type v) (a : ∀ o, (I o → X) → X), Preserves a a (fun x => x)) ∧
    (∀ (X Y Z : Type v) (a : ∀ o, (I o → X) → X) (b : ∀ o, (I o → Y) → Y)
      (c : ∀ o, (I o → Z) → Z) (f : X → Y) (g : Y → Z),
      Preserves a b f → Preserves b c g → Preserves a c (g ∘ f)) ∧
    ∀ (Ob : Type u) (U : Ob → Type v) (op : ∀ A o, (I o → U A) → U A),
      IsConcrete U (fun A B => Preserves (op A) (op B)) :=
  ⟨fun _ => preserves_id, fun _ _ _ _ _ _ _ _ => preserves_comp,
    fun _ _ op => ⟨fun A => preserves_id (op A), fun _ _ _ _ _ => preserves_comp⟩⟩

/-- cat.examples.operations, remarks. A symbol with no places is a chosen element, no symbols give no
condition, and the empty set is an Ω-set exactly when every symbol has a place. -/
theorem operations_small :
    (∀ (X Y : Type v) (a : (Empty → X) → X) (b : (Empty → Y) → Y) (f : X → Y),
      (∀ x : Empty → X, f (a x) = b fun i => f (x i)) ↔ f (a Empty.elim) = b Empty.elim) ∧
    (IsEmpty Om → ∀ (X Y : Type v) (a : ∀ o, (I o → X) → X) (b : ∀ o, (I o → Y) → Y) (f : X → Y),
      Preserves a b f) ∧
    (∀ X : Type v, IsEmpty X → (Nonempty (∀ o, (I o → X) → X) ↔ ∀ o, Nonempty (I o))) := by
  refine ⟨?_, fun h _ _ _ _ _ o => h.elim o, ?_⟩
  · intro X Y a b f
    have one (Z : Type v) (x : Empty → Z) : x = Empty.elim := funext fun i => i.elim
    exact ⟨fun h => (h Empty.elim).trans (congrArg b (one Y _)), fun h x => by
      rw [one X x, h]; exact congrArg b (one Y _).symm⟩
  · intro X hX
    constructor
    · rintro ⟨a⟩ o
      by_contra h
      exact hX.false (a o fun i => (h ⟨i⟩).elim)
    · exact fun h => ⟨fun o x => (hX.false (x (h o).some)).elim⟩

end Operations

/-- cat.examples.pointed-sets. The two conditions, for any choice of pointed sets. -/
theorem pointed (U : Ob → Type v) (pt : ∀ A, U A) :
    IsConcrete U (fun A B f => f (pt A) = pt B) where
  one _ := rfl
  comp A B C f g hf hg := by
    calc
      g (f (pt A)) = g (pt B) := congrArg g hf
      _ = pt C := hg

/-- cat.examples.pointed-sets, the example: 8 functions, 4 of them pointed. -/
theorem pointed_count : Fintype.card (Fin 3 → Fin 2) = 8 ∧
    Fintype.card {f : Fin 3 → Fin 2 // f 0 = 0} = 4 := by decide

section Groups

variable {H : Ob → Type v}

/-- The product rule for a function between two of the groups. -/
def Hom [∀ i, Group (H i)] (i j : Ob) (f : H i → H j) : Prop := ∀ a b, f (a * b) = f a * f b

/-- cat.examples.choices-of-groups, choice 1. Only the identity of each group. -/
inductive OnlyId : ∀ i j : Ob, (H i → H j) → Prop
  | refl (i : Ob) : OnlyId i i (fun x => x)

/-- cat.examples.choices-of-groups, choice 2. Bijective homomorphisms. -/
def Iso [∀ i, Group (H i)] (i j : Ob) (f : H i → H j) : Prop := Hom i j f ∧ Function.Bijective f

/-- cat.examples.choices-of-groups.proof step 2, choice 1. -/
theorem onlyId_concrete : IsConcrete H (OnlyId (H := H)) where
  one := OnlyId.refl
  comp := by
    intro A B C f g hf hg
    cases hf
    cases hg
    exact OnlyId.refl A

/-- cat.examples.choices-of-groups.proof step 2, choice 3. -/
theorem hom_concrete [∀ i, Group (H i)] : IsConcrete H (Hom (H := H)) where
  one _ _ _ := rfl
  comp _ _ _ f g hf hg a b := by
    calc
      g (f (a * b)) = g (f a * f b) := congrArg g (hf a b)
      _ = g (f a) * g (f b) := hg _ _

/-- cat.examples.choices-of-groups.proof step 2, choice 2. The inverse of the composite is named. -/
theorem iso_concrete [∀ i, Group (H i)] : IsConcrete H (Iso (H := H)) where
  one i := ⟨hom_concrete.one i, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  comp A B C f g := by
    rintro ⟨hf, bf⟩ ⟨hg, bg⟩
    obtain ⟨f', lf, rf⟩ := Function.bijective_iff_has_inverse.mp bf
    obtain ⟨g', lg, rg⟩ := Function.bijective_iff_has_inverse.mp bg
    refine ⟨hom_concrete.comp A B C f g hf hg,
      Function.bijective_iff_has_inverse.mpr ⟨f' ∘ g', ?_, ?_⟩⟩
    · intro x
      change f' (g' (g (f x))) = x
      rw [lg, lf]
    · intro z
      change g (f (f' (g' z))) = z
      rw [rf, rg]

/-- cat.examples.choices-of-groups.proof steps 1–4. `H` is any family of groups. An index stands for
one group of the collection. -/
theorem choices_of_groups (Ob : Type u) (H : Ob → Type v) [∀ i, Group (H i)] :
    (IsConcrete H (OnlyId (H := H)) ∧ IsConcrete H (Iso (H := H)) ∧
      IsConcrete H (Hom (H := H))) ∧
    (∀ i j, Nonempty (Arrow (OnlyId (H := H)) i j) ↔ i = j) ∧
    (∀ i j, Nonempty (Arrow (Iso (H := H)) i j) ↔ Nonempty (H i ≃* H j)) ∧
    (∀ i j, Hom i j (fun _ : H i => (1 : H j))) ∧
    (Nonempty Ob → ¬ IsConcrete H (fun i j f => Hom i j f ∧ ¬ Iso i j f)) := by
  refine ⟨⟨onlyId_concrete, iso_concrete, hom_concrete⟩, ?_, ?_, ?_, ?_⟩
  · refine fun i j => ⟨?_, ?_⟩
    · rintro ⟨⟨_, h⟩⟩
      cases h
      rfl
    · rintro rfl
      exact ⟨⟨_, .refl i⟩⟩
  · refine fun i j => ⟨?_, ?_⟩
    · rintro ⟨⟨f, hf, bf⟩⟩
      obtain ⟨f', l, r⟩ := Function.bijective_iff_has_inverse.mp bf
      exact ⟨⟨⟨f, f', l, r⟩, hf⟩⟩
    · rintro ⟨e⟩
      exact ⟨⟨e, e.map_mul, e.bijective⟩⟩
  · intro i j a b
    exact (one_mul (1 : H j)).symm
  · rintro ⟨i⟩ K
    exact (K.one i).2 (iso_concrete.one i)

/-- cat.examples.choices-of-groups.proof, the example. Squares separate the two groups with four
elements. -/
theorem four_elements :
    Fintype.card (Multiplicative (ZMod 4)) = 4 ∧
    Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have big : ∃ x : Multiplicative (ZMod 4), x * x ≠ 1 := ⟨.ofAdd 1, by decide⟩
  have small : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := big
  apply hx
  apply e.injective
  rw [e.map_mul, small, e.map_one]

end Groups

end Arche.Lessons.Category.ConcreteCategories
