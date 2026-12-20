import Arche.Lessons.Category.ConcreteCategories
import Mathlib.Order.Atoms
import Mathlib.Order.Bounds.Image
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Preorders, partial orders, rings, Boolean algebras, metric spaces, sentences under entailment and
finite sets as categories (issue 486). Conditions (I) and (II) are checked by hand. Mathlib's
categories `Preord`, `RingCat`, `BoolAlg` and `FintypeCat`, and its lemmas on composites of monotone
maps, ring homomorphisms and bounded lattice homomorphisms, are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.StructuredCategories

open Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories

universe u v w

/-- cat.examples.monotone-maps. -/
def Mono {P Q : Type*} (r : P → P → Prop) (s : Q → Q → Prop) (f : P → Q) : Prop :=
  ∀ a b, r a b → s (f a) (f b)

/-- cat.examples.orders.proof step 1. No law of the relation is used. -/
theorem mono_id {P : Type*} (r : P → P → Prop) : Mono r r (fun x => x) := fun _ _ h => h

/-- cat.examples.orders.proof step 2. Carry the inequality along by `f` and then by `g`. -/
theorem mono_comp {P Q S : Type*} {r : P → P → Prop} {s : Q → Q → Prop} {t : S → S → Prop}
    {f : P → Q} {g : Q → S} (hf : Mono r s f) (hg : Mono s t g) : Mono r t (g ∘ f) := by
  intro a b h
  have first : s (f a) (f b) := hf a b h
  exact hg (f a) (f b) first

/-- A type with a preorder, as an object. -/
structure Pre : Type (v + 1) where
  carrier : Type v
  rel : carrier → carrier → Prop
  refl : ∀ a, rel a a
  trans : ∀ a b c, rel a b → rel b c → rel a c

/-- cat.examples.orders. The preorder of `P` is a partial order. -/
def Pre.IsPartial (P : Pre.{v}) : Prop := ∀ a b, P.rel a b → P.rel b a → a = b

/-- cat.examples.orders.proof steps 1–3. Part 2 for selected monotone maps and for all of them, and
part 3 for the partial orders with the same maps. -/
theorem orders :
    (∀ P : Pre.{v}, Mono P.rel P.rel (fun x => x)) ∧
    (∀ (P Q S : Pre.{v}) (f : P.carrier → Q.carrier) (g : Q.carrier → S.carrier),
      Mono P.rel Q.rel f → Mono Q.rel S.rel g → Mono P.rel S.rel (g ∘ f)) ∧
    (∀ (Ob : Type u) (P : Ob → Pre.{v})
      (Adm : ∀ A B, ((P A).carrier → (P B).carrier) → Prop),
      (∀ A B f, Adm A B f → Mono (P A).rel (P B).rel f) →
      (∀ A, Adm A A (fun x => x)) →
      (∀ A B C f g, Adm A B f → Adm B C g → Adm A C (g ∘ f)) →
      IsConcrete (fun A => (P A).carrier) Adm) ∧
    IsConcrete Pre.carrier.{v} (fun P Q => Mono P.rel Q.rel) ∧
    IsConcrete (fun P : {P : Pre.{v} // P.IsPartial} => P.1.carrier)
      (fun P Q => Mono P.1.rel Q.1.rel) :=
  ⟨fun P => mono_id P.rel, fun _ _ _ _ _ => mono_comp, fun _ _ _ _ one comp => ⟨one, comp⟩,
    ⟨fun P => mono_id P.rel, fun _ _ _ _ _ => mono_comp⟩,
    ⟨fun P => mono_id P.1.rel, fun _ _ _ _ _ => mono_comp⟩⟩

/-- cat.examples.monotone-maps, the example. Divisibility on the integers is a preorder and not a
partial order. The absolute value is monotone for it, and adding 1 is not. -/
theorem divisibility :
    ((∀ a : ℤ, a ∣ a) ∧ ∀ a b c : ℤ, a ∣ b → b ∣ c → a ∣ c) ∧
    ((1 : ℤ) ∣ -1 ∧ (-1 : ℤ) ∣ 1 ∧ (1 : ℤ) ≠ -1) ∧
    Mono (· ∣ · : ℤ → ℤ → Prop) (· ∣ · : ℕ → ℕ → Prop) Int.natAbs ∧
    ¬ Mono (· ∣ · : ℤ → ℤ → Prop) (· ∣ · : ℤ → ℤ → Prop) (· + 1) := by
  refine ⟨⟨dvd_refl, fun _ _ _ => dvd_trans⟩, by decide,
    fun a b h => Int.natAbs_dvd_natAbs.mpr h, fun h => ?_⟩
  exact absurd (h 1 2 (by decide)) (by decide)

section Algebra

/-- cat.examples.rings-and-boolean-algebras.proof step 1. Two symbols with two places, one with
none. -/
inductive RingSymbol : Type
  | add | mul | one

/-- The places of each symbol. -/
def RingSymbol.Places : RingSymbol → Type
  | .add => Bool
  | .mul => Bool
  | .one => Empty

/-- The operations of a ring. The places `false` and `true` are the left and the right factor. -/
def ringOps (R : Type v) [Ring R] : ∀ o : RingSymbol, (o.Places → R) → R
  | .add, x => x false + x true
  | .mul, x => x false * x true
  | .one, _ => 1

/-- cat.examples.rings-and-boolean-algebras, part 1. -/
structure RingMap {R S : Type v} [Ring R] [Ring S] (f : R → S) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  mul : ∀ a b, f (a * b) = f a * f b
  one : f 1 = 1

/-- The pair of two given elements, as a family. -/
def two {X : Type v} (a b : X) : Bool → X
  | false => a
  | true => b

/-- cat.examples.rings-and-boolean-algebras.proof step 1. Ring homomorphisms are the maps that
preserve the three operations. -/
theorem ringMap_iff {R S : Type v} [Ring R] [Ring S] (f : R → S) :
    RingMap f ↔ Preserves (ringOps R) (ringOps S) f := by
  constructor
  · intro h o x
    cases o with
    | add => exact h.add _ _
    | mul => exact h.mul _ _
    | one => exact h.one
  · exact fun h => ⟨fun a b => h .add (two a b), fun a b => h .mul (two a b), h .one Empty.elim⟩

/-- cat.examples.rings-and-boolean-algebras.proof step 2. Two symbols with two places, one with one
place and two with none. -/
inductive BoolSymbol : Type
  | meet | join | compl | bot | top

/-- The places of each symbol. -/
def BoolSymbol.Places : BoolSymbol → Type
  | .meet => Bool
  | .join => Bool
  | .compl => Unit
  | .bot => Empty
  | .top => Empty

/-- The operations of a Boolean algebra. -/
def boolOps (A : Type v) [BooleanAlgebra A] : ∀ o : BoolSymbol, (o.Places → A) → A
  | .meet, x => x false ⊓ x true
  | .join, x => x false ⊔ x true
  | .compl, x => (x ())ᶜ
  | .bot, _ => ⊥
  | .top, _ => ⊤

/-- cat.examples.rings-and-boolean-algebras, part 2. The two algebras may lie in different universes. -/
structure BoolMap {A : Type v} {B : Type w} [BooleanAlgebra A] [BooleanAlgebra B] (f : A → B) : Prop where
  meet : ∀ x y, f (x ⊓ y) = f x ⊓ f y
  join : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  compl : ∀ x, f xᶜ = (f x)ᶜ
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤

/-- cat.examples.rings-and-boolean-algebras.proof step 2. -/
theorem boolMap_iff {A B : Type v} [BooleanAlgebra A] [BooleanAlgebra B] (f : A → B) :
    BoolMap f ↔ Preserves (boolOps A) (boolOps B) f := by
  constructor
  · intro h o x
    cases o with
    | meet => exact h.meet _ _
    | join => exact h.join _ _
    | compl => exact h.compl _
    | bot => exact h.bot
    | top => exact h.top
  · exact fun h => ⟨fun a b => h .meet (two a b), fun a b => h .join (two a b),
      fun a => h .compl fun _ => a, h .bot Empty.elim, h .top Empty.elim⟩

/-- cat.examples.rings-and-boolean-algebras, part 3. The objects: bounds of all subsets exist, and
below every nonzero element there is an atom. -/
def CompleteAtomic (A : Type v) [BooleanAlgebra A] : Prop :=
  (∀ S : Set A, (∃ s, IsLUB S s) ∧ ∃ s, IsGLB S s) ∧
    ∀ x : A, x ≠ ⊥ → ∃ a, a ≤ x ∧ a ≠ ⊥ ∧ ∀ b, b ≠ ⊥ → b ≤ a → b = a

/-- cat.examples.rings-and-boolean-algebras, part 3. The arrows. `IsLUB S s` says `s = ⋁ S`, so the
second field says `f (⋁ S) = ⋁ f(S)`. -/
structure CompleteMap {A B : Type v} [BooleanAlgebra A] [BooleanAlgebra B] (f : A → B) : Prop where
  compl : ∀ x, f xᶜ = (f x)ᶜ
  join : ∀ (S : Set A) (s : A), IsLUB S s → IsLUB (f '' S) (f s)
  meet : ∀ (S : Set A) (s : A), IsGLB S s → IsGLB (f '' S) (f s)

variable {A B C : Type v} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]

/-- The image of the image: `g(f(S)) = (g ∘ f)(S)`. -/
theorem image_twice {X Y Z : Type*} (f : X → Y) (g : Y → Z) (S : Set X) :
    g '' (f '' S) = (g ∘ f) '' S := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

/-- cat.examples.rings-and-boolean-algebras.proof step 3, identity functions. -/
theorem completeMap_id : CompleteMap (fun x : A => x) := by
  have same (S : Set A) : (fun x : A => x) '' S = S := by
    ext z
    exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨z, h, rfl⟩⟩
  exact ⟨fun _ => rfl, fun S s h => by rw [same]; exact h, fun S s h => by rw [same]; exact h⟩

/-- cat.examples.rings-and-boolean-algebras.proof step 3. Apply the condition on `g` to `f(S)`. -/
theorem completeMap_comp {f : A → B} {g : B → C} (hf : CompleteMap f) (hg : CompleteMap g) :
    CompleteMap (g ∘ f) := by
  refine ⟨fun x => ?_, fun S s h => ?_, fun S s h => ?_⟩
  · calc
      g (f xᶜ) = g (f x)ᶜ := congrArg g (hf.compl x)
      _ = (g (f x))ᶜ := hg.compl _
  · rw [← image_twice]
    exact hg.join (f '' S) (f s) (hf.join S s h)
  · rw [← image_twice]
    exact hg.meet (f '' S) (f s) (hf.meet S s h)

/-- cat.examples.rings-and-boolean-algebras, last remark. Two-element sets and the empty set give the
conditions of part 2. -/
theorem completeMap_boolMap {f : A → B} (h : CompleteMap f) : BoolMap f := by
  have pair (x y : A) : f '' {x, y} = {f x, f y} := by
    ext z
    constructor
    · rintro ⟨_, rfl | rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨x, Or.inl rfl, rfl⟩, ⟨y, Or.inr rfl, rfl⟩]
  have none : f '' ∅ = ∅ := by
    ext z
    exact ⟨fun ⟨_, h, _⟩ => h.elim, False.elim⟩
  refine ⟨fun x y => ?_, fun x y => ?_, h.compl, ?_, ?_⟩
  · have m := h.meet {x, y} _ isGLB_pair
    rw [pair] at m
    exact m.unique isGLB_pair
  · have j := h.join {x, y} _ isLUB_pair
    rw [pair] at j
    exact j.unique isLUB_pair
  · have b := h.join ∅ ⊥ isLUB_empty
    rw [none] at b
    exact b.unique isLUB_empty
  · have t := h.meet ∅ ⊤ isGLB_empty
    rw [none] at t
    exact t.unique isGLB_empty

/-- cat.examples.rings-and-boolean-algebras.proof steps 1–3. Each family is any choice of objects of
the kind named. -/
theorem rings_and_boolean_algebras :
    (∀ (Ob : Type u) (R : Ob → Type v) [∀ A, Ring (R A)],
      IsConcrete R (fun _ _ f => RingMap f)) ∧
    (∀ (Ob : Type u) (A : Ob → Type v) [∀ i, BooleanAlgebra (A i)],
      IsConcrete A (fun _ _ f => BoolMap f)) ∧
    ∀ (Ob : Type u) (A : Ob → Type v) [∀ i, BooleanAlgebra (A i)], (∀ i, CompleteAtomic (A i)) →
      IsConcrete A (fun _ _ f => CompleteMap f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ob R _
    have K := operations.2.2 Ob R fun A => ringOps (R A)
    exact ⟨fun A => (ringMap_iff _).mpr (K.one A), fun A B C f g hf hg =>
      (ringMap_iff _).mpr (K.comp A B C f g ((ringMap_iff f).mp hf) ((ringMap_iff g).mp hg))⟩
  · intro Ob A _
    have K := operations.2.2 Ob A fun i => boolOps (A i)
    exact ⟨fun i => (boolMap_iff _).mpr (K.one i), fun i j k f g hf hg =>
      (boolMap_iff _).mpr (K.comp i j k f g ((boolMap_iff f).mp hf) ((boolMap_iff g).mp hg))⟩
  · intro Ob A _ _
    exact ⟨fun _ => completeMap_id, fun _ _ _ _ _ => completeMap_comp⟩

/-- cat.examples.rings-and-boolean-algebras, the examples: `x ↦ 3x` on ℤ/6, residue classes, and
preimages. -/
theorem ring_and_boolean_examples :
    ((∀ x y : ZMod 6, 3 * (x + y) = 3 * x + 3 * y) ∧ (∀ x y : ZMod 6, 3 * (x * y) = 3 * x * (3 * y)) ∧
      (3 * 1 : ZMod 6) = 3 ∧ ¬ RingMap (fun x : ZMod 6 => 3 * x)) ∧
    (∀ n : ℕ, RingMap (fun k : ℤ => (k : ZMod n))) ∧
    ∀ (X Y : Type v) (f : X → Y), BoolMap (fun V : Set Y => {x | f x ∈ V}) := by
  refine ⟨⟨by decide, by decide, by decide, fun h => absurd h.one (by decide)⟩,
    fun n => ⟨Int.cast_add, Int.cast_mul, Int.cast_one⟩, fun X Y f => ?_⟩
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

end Algebra

/-- cat.examples.metric-spaces. -/
def NonExpansive {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ dist x y

/-- cat.examples.metric-spaces.proof steps 1–3. The two inequalities are chained in step 2. -/
theorem metric_spaces :
    (∀ (X : Type v) [MetricSpace X], NonExpansive (fun x : X => x)) ∧
    (∀ (X Y Z : Type v) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] (f : X → Y) (g : Y → Z),
      NonExpansive f → NonExpansive g → NonExpansive (g ∘ f)) ∧
    ∀ (Ob : Type u) (X : Ob → Type v) [∀ A, MetricSpace (X A)],
      IsConcrete X (fun _ _ f => NonExpansive f) := by
  have one (X : Type v) [MetricSpace X] : NonExpansive (fun x : X => x) := fun _ _ => le_refl _
  have comp (X Y Z : Type v) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] (f : X → Y)
      (g : Y → Z) (hf : NonExpansive f) (hg : NonExpansive g) : NonExpansive (g ∘ f) := by
    intro x y
    calc
      dist (g (f x)) (g (f y)) ≤ dist (f x) (f y) := hg (f x) (f y)
      _ ≤ dist x y := hf x y
  exact ⟨one, comp, fun _ X _ => ⟨fun A => one (X A), fun A B C => comp (X A) (X B) (X C)⟩⟩

/-- cat.examples.metric-spaces, the example and the small case. -/
theorem metric_examples :
    NonExpansive (fun x : ℝ => x / 2) ∧ ¬ NonExpansive (fun x : ℝ => 2 * x) ∧
    ∀ (X Y : Type v) [MetricSpace X] [MetricSpace Y], (∀ a b : Y, a = b) →
      ∀ f : X → Y, NonExpansive f := by
  refine ⟨fun x y => ?_, fun h => ?_, fun X Y _ _ one f x y => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_two]
    linarith [abs_nonneg (x - y)]
  · have := h 1 0
    norm_num [Real.dist_eq] at this
  · rw [one (f x) (f y), dist_self]
    exact dist_nonneg

section Entailment

variable {M : Type v} {S : Type u}

/-- cat.examples.entailment. `truth m X` says that the sentence `X` is true in the structure `m`. -/
def Entails (truth : M → S → Prop) (X Y : S) : Prop := ∀ m, truth m X → truth m Y

/-- cat.examples.entailment.proof step 1. Entailment is inclusion of the sets of models. -/
theorem entails_iff (truth : M → S → Prop) (X Y : S) :
    Entails truth X Y ↔ {m | truth m X} ⊆ {m | truth m Y} := Iff.rfl

/-- cat.examples.entailment.proof step 2. -/
theorem entails_preorder (truth : M → S → Prop) :
    (∀ X, Entails truth X X) ∧
    ∀ X Y Z, Entails truth X Y → Entails truth Y Z → Entails truth X Z :=
  ⟨fun _ _ h => h, fun _ _ _ h k m hm => k m (h m hm)⟩

/-- cat.examples.entailment.proof steps 1–4. The last clause is part 3. -/
theorem entailment (truth : M → S → Prop) :
    ((∀ X, Entails truth X X) ∧
      ∀ X Y Z, Entails truth X Y → Entails truth Y Z → Entails truth X Z) ∧
    (∃ _ : CatOn (Arr (Entails truth)), ∀ X Y,
      (Nonempty (Arr (Entails truth) X Y) ↔ Entails truth X Y) ∧
      ∀ f g : Arr (Entails truth) X Y, f = g) ∧
    ∀ conj : S → S → S, (∀ m X Y, truth m (conj X Y) ↔ truth m X ∧ truth m Y) →
      (∀ X, X ≠ conj X X) →
      (∀ X, Entails truth X (conj X X) ∧ Entails truth (conj X X) X) ∧
      (Nonempty S → ¬ ∀ X Y, Entails truth X Y → Entails truth Y X → X = Y) := by
  have pre := entails_preorder truth
  refine ⟨pre, ?_, ?_⟩
  · obtain ⟨K, _⟩ := (thin (Entails truth)).1 pre.1 pre.2
    exact ⟨K, fun X Y => ⟨exists_arrow, ends⟩⟩
  · intro conj meaning differs
    have same (X : S) (m : M) : truth m (conj X X) ↔ truth m X :=
      (meaning m X X).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have both (X : S) : Entails truth X (conj X X) ∧ Entails truth (conj X X) X :=
      ⟨fun m => (same X m).mpr, fun m => (same X m).mp⟩
    exact ⟨both, fun ⟨X⟩ antisymmetric =>
      differs X (antisymmetric X (conj X X) (both X).1 (both X).2)⟩

/-- cat.examples.entailment, the remark in part 3. Sentences built from atomic ones by conjunction. -/
inductive Sentence (A : Type u) : Type u where
  | atom : A → Sentence A
  | conj : Sentence A → Sentence A → Sentence A

/-- The number of symbols, with one symbol for each atomic sentence and each conjunction sign. -/
def Sentence.length {A : Type u} : Sentence A → ℕ
  | atom _ => 1
  | conj X Y => X.length + 1 + Y.length

/-- cat.examples.entailment, the remark in part 3. `X ∧ Y` is longer than `X`, and so different. -/
theorem sentence_longer {A : Type u} (X Y : Sentence A) :
    X.length < (X.conj Y).length ∧ X ≠ X.conj Y := by
  have longer : X.length < (X.conj Y).length := by
    change X.length < X.length + 1 + Y.length
    omega
  exact ⟨longer, fun h => Nat.ne_of_lt longer (congrArg Sentence.length h)⟩

/-- cat.examples.entailment, the example. Structures have an element, and `F` is the predicate. -/
theorem all_entails_some :
    (∀ (D : Type v) (F : D → Prop), Nonempty D → (∀ x, F x) → ∃ x, F x) ∧
    ∃ F : Bool → Prop, (∃ x, F x) ∧ ¬ ∀ x, F x :=
  ⟨fun _ _ ⟨x⟩ h => ⟨x, h x⟩, fun b => b = true, ⟨true, rfl⟩, fun h => Bool.noConfusion (h false)⟩

end Entailment

/-- cat.examples.finite-sets. All functions between the chosen sets. The finite ordinal with `n`
elements is `Fin n`. -/
theorem finite_sets :
    (∀ (Ob : Type u) (U : Ob → Type v), IsConcrete U (fun _ _ _ => True)) ∧
    (∀ m n : ℕ, Fintype.card (Fin m → Fin n) = n ^ m) ∧
    (∀ n : ℕ, ∃! _f : Fin 0 → Fin n, True) ∧
    (∀ m : ℕ, 1 ≤ m → IsEmpty (Fin m → Fin 0)) ∧
    ∀ X : Type v, Finite X → ∃! n : ℕ, Nonempty (X ≃ Fin n) := by
  refine ⟨fun _ _ => ⟨fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩, fun m n => by simp,
    fun n => ⟨fun i => i.elim0, trivial, fun f _ => funext fun i => i.elim0⟩,
    fun m h => ⟨fun f => (f ⟨0, h⟩).elim0⟩, ?_⟩
  intro X _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨n, ⟨e⟩, ?_⟩
  rintro k ⟨e'⟩
  simpa using Fintype.card_congr (e'.symm.trans e)

end Arche.Lessons.Category.StructuredCategories
