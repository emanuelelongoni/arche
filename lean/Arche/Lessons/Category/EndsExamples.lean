import Arche.Lessons.Category.ComposedArrows
import Arche.Lessons.Category.ProductExamples
import Arche.Lessons.Category.SetQuotients
import Arche.Lessons.Category.TerminalObjects
import Mathlib.Topology.Category.TopCat.Basic

/-!
Initial and terminal objects in particular categories (issue 492). In Lean, `f ≫ g` is the prose
`g ∘ f`. The notions are `Universal.Initial`, `Universal.Terminal` and `Universal.Null`. The arrows are
written out. Mathlib's `IsInitial`, `IsTerminal`, zero objects, and its instances for the empty and the
one-point space, for the integers and for the Boolean algebra `Prop` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.EndsExamples

open CategoryTheory Arche.Lessons.Category.Universal Arche.Lessons.Category.Thin
open Arche.Lessons.Category.ConcreteCategories Arche.Lessons.Category.TerminalObjects
open StructuredCategories (Pre BoolMap Entails entails_preorder rings_and_boolean_algebras)
open ProductExamples (Pos ThinOb Sentences)
open SetsWithAction (IdemSet Commutes)
open SliceCategories (Ar Sq arrows)
open scoped Topology

universe u v w t

/-- Two initial objects are isomorphic, from the certificate of cat.quotients.initial-iso. -/
theorem initialIso {C : Type u} [Category.{v} C] {I J : C} (h : Initial I) (k : Initial J) :
    Nonempty (I ≅ J) := by
  have strong {A : C} (h : Initial A) : SetQuotients.Initial A := fun T => by
    obtain ⟨f, only⟩ := h T
    exact ⟨f, trivial, fun g _ => only g⟩
  exact ⟨(SetQuotients.initialIso (strong h) (strong k)).choose⟩

/-! ### Ordered sets, spaces and sets with an idempotent -/

section StructuredSets

/-- cat.ends-examples.structured-sets.proof step 1. The only function out of the empty set respects
each structure. The target lies in any universe. -/
theorem emptyFunction {K : Type u} (none : IsEmpty K) (X : Type w) :
    (∃ f : K → X, ∀ g : K → X, g = f) ∧ ∀ f : K → X,
      (∀ (r : K → K → Prop) (s : X → X → Prop), StructuredCategories.Mono r s f) ∧
      (∀ (_ : TopologicalSpace K) (_ : TopologicalSpace X), Continuous f) ∧
      ∀ (e : K → K) (d : X → X), Commutes e d f := by
  refine ⟨⟨fun k => none.elim k, fun g => funext fun k => none.elim k⟩, fun f => ⟨?_, ?_, ?_⟩⟩
  · exact fun r s a => none.elim a
  · intro _ _
    refine continuous_def.mpr fun V _ => ?_
    have image : f ⁻¹' V = ∅ := Set.ext fun k => none.elim k
    rw [image]
    exact isOpen_empty
  · exact fun e d => funext fun k => none.elim k

/-- cat.ends-examples.structured-sets.proof step 2. The only function into a set with one element
respects each structure. The source lies in any universe. -/
theorem constantFunction {K : Type u} {a : K} (one : ∀ x, x = a) (X : Type w) :
    (∃ c : X → K, ∀ g : X → K, g = c) ∧ ∀ c : X → K, (∀ x, c x = a) ∧
      (∀ (r : X → X → Prop) (s : K → K → Prop), (∀ b, s b b) → StructuredCategories.Mono r s c) ∧
      (∀ (_ : TopologicalSpace X) (_ : TopologicalSpace K), Continuous c) ∧
      ∀ (e : X → X) (d : K → K), Commutes e d c := by
  refine ⟨⟨fun _ => a, fun g => funext fun x => one _⟩, fun c => ⟨fun x => one _, ?_, ?_, ?_⟩⟩
  · intro r s refl x y _
    rw [one (c x), one (c y)]
    exact refl a
  · intro _ _
    refine continuous_def.mpr fun V _ => ?_
    -- The subset V is empty or all of K.
    by_cases ha : a ∈ V
    · have image : c ⁻¹' V = Set.univ := Set.eq_univ_of_forall fun x => by
        change c x ∈ V
        rwa [one (c x)]
      rw [image]
      exact isOpen_univ
    · have image : c ⁻¹' V = ∅ := Set.eq_empty_of_forall_notMem fun x hx => ha (by
        change c x ∈ V at hx
        rwa [one (c x)] at hx)
      rw [image]
      exact isOpen_empty
  · intro e d
    funext x
    exact (one _).trans (one _).symm

/-- cat.ends-examples.structured-sets.proof steps 1 to 4, for a category of sets with structure. `fn`
is the function under an arrow. The last two hypotheses are steps 1 and 2 for this structure. -/
theorem endsOf {C : Type u} [Category.{w} C] (U : C → Type v)
    (fn : ∀ {A B : C}, (A ⟶ B) → U A → U B)
    (same : ∀ {A B : C} (f g : A ⟶ B), (∀ x, fn f x = fn g x) → f = g)
    (one : ∀ (A : C) (x : U A), fn (𝟙 A) x = x)
    (comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : U A), fn (f ≫ g) x = fn g (fn f x))
    {O E : C} (hO : IsEmpty (U O)) {a : U E} (hE : ∀ x, x = a)
    (fromEmpty : ∀ K X : C, IsEmpty (U K) → Nonempty (K ⟶ X))
    (toOne : ∀ (K X : C) (b : U K), (∀ x, x = b) → Nonempty (X ⟶ K)) (K : C) :
    (Initial K ↔ IsEmpty (U K)) ∧ (Terminal K ↔ ∃ b : U K, ∀ x, x = b) := by
  refine ⟨⟨fun h => ?_, fun none X => ?_⟩, ⟨fun h => ?_, fun ⟨b, hb⟩ X => ?_⟩⟩
  · -- Step 3. An arrow to the object with no elements.
    obtain ⟨f, _⟩ := h O
    exact ⟨fun x => hO.false (fn f x)⟩
  · -- Step 1.
    obtain ⟨f⟩ := fromEmpty K X none
    exact ⟨f, fun g => same g f fun x => none.elim x⟩
  · -- Step 4. The composite K → E → K is the identity.
    obtain ⟨p, _⟩ := h E
    obtain ⟨q⟩ := toOne E K a hE
    have home : q ≫ p = 𝟙 K := sameInto h _ _
    refine ⟨fn p a, fun x => ?_⟩
    calc
      x = fn (𝟙 K) x := (one K x).symm
      _ = fn (q ≫ p) x := by rw [home]
      _ = fn p (fn q x) := comp q p x
      _ = fn p a := by rw [hE (fn q x)]
  · -- Step 2.
    obtain ⟨f⟩ := toOne K X b hb
    exact ⟨f, fun g => same g f fun x => (hb _).trans (hb _).symm⟩

/-- The preorder on a set in which every element precedes every other. -/
def full (X : Type v) : Pre.{v} := ⟨X, fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial⟩

theorem preEnds (K : Pre.{v}) :
    (Initial K ↔ IsEmpty K.carrier) ∧ (Terminal K ↔ ∃ b : K.carrier, ∀ x, x = b) :=
  endsOf (fun A : Pre.{v} => A.carrier) (fun f => Arrow.fn f) (fun _ _ h => Arrow.eq h)
    (fun _ _ => rfl) (fun f g x => Eq.refl (Arrow.fn g (Arrow.fn f x)))
    (O := full PEmpty) (E := full PUnit) (a := PUnit.unit)
    ⟨PEmpty.elim⟩ (fun _ => rfl)
    (fun A X none => by
      obtain ⟨⟨f, _⟩, respects⟩ := emptyFunction none X.carrier
      exact ⟨⟨f, (respects f).1 _ _⟩⟩)
    (fun A X b one => by
      obtain ⟨⟨f, _⟩, respects⟩ := constantFunction one X.carrier
      exact ⟨⟨f, (respects f).2.1 _ _ A.refl⟩⟩) K

/-- The function under a monotone map of partially ordered sets. -/
def posFn {A B : Pos.{v}} (f : A ⟶ B) : A.1.carrier → B.1.carrier :=
  Arrow.fn (Ob := Pos.{v}) (U := fun A => A.1.carrier)
    (Adm := fun P Q => StructuredCategories.Mono P.1.rel Q.1.rel) f

theorem posEnds (K : Pos.{v}) :
    (Initial K ↔ IsEmpty K.1.carrier) ∧ (Terminal K ↔ ∃ b : K.1.carrier, ∀ x, x = b) :=
  endsOf (fun A : Pos.{v} => A.1.carrier) (fun f => posFn f) (fun _ _ h => Arrow.eq (Ob := Pos.{v})
      (U := fun A => A.1.carrier) (Adm := fun P Q => StructuredCategories.Mono P.1.rel Q.1.rel) h)
    (fun _ _ => rfl) (fun f g x => Eq.refl (posFn g (posFn f x))) (O := ⟨full PEmpty, fun a => a.elim⟩)
    (E := ⟨full PUnit, fun _ _ _ _ => rfl⟩) (a := PUnit.unit)
    ⟨PEmpty.elim⟩ (fun _ => rfl)
    (fun A X none => by
      obtain ⟨⟨f, _⟩, respects⟩ := emptyFunction none X.1.carrier
      exact ⟨⟨f, (respects f).1 _ _⟩⟩)
    (fun A X b one => by
      obtain ⟨⟨f, _⟩, respects⟩ := constantFunction one X.1.carrier
      exact ⟨⟨f, (respects f).2.1 _ _ A.1.refl⟩⟩) K

theorem topEnds (K : TopCat.{v}) :
    (Initial K ↔ IsEmpty K) ∧ (Terminal K ↔ ∃ b : K, ∀ x, x = b) :=
  endsOf (fun A : TopCat.{v} => A) (fun f x => f x) (fun _ _ h => ConcreteCategory.hom_ext _ _ h)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (O := TopCat.of PEmpty) (E := TopCat.of PUnit)
    (a := PUnit.unit) ⟨PEmpty.elim⟩ (fun _ => rfl)
    (fun A X none => by
      obtain ⟨⟨f, _⟩, respects⟩ := emptyFunction none X
      exact ⟨TopCat.ofHom ⟨f, (respects f).2.1 _ _⟩⟩)
    (fun A X b one => by
      obtain ⟨⟨f, _⟩, respects⟩ := constantFunction one X
      exact ⟨TopCat.ofHom ⟨f, (respects f).2.2.1 _ _⟩⟩) K

theorem idemEnds (K : IdemSet.{v}) :
    (Initial K ↔ IsEmpty K.carrier) ∧ (Terminal K ↔ ∃ b : K.carrier, ∀ x, x = b) :=
  endsOf (fun A : IdemSet.{v} => A.carrier) (fun f => Arrow.fn f) (fun _ _ h => Arrow.eq h)
    (fun _ _ => rfl) (fun f g x => Eq.refl (Arrow.fn g (Arrow.fn f x))) (O := ⟨PEmpty, fun x => x, rfl⟩)
    (E := ⟨PUnit, fun x => x, rfl⟩) (a := PUnit.unit) ⟨PEmpty.elim⟩ (fun _ => rfl)
    (fun A X none => by
      obtain ⟨⟨f, _⟩, respects⟩ := emptyFunction none X.carrier
      exact ⟨⟨f, (respects f).2.2 _ _⟩⟩)
    (fun A X b one => by
      obtain ⟨⟨f, _⟩, respects⟩ := constantFunction one X.carrier
      exact ⟨⟨f, (respects f).2.2.2 _ _⟩⟩) K

/-- cat.ends-examples.structured-sets.proof, all steps, with the sentence that a set with no element or
one element carries one structure of each kind. Its first two clauses have test objects in any
universe. -/
theorem structuredSets :
    (∀ {K : Type u}, IsEmpty K → ∀ X : Type w, (∃ f : K → X, ∀ g : K → X, g = f) ∧ ∀ f : K → X,
      (∀ (r : K → K → Prop) (s : X → X → Prop), StructuredCategories.Mono r s f) ∧
      (∀ (_ : TopologicalSpace K) (_ : TopologicalSpace X), Continuous f) ∧
      ∀ (e : K → K) (d : X → X), Commutes e d f) ∧
    (∀ {K : Type u} {a : K}, (∀ x, x = a) → ∀ X : Type w,
      (∃ c : X → K, ∀ g : X → K, g = c) ∧ ∀ c : X → K, (∀ x, c x = a) ∧
      (∀ (r : X → X → Prop) (s : K → K → Prop), (∀ b, s b b) → StructuredCategories.Mono r s c) ∧
      (∀ (_ : TopologicalSpace X) (_ : TopologicalSpace K), Continuous c) ∧
      ∀ (e : X → X) (d : K → K), Commutes e d c) ∧
    (∀ K : Pre.{v}, (Initial K ↔ IsEmpty K.carrier) ∧ (Terminal K ↔ ∃ b : K.carrier, ∀ x, x = b)) ∧
    (∀ K : Pos.{v}, (Initial K ↔ IsEmpty K.1.carrier) ∧
      (Terminal K ↔ ∃ b : K.1.carrier, ∀ x, x = b)) ∧
    (∀ K : TopCat.{v}, (Initial K ↔ IsEmpty K) ∧ (Terminal K ↔ ∃ b : K, ∀ x, x = b)) ∧
    (∀ K : IdemSet.{v}, (Initial K ↔ IsEmpty K.carrier) ∧
      (Terminal K ↔ ∃ b : K.carrier, ∀ x, x = b)) ∧
    ∀ X : Type u, (∀ x y : X, x = y) →
      (∀ r s : X → X → Prop, (∀ x, r x x) → (∀ x, s x x) → r = s) ∧
      (∀ (T : TopologicalSpace X) (V : Set X), IsOpen[T] V ∧ (V = ∅ ∨ V = Set.univ)) ∧
      (∀ T S : TopologicalSpace X, T = S) ∧ ∀ e : X → X, e = fun x => x := by
  refine ⟨emptyFunction, constantFunction, preEnds, posEnds, topEnds, idemEnds, fun X all => ?_⟩
  have sets (V : Set X) : V = ∅ ∨ V = Set.univ := by
    rcases V.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact .inl h
    · exact .inr (Set.eq_univ_of_forall fun x => all a x ▸ ha)
  have opens (T : TopologicalSpace X) (V : Set X) : IsOpen[T] V := by
    rcases sets V with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ
  refine ⟨fun r s hr hs => ?_, fun T V => ⟨opens T V, sets V⟩, fun T S => ?_,
    fun e => funext fun x => all _ _⟩
  · funext x y
    obtain rfl := all x y
    exact propext ⟨fun _ => hs x, fun _ => hr x⟩
  · exact TopologicalSpace.ext (funext fun V => propext ⟨fun _ => opens S V, fun _ => opens T V⟩)

/-- cat.ends-examples.structured-sets.proof, the last paragraph. A point can go to any element of a
preorder or a space, and only to a fixed element of a set with an idempotent. -/
theorem whyThisRoute {E : Type u} {a : E} (one : ∀ x, x = a) (K : Type v) (k : K) :
    (∀ (r : E → E → Prop) (s : K → K → Prop), (∀ b, s b b) →
      StructuredCategories.Mono r s fun _ => k) ∧
    (∀ (_ : TopologicalSpace E) (_ : TopologicalSpace K), Continuous fun _ : E => k) ∧
    ∀ (e : E → E) (d : K → K) (j : E → K), Commutes e d j → d (j a) = j a := by
  refine ⟨fun _ _ refl _ _ _ => refl k, fun _ _ => continuous_const, fun e d j h => ?_⟩
  calc
    d (j a) = j (e a) := (congrFun h a).symm
    _ = j a := by rw [one (e a)]

end StructuredSets

/-! ### Preorders and sentences -/

section Preorders

variable {P : Type u} {r : P → P → Prop}

/-- cat.ends-examples.preorder.proof clause 1. There is never more than one arrow. -/
theorem minimum_iff (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (a : ThinOb hr ht) :
    (Initial a ↔ ∀ x, r a x) ∧ (Terminal a ↔ ∀ x, r x a) :=
  ⟨⟨fun h x => (h x).choose.holds, fun h x => ⟨⟨h x⟩, fun _ => ends _ _⟩⟩,
    ⟨fun h x => (h x).choose.holds, fun h x => ⟨⟨h x⟩, fun _ => ends _ _⟩⟩⟩

/-- cat.ends-examples.preorder.proof clause 2. -/
theorem outOfMaximum (ht : ∀ a b c, r a b → r b c → r a c) {m x : P} (max : ∀ y, r y m)
    (arrow : r m x) (y : P) : r y x := by
  have first : r y m := max y
  exact ht y m x first arrow

/-- cat.ends-examples.preorder.proof clause 5. `truth m X` says that `X` is true in the structure `m`.
Negation is used only for the converses. -/
theorem sentences {M : Type v} {S : Type u} (truth : M → S → Prop) :
    (∀ X : Sentences truth, (∀ m, ¬ truth m X) → Initial X) ∧
    (∀ X : Sentences truth, (∀ m, truth m X) → Terminal X) ∧
    ((∀ X : S, ∃ N : S, ∀ m, truth m N ↔ ¬ truth m X) →
      (∀ X : Sentences truth, Initial X → ∀ m, ¬ truth m X) ∧
      ∀ X : Sentences truth, Terminal X → ∀ m, truth m X) := by
  have min (X : Sentences truth) := minimum_iff (entails_preorder truth).1 (entails_preorder truth).2 X
  refine ⟨fun X h => (min X).1.mpr fun Y m hm => absurd hm (h m),
    fun X h => (min X).2.mpr fun Y m _ => h m, fun negation => ⟨fun X h m hm => ?_, fun X h m => ?_⟩⟩
  · obtain ⟨N, meaning⟩ := negation X
    have entails : Entails truth X N := (min X).1.mp h N
    exact (meaning m).mp (entails m hm) hm
  · obtain ⟨N, meaning⟩ := negation X
    have entails : Entails truth N X := (min X).2.mp h N
    by_contra no
    exact no (entails m ((meaning m).mpr no))

/-- The natural numbers with ≤, as a category. -/
abbrev Naturals : Type := ThinOb (r := fun a b : ℕ => a ≤ b) le_refl fun _ _ _ => le_trans

/-- The integers with ≤, as a category. -/
abbrev Wholes : Type := ThinOb (r := fun a b : ℤ => a ≤ b) le_refl fun _ _ _ => le_trans

/-- cat.ends-examples.preorder.proof clause 4. -/
theorem numbers :
    (∀ n : ℕ, (Initial (C := Naturals) n ↔ n = 0) ∧ ¬ Terminal (C := Naturals) n) ∧
    ∀ n : ℤ, ¬ Initial (C := Wholes) n ∧ ¬ Terminal (C := Wholes) n := by
  have naturals (n : ℕ) := minimum_iff (r := fun a b : ℕ => a ≤ b) le_refl (fun _ _ _ => le_trans) n
  have wholes (n : ℤ) := minimum_iff (r := fun a b : ℤ => a ≤ b) le_refl (fun _ _ _ => le_trans) n
  have zero : Initial (C := Naturals) (0 : ℕ) := (naturals 0).1.mpr Nat.zero_le
  refine ⟨fun n => ⟨⟨fun h => ?_, fun h => h ▸ zero⟩, fun h => ?_⟩, fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- By clause 3 there is no other initial object.
    exact le_antisymm ((naturals n).1.mp h (0 : ℕ)) ((naturals 0).1.mp zero n)
  · have above : n + 1 ≤ n := (naturals n).2.mp h (n + 1)
    exact absurd above (Nat.not_succ_le_self n)
  · have below : n ≤ n - 1 := (wholes n).1.mp h (n - 1)
    omega
  · have above : n + 1 ≤ n := (wholes n).2.mp h (n + 1)
    omega

/-- cat.ends-examples.preorder.proof, all clauses, and the remarks of the statement: divisibility, a
language with one sentence, and the two sentences with equality. -/
theorem preorder :
    (∀ {P : Type u} {r : P → P → Prop} (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c),
      (∀ a : ThinOb hr ht, (Initial a ↔ ∀ x, r a x) ∧ (Terminal a ↔ ∀ x, r x a)) ∧
      (∀ m x : ThinOb hr ht, (∀ y, r y m) → Nonempty (m ⟶ x) → ∀ y, r y x) ∧
      (∀ m x : ThinOb hr ht, Terminal m → Nonempty (m ⟶ x) → Terminal x) ∧
      ((∀ a b, r a b → r b a → a = b) → (∀ a b : ThinOb hr ht, Initial a → Initial b → a = b) ∧
        ∀ a b : ThinOb hr ht, Terminal a → Terminal b → a = b)) ∧
    ((∀ n : ℕ, (Initial (C := Naturals) n ↔ n = 0) ∧ ¬ Terminal (C := Naturals) n) ∧
      ∀ n : ℤ, ¬ Initial (C := Wholes) n ∧ ¬ Terminal (C := Wholes) n) ∧
    (∀ {M : Type v} {S : Type u} (truth : M → S → Prop),
      (∀ X : Sentences truth, (∀ m, ¬ truth m X) → Initial X) ∧
      (∀ X : Sentences truth, (∀ m, truth m X) → Terminal X) ∧
      ((∀ X : S, ∃ N : S, ∀ m, truth m N ↔ ¬ truth m X) →
        (∀ X : Sentences truth, Initial X → ∀ m, ¬ truth m X) ∧
        ∀ X : Sentences truth, Terminal X → ∀ m, truth m X) ∧
      ((∀ X Y : S, X = Y) → ∀ X : Sentences truth, Initial X ∧ Terminal X)) ∧
    (((∀ x : ℤ, 1 ∣ x) ∧ ∀ x : ℤ, -1 ∣ x) ∧ ∀ m : ℤ, (∀ x : ℤ, x ∣ m) ↔ m = 0) ∧
    ∀ M : Type v, (¬ ∃ x : M, x ≠ x) ∧ ∀ x : M, x = x := by
  refine ⟨fun hr ht => ⟨minimum_iff hr ht, fun m x max ⟨f⟩ => outOfMaximum ht max f.holds,
    fun m x h ⟨f⟩ => (minimum_iff hr ht x).2.mpr
      (outOfMaximum ht ((minimum_iff hr ht m).2.mp h) f.holds),
    fun anti => ⟨fun a b h k => ?_, fun a b h k => ?_⟩⟩, numbers,
    fun truth => ⟨(sentences truth).1, (sentences truth).2.1, (sentences truth).2.2, fun all X => ?_⟩,
    ⟨⟨one_dvd, fun x => ⟨-x, by ring⟩⟩, fun m => ⟨fun h => zero_dvd_iff.mp (h 0), ?_⟩⟩,
    fun M => ⟨fun ⟨_, h⟩ => h rfl, fun _ => rfl⟩⟩
  · exact anti a b ((minimum_iff hr ht a).1.mp h b) ((minimum_iff hr ht b).1.mp k a)
  · exact anti a b ((minimum_iff hr ht b).2.mp k a) ((minimum_iff hr ht a).2.mp h b)
  · have entails (A B) : Entails truth A B := all A B ▸ (entails_preorder truth).1 A
    exact ⟨(minimum_iff _ _ X).1.mpr (entails X), (minimum_iff _ _ X).2.mpr fun Y => entails Y X⟩
  · rintro rfl
    exact dvd_zero

end Preorders

/-! ### Three categories with a null object -/

section NullObjects

/-- If there is only one arrow from an object to itself, two such arrows are equal. This holds for an
initial object and for a terminal one. -/
theorem loops {C : Type u} [Category.{v} C] {T : C} (h : Initial T ∨ Terminal T) (f g : T ⟶ T) : f = g :=
  h.elim (fun h => sameFrom h f g) fun h => sameInto h f g

/-- cat.ends-examples.null-objects.proof, pointed sets. -/
theorem pointedSets (A : Pointed.{u}) :
    ((∀ x : A, x = A.point) ↔ Initial A) ∧ ((∀ x : A, x = A.point) ↔ Terminal A) := by
  -- The identity function and the constant function are pointed maps.
  have back (h : Initial A ∨ Terminal A) (x : A) : x = A.point := by
    let constant : A ⟶ A := ⟨fun _ => A.point, rfl⟩
    have equal : 𝟙 A = constant := loops h _ _
    exact congrFun (congrArg Pointed.Hom.toFun equal) x
  exact ⟨⟨fun h => (pointedNull A h).1, fun h => back (.inl h)⟩,
    ⟨fun h => (pointedNull A h).2, fun h => back (.inr h)⟩⟩

/-- cat.examples.relations. Sets as objects of `Rel`. -/
def RelSet : Type (u + 1) := Type u

/-- cat.examples.relations, part 3. An arrow from `A` to `B` is a set of pairs. -/
instance : Category.{u} RelSet.{u} :=
  CatOn.toCategory (P := Type u) (Hom := fun A B : Type u => Set (A × B))
    { id := ComposedArrows.diag
      comp := fun R S => ComposedArrows.relAfter S R
      id_comp := fun R => (ComposedArrows.rel_one R).1
      comp_id := fun R => (ComposedArrows.rel_one R).2
      assoc := ComposedArrows.rel_assoc }

/-- cat.examples.partial-functions. Sets as objects of `Pfn`. -/
def PfnSet : Type (u + 1) := Type u

/-- cat.examples.partial-functions, part 3. -/
instance : Category.{u} PfnSet.{u} :=
  CatOn.toCategory (P := Type u) (Hom := fun A B : Type u => ComposedArrows.Partial A B)
    { id := ComposedArrows.Partial.one
      comp := fun f g => g.after f
      id_comp := fun f => (ComposedArrows.partial_one f).1
      comp_id := fun f => (ComposedArrows.partial_one f).2
      assoc := ComposedArrows.partial_assoc }

/-- cat.ends-examples.null-objects.proof, relations, the count. The sets lie in any universes. -/
theorem countRelations (A : Type u) (B : Type v) :
    (IsEmpty A ∨ IsEmpty B → ∀ R : Set (A × B), R = ∅) ∧
    (Nonempty A → Nonempty B → (∅ : Set (A × B)) ≠ Set.univ) := by
  refine ⟨fun h R => ?_, fun ⟨a⟩ ⟨b⟩ h => ?_⟩
  · exact Set.eq_empty_of_forall_notMem fun p _ => h.elim (fun e => e.false p.1) fun e => e.false p.2
  · have member : (a, b) ∈ (∅ : Set (A × B)) := h ▸ Set.mem_univ (a, b)
    exact member

/-- cat.ends-examples.null-objects.proof, relations. -/
theorem relationEnds (A : Type u) :
    (IsEmpty A → Null (C := RelSet.{u}) A) ∧
    (Nonempty A → ¬ Initial (C := RelSet.{u}) A ∧ ¬ Terminal (C := RelSet.{u}) A) := by
  constructor
  · intro none
    exact ⟨fun B => ⟨(∅ : Set (A × _)), (countRelations A _).1 (.inl none)⟩,
      fun B => ⟨(∅ : Set (_ × A)), (countRelations _ A).1 (.inr none)⟩⟩
  · intro some
    have two := (countRelations A A).2 some some
    exact ⟨fun h => two (loops (C := RelSet.{u}) (.inl h) _ _),
      fun h => two (loops (C := RelSet.{u}) (.inr h) _ _)⟩

/-- The partial function that is defined nowhere. -/
def nowhere (A B : Type u) : ComposedArrows.Partial A B := ⟨∅, fun _ h => h.elim⟩

/-- cat.ends-examples.null-objects.proof, partial functions, the count. -/
theorem countPartial (A B : Type u) (h : IsEmpty A ∨ IsEmpty B) (f : ComposedArrows.Partial A B) :
    f = nowhere A B := by
  -- An element of the domain would give an element of A, and its value an element of B.
  have domain (x : A) (hx : x ∈ f.dom) : False :=
    h.elim (fun e => e.false x) fun e => e.false (f.val x hx)
  exact ComposedArrows.Partial.eq (fun x => ⟨fun h => domain x h, fun h => h.elim⟩)
    fun x h => (domain x h).elim

/-- cat.ends-examples.null-objects.proof, partial functions. -/
theorem partialEnds (A : Type u) :
    (IsEmpty A → Null (C := PfnSet.{u}) A) ∧
    (Nonempty A → ¬ Initial (C := PfnSet.{u}) A ∧ ¬ Terminal (C := PfnSet.{u}) A) := by
  constructor
  · intro none
    exact ⟨fun B => ⟨nowhere A B, countPartial A B (.inl none)⟩,
      fun B => ⟨nowhere B A, countPartial B A (.inr none)⟩⟩
  · rintro ⟨a⟩
    have two : ComposedArrows.Partial.one A ≠ nowhere A A := fun h => by
      have member : a ∈ (nowhere A A).dom := h ▸ (trivial : a ∈ (ComposedArrows.Partial.one A).dom)
      exact member
    exact ⟨fun h => two (loops (C := PfnSet.{u}) (.inl h) _ _),
      fun h => two (loops (C := PfnSet.{u}) (.inr h) _ _)⟩

/-- cat.ends-examples.null-objects.proof, all three clauses. -/
theorem nullObjects :
    (∀ A : Pointed.{u}, ((∀ x : A, x = A.point) ↔ Initial A) ∧
      ((∀ x : A, x = A.point) ↔ Terminal A)) ∧
    ((∀ A : Type u, (IsEmpty A → Null (C := RelSet.{u}) A) ∧
      (Nonempty A → ¬ Initial (C := RelSet.{u}) A ∧ ¬ Terminal (C := RelSet.{u}) A)) ∧
      ∀ (A : Type u) (B : Type v), Nonempty A → Nonempty B → ∃ R S : Set (A × B), R ≠ S) ∧
    ∀ A : Type u, (IsEmpty A → Null (C := PfnSet.{u}) A) ∧
      (Nonempty A → ¬ Initial (C := PfnSet.{u}) A ∧ ¬ Terminal (C := PfnSet.{u}) A) :=
  ⟨pointedSets, ⟨relationEnds, fun A B a b => ⟨_, _, (countRelations A B).2 a b⟩⟩, partialEnds⟩

end NullObjects

/-! ### Rings and Boolean algebras -/

section Algebras

/-- cat.ends-examples.algebras.proof step 2. Multiples are moved out of a product. -/
theorem products {R : Type u} [Ring R] (m n : ℤ) :
    (m • (1 : R)) * (n • (1 : R)) = (m * n) • (1 : R) := by
  have out (b : R) : (m • (1 : R)) * b = m • (1 * b) := map_zsmul (AddMonoidHom.mulRight b) m 1
  calc
    (m • (1 : R)) * (n • (1 : R)) = m • (1 * (n • (1 : R))) := out _
    _ = m • (n • (1 : R)) := by rw [one_mul]
    _ = (m * n) • (1 : R) := (mul_zsmul 1 m n).symm

/-- cat.ends-examples.algebras.proof steps 1 and 2. Rings in any universe. -/
theorem fromIntegers (R : Type u) [Ring R] :
    ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧ ∀ g : ℤ →+* R, g = f := by
  let f : ℤ →+* R :=
    { toFun := fun n => n • (1 : R)
      map_one' := one_zsmul 1
      map_zero' := zero_zsmul 1
      map_add' := fun m n => add_zsmul 1 m n
      map_mul' := fun m n => (products m n).symm }
  refine ⟨f, fun _ => rfl, fun g => RingHom.ext fun n => ?_⟩
  -- Step 1. The value at 1 fixes a homomorphism of additive groups.
  calc
    g n = g (n • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
    _ = n • g 1 := map_zsmul g n 1
    _ = n • (1 : R) := by rw [map_one]

/-- The ring of integers in the universe `u`. -/
def integers : RingCat.{u} := RingCat.of (ULift.{u} ℤ)

theorem integersEnd : Initial integers.{u} := by
  intro R
  obtain ⟨f, _, only⟩ := fromIntegers R
  let up : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  refine ⟨RingCat.ofHom (f.comp up.toRingHom), fun g => RingCat.hom_ext (RingHom.ext fun x => ?_)⟩
  have same := only (g.hom.comp up.symm.toRingHom)
  exact DFunLike.congr_fun same x.down

/-- cat.ends-examples.algebras.proof step 5. Any two elements of the target are equal. -/
theorem toOneRing {T : Type u} [Ring T] (one : ∀ x y : T, x = y) (R : Type v) [Ring R] :
    ∃ f : R →+* T, ∀ g : R →+* T, g = f :=
  ⟨{ toFun := fun _ => 0
     map_one' := one _ _
     map_zero' := one _ _
     map_add' := fun _ _ => one _ _
     map_mul' := fun _ _ => one _ _ }, fun _ => RingHom.ext fun _ => one _ _⟩

/-- cat.ends-examples.algebras.proof step 6. If 1 = 0, every element is 0. -/
theorem collapseRing {T : Type u} [Ring T] (h : (1 : T) = 0) (x : T) : x = 0 := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x

/-- cat.ends-examples.algebras. If 1 = 0 in the source, then 1 = 0 in the target. -/
theorem carryRing {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) (h : (1 : R) = 0) :
    (1 : S) = 0 := by
  calc
    (1 : S) = f 1 := (map_one f).symm
    _ = f 0 := by rw [h]
    _ = 0 := map_zero f

/-- cat.ends-examples.algebras, clauses 1 and 2, and the two remarks for rings. -/
theorem rings :
    (∀ (R : Type v) [Ring R],
      ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧ ∀ g : ℤ →+* R, g = f) ∧
    (∀ R : RingCat.{u}, Initial R ↔ Nonempty (ℤ ≃+* R)) ∧
    (∀ T : RingCat.{u}, (Terminal T ↔ ∃ a : T, ∀ x, x = a) ∧ (Terminal T → (1 : T) = 0)) ∧
    (∀ {R : Type u} {S : Type v} [Ring R] [Ring S], (R →+* S) → (∃ a : R, ∀ x, x = a) →
      ∃ a : S, ∀ x, x = a) ∧
    ¬ ∃ R : RingCat.{u}, Null R := by
  have terminal (T : RingCat.{u}) : Terminal T ↔ ∃ a : T, ∀ x, x = a := by
    constructor
    · intro h
      -- An arrow from the ring {0}.
      obtain ⟨f, _⟩ := h (RingCat.of PUnit)
      exact ⟨0, collapseRing (carryRing f.hom rfl)⟩
    · rintro ⟨a, ha⟩ R
      obtain ⟨f, only⟩ := toOneRing (fun x y : T => (ha x).trans (ha y).symm) R
      exact ⟨RingCat.ofHom f, fun g => RingCat.hom_ext (only g.hom)⟩
  have initial (R : RingCat.{u}) : Initial R ↔ Nonempty (ℤ ≃+* R) := by
    -- Step 4. The initial rings are the copies of one of them.
    refine ((closedUnderIso (Iso.refl integers.{u})).2.2 integersEnd R).trans ?_
    exact ⟨fun ⟨i⟩ => ⟨ULift.ringEquiv.symm.trans i.ringCatIsoToRingEquiv⟩,
      fun ⟨e⟩ => ⟨(ULift.ringEquiv.trans e).toRingCatIso⟩⟩
  have carry {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) :
      (∃ a : R, ∀ x, x = a) → ∃ a : S, ∀ x, x = a := fun ⟨a, ha⟩ =>
    ⟨0, collapseRing (carryRing f ((ha 1).trans (ha 0).symm))⟩
  refine ⟨fromIntegers, initial, fun T => ⟨terminal T, fun h => ?_⟩, carry, ?_⟩
  · obtain ⟨a, ha⟩ := (terminal T).mp h
    exact (ha 1).trans (ha 0).symm
  · rintro ⟨R, i, h⟩
    obtain ⟨e⟩ := (initial R).mp i
    obtain ⟨a, ha⟩ := (terminal R).mp h
    have equal : (1 : ℤ) = 0 := e.injective ((ha _).trans (ha _).symm)
    exact absurd equal one_ne_zero

/-- cat.ends-examples.algebras, the condition on 1. If only sums and products are preserved, there are
two homomorphisms from ℤ to ℤ, and a ring with one element has exactly one to each ring and one from
each ring. -/
theorem withoutOne :
    (∃ f g : ℤ →ₙ+* ℤ, (∀ n, f n = 0) ∧ (∀ n, g n = n) ∧ f ≠ g) ∧
    ∀ {Z : Type u} [Ring Z], (∀ x : Z, x = 0) → ∀ (R : Type v) [Ring R],
      (∃ f : Z →ₙ+* R, ∀ g : Z →ₙ+* R, g = f) ∧ ∃ f : R →ₙ+* Z, ∀ g : R →ₙ+* Z, g = f := by
  refine ⟨⟨0, NonUnitalRingHom.id ℤ, fun _ => rfl, fun _ => rfl, fun h => ?_⟩, fun zero R _ => ⟨⟨0, ?_⟩, 0, ?_⟩⟩
  · exact absurd (DFunLike.congr_fun h 1) (by decide)
  · intro g
    refine NonUnitalRingHom.ext fun x => ?_
    rw [zero x]
    exact map_zero g
  · exact fun g => NonUnitalRingHom.ext fun x => zero _

/-- A Boolean algebra, as an object. -/
structure BA : Type (u + 1) where
  carrier : Type u
  [algebra : BooleanAlgebra carrier]

attribute [instance] BA.algebra

/-- cat.examples.rings-and-boolean-algebras, part 2. The category `Bool`. -/
instance : Category.{u} BA.{u} :=
  (cat (rings_and_boolean_algebras.{u + 1, u}.2.1 BA.{u} fun A => A.carrier)).toCategory

/-- The conditions on a homomorphism of Boolean algebras, for algebras in two universes. -/
structure Keeps {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B] (f : A → B) : Prop where
  meet : ∀ x y, f (x ⊓ y) = f x ⊓ f y
  join : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  compl : ∀ x, f xᶜ = (f x)ᶜ
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤

theorem Keeps.map {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B] {f : A → B} (h : Keeps f) :
    BoolMap f := ⟨h.meet, h.join, h.compl, h.bot, h.top⟩

/-- cat.ends-examples.algebras.proof step 3, for any algebra `{0, 1}` with 0 ≠ 1. The target lies in any
universe. -/
theorem fromTwo {A : Type u} [BooleanAlgebra A] (two : ∀ x : A, x = ⊥ ∨ x = ⊤) (differ : (⊥ : A) ≠ ⊤)
    (B : Type v) [BooleanAlgebra B] :
    ∃ f : A → B, Keeps f ∧ ∀ g : A → B, g ⊥ = ⊥ → g ⊤ = ⊤ → g = f := by
  classical
  let f : A → B := fun x => if x = ⊥ then ⊥ else ⊤
  have zero : f ⊥ = ⊥ := ite_eq_left rfl
  have one : f ⊤ = ⊤ := ite_eq_right fun h => differ h.symm
  refine ⟨f, ⟨fun x y => ?_, fun x y => ?_, fun x => ?_, zero, one⟩, fun g h k => funext fun x => ?_⟩
  · rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    · rw [inf_idem, zero, inf_idem]
    · rw [bot_inf_eq, zero, bot_inf_eq]
    · rw [inf_bot_eq, zero, inf_bot_eq]
    · rw [inf_idem, one, inf_idem]
  · rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    · rw [sup_idem, zero, sup_idem]
    · rw [sup_top_eq, one, sup_top_eq]
    · rw [top_sup_eq, one, top_sup_eq]
    · rw [sup_idem, one, sup_idem]
  · rcases two x with rfl | rfl
    · rw [compl_bot, one, zero, compl_bot]
    · rw [compl_top, zero, one, compl_top]
  · rcases two x with rfl | rfl
    · exact h.trans zero.symm
    · exact k.trans one.symm

/-- cat.ends-examples.algebras.proof steps 4 and 6. If 1 = 0, every element is 0. -/
theorem collapseAlgebra {B : Type u} [BooleanAlgebra B] (h : (⊤ : B) = ⊥) (x : B) : x = ⊥ := by
  calc
    x = x ⊓ ⊤ := (inf_top_eq x).symm
    _ = x ⊓ ⊥ := by rw [h]
    _ = ⊥ := inf_bot_eq x

/-- cat.ends-examples.algebras.proof step 4. An algebra with two elements is `{0, 1}` with 0 ≠ 1. -/
theorem twoElements {B : Type u} [BooleanAlgebra B] {a b : B} (differ : a ≠ b)
    (all : ∀ x, x = a ∨ x = b) : (⊥ : B) ≠ ⊤ ∧ ∀ x : B, x = ⊥ ∨ x = ⊤ := by
  have proper : (⊥ : B) ≠ ⊤ := fun h =>
    differ ((collapseAlgebra h.symm a).trans (collapseAlgebra h.symm b).symm)
  refine ⟨proper, fun x => ?_⟩
  rcases all x with hx | hx <;> rcases all ⊥ with h0 | h0 <;> rcases all ⊤ with h1 | h1
  · exact absurd (h0.trans h1.symm) proper
  · exact .inl (hx.trans h0.symm)
  · exact .inr (hx.trans h1.symm)
  · exact absurd (h0.trans h1.symm) proper
  · exact absurd (h0.trans h1.symm) proper
  · exact .inr (hx.trans h1.symm)
  · exact .inl (hx.trans h0.symm)
  · exact absurd (h0.trans h1.symm) proper

/-- A Boolean algebra with two elements in the universe `u`: the subsets of a set with one element. -/
def truthValues : BA.{u} := ⟨Set PUnit.{u + 1}⟩

theorem truthTwo : (∀ x : truthValues.{u}.carrier, x = ⊥ ∨ x = ⊤) ∧
    (⊥ : truthValues.{u}.carrier) ≠ ⊤ := by
  constructor
  · intro (V : Set PUnit.{u + 1})
    by_cases h : PUnit.unit ∈ V
    · exact .inr (Set.eq_univ_of_forall fun _ => h)
    · exact .inl (Set.eq_empty_of_forall_notMem fun _ => h)
  · intro h
    have member : PUnit.unit ∈ (∅ : Set PUnit.{u + 1}) := by
      change PUnit.unit ∈ (⊥ : Set PUnit.{u + 1})
      rw [show (⊥ : Set PUnit.{u + 1}) = ⊤ from h]
      exact trivial
    exact member

theorem endOfTwo {A : BA.{u}} (two : ∀ x : A.carrier, x = ⊥ ∨ x = ⊤) (differ : (⊥ : A.carrier) ≠ ⊤) :
    Initial A := by
  intro B
  obtain ⟨f, keeps, only⟩ := fromTwo two differ B.carrier
  exact ⟨⟨f, keeps.map⟩, fun g => Arrow.eq (congrFun (only _ (Arrow.adm g).bot (Arrow.adm g).top))⟩

/-- cat.ends-examples.algebras, clauses 3 and 4, and the remark for Boolean algebras. -/
theorem algebras :
    (∀ {A : Type u} [BooleanAlgebra A], (∀ x : A, x = ⊥ ∨ x = ⊤) → (⊥ : A) ≠ ⊤ →
      ∀ (B : Type v) [BooleanAlgebra B],
        ∃ f : A → B, Keeps f ∧ ∀ g : A → B, g ⊥ = ⊥ → g ⊤ = ⊤ → g = f) ∧
    (∀ B : BA.{u}, Initial B ↔ ∃ a b : B.carrier, a ≠ b ∧ ∀ x, x = a ∨ x = b) ∧
    (∀ T : BA.{u}, Terminal T ↔ ∃ a : T.carrier, ∀ x, x = a) ∧
    (∀ {A B : BA.{u}}, (A ⟶ B) → (∃ a : A.carrier, ∀ x, x = a) → ∃ a : B.carrier, ∀ x, x = a) ∧
    ¬ ∃ A : BA.{u}, Null A := by
  have carry {A B : BA.{u}} (f : A ⟶ B) (h : (⊤ : A.carrier) = ⊥) : (⊤ : B.carrier) = ⊥ := by
    calc
      (⊤ : B.carrier) = Arrow.fn f ⊤ := (Arrow.adm f).top.symm
      _ = Arrow.fn f ⊥ := by rw [h]
      _ = ⊥ := (Arrow.adm f).bot
  have initial (B : BA.{u}) : Initial B ↔ ∃ a b : B.carrier, a ≠ b ∧ ∀ x, x = a ∨ x = b := by
    constructor
    · -- Step 4. A copy of {0, 1} has two elements.
      intro h
      obtain ⟨i⟩ := initialIso (endOfTwo truthTwo.{u}.1 truthTwo.2) h
      have there (x : B.carrier) : Arrow.fn i.hom (Arrow.fn i.inv x) = x :=
        congrFun (congrArg Arrow.fn i.inv_hom_id) x
      have back (x : truthValues.{u}.carrier) : Arrow.fn i.inv (Arrow.fn i.hom x) = x :=
        congrFun (congrArg Arrow.fn i.hom_inv_id) x
      refine ⟨Arrow.fn i.hom ⊥, Arrow.fn i.hom ⊤, fun e => truthTwo.{u}.2 ?_, fun x => ?_⟩
      · rw [← back ⊥, e, back]
      · rw [← there x]
        exact (truthTwo.1 (Arrow.fn i.inv x)).imp (fun e => by rw [e]) fun e => by rw [e]
    · -- Step 4. Step 3 gives homomorphisms both ways, and they are inverse to each other.
      rintro ⟨a, b, differ, all⟩
      obtain ⟨proper, two⟩ := twoElements differ all
      obtain ⟨f, kf, _⟩ := fromTwo truthTwo.{u}.1 truthTwo.2 B.carrier
      obtain ⟨g, kg, _⟩ := fromTwo two proper truthValues.{u}.carrier
      have copy : truthValues.{u} ≅ B :=
        { hom := (⟨f, kf.map⟩ : Arrow _ truthValues B)
          inv := (⟨g, kg.map⟩ : Arrow _ B truthValues)
          hom_inv_id := Arrow.eq fun x => by
            change g (f x) = x
            rcases truthTwo.1 x with rfl | rfl
            · rw [kf.bot, kg.bot]
            · rw [kf.top, kg.top]
          inv_hom_id := Arrow.eq fun x => by
            change f (g x) = x
            rcases two x with rfl | rfl
            · rw [kg.bot, kf.bot]
            · rw [kg.top, kf.top] }
      exact (initialCopy copy (endOfTwo truthTwo.1 truthTwo.2)).1
  have terminal (T : BA.{u}) : Terminal T ↔ ∃ a : T.carrier, ∀ x, x = a := by
    constructor
    · -- Step 6. An arrow from the algebra with one element.
      intro h
      obtain ⟨f, _⟩ := h ⟨PUnit⟩
      exact ⟨⊥, collapseAlgebra (carry f rfl)⟩
    · -- Step 5.
      rintro ⟨a, ha⟩ A
      have all (x y : T.carrier) : x = y := (ha x).trans (ha y).symm
      exact ⟨⟨fun _ => a, ⟨fun _ _ => all _ _, fun _ _ => all _ _, fun _ => all _ _, all _ _, all _ _⟩⟩,
        fun g => Arrow.eq fun x => all _ _⟩
  refine ⟨fromTwo, initial, terminal, fun f ⟨a, ha⟩ =>
    ⟨⊥, collapseAlgebra (carry f ((ha _).trans (ha _).symm))⟩, ?_⟩
  rintro ⟨A, i, h⟩
  obtain ⟨a, b, differ, _⟩ := (initial A).mp i
  obtain ⟨c, hc⟩ := (terminal A).mp h
  exact differ ((hc a).trans (hc b).symm)

/-- cat.ends-examples.algebras.proof, all steps: the clauses on rings and those on Boolean algebras. -/
theorem ringsAndAlgebras :
    ((∀ (R : Type v) [Ring R],
      ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧ ∀ g : ℤ →+* R, g = f) ∧
      (∀ R : RingCat.{u}, Initial R ↔ Nonempty (ℤ ≃+* R)) ∧
      ∀ T : RingCat.{u}, (Terminal T ↔ ∃ a : T, ∀ x, x = a) ∧ (Terminal T → (1 : T) = 0)) ∧
    (∀ {A : Type u} [BooleanAlgebra A], (∀ x : A, x = ⊥ ∨ x = ⊤) → (⊥ : A) ≠ ⊤ →
      ∀ (B : Type v) [BooleanAlgebra B],
        ∃ f : A → B, Keeps f ∧ ∀ g : A → B, g ⊥ = ⊥ → g ⊤ = ⊤ → g = f) ∧
    (∀ B : BA.{u}, Initial B ↔ ∃ a b : B.carrier, a ≠ b ∧ ∀ x, x = a ∨ x = b) ∧
    ∀ T : BA.{u}, Terminal T ↔ ∃ a : T.carrier, ∀ x, x = a :=
  ⟨⟨rings.{u, v}.1, rings.{u, v}.2.1, rings.{u, v}.2.2.1⟩, algebras.{u, v}.1, algebras.{u, v}.2.1,
    algebras.{u, v}.2.2.1⟩

end Algebras

/-! ### Arrow categories -/

section ArrowCategory

instance {C : Type u} [Category.{v} C] : Category (Ar C) := (arrows C).toCategory

variable {C : Type u} [Category.{v} C]

/-- cat.ends-examples.arrow-category.proof step 1. -/
theorem initialArrow {f : Ar C} (hX : Initial f.src) (hY : Initial f.tar) : Initial f := by
  intro g
  obtain ⟨j, onlyj⟩ := hX g.src
  obtain ⟨k, onlyk⟩ := hY g.tar
  -- Both sides of the equation are arrows out of the initial object X.
  have square : f.arr ≫ k = j ≫ g.arr := sameFrom hX _ _
  exact ⟨⟨j, k, square⟩, fun s => Sq.eq (onlyj s.j) (onlyk s.k)⟩

/-- cat.ends-examples.arrow-category.proof step 2. -/
theorem terminalArrow {f : Ar C} (hX : Terminal f.src) (hY : Terminal f.tar) : Terminal f := by
  intro g
  obtain ⟨j, onlyj⟩ := hX g.src
  obtain ⟨k, onlyk⟩ := hY g.tar
  -- Both sides of the equation are arrows into the terminal object Y.
  have square : g.arr ≫ k = j ≫ f.arr := sameInto hY _ _
  exact ⟨⟨j, k, square⟩, fun s => Sq.eq (onlyj s.j) (onlyk s.k)⟩

/-- The identity arrow of `W`, as an object of the arrow category. -/
def still (W : C) : Ar C := ⟨W, W, 𝟙 W⟩

/-- cat.ends-examples.arrow-category.proof step 4. An isomorphism of squares, read in each entry. -/
theorem entries {f g : Ar C} (i : f ≅ g) : Nonempty (f.src ≅ g.src) ∧ Nonempty (f.tar ≅ g.tar) :=
  ⟨⟨⟨Sq.j i.hom, Sq.j i.inv, congrArg Sq.j i.hom_inv_id, congrArg Sq.j i.inv_hom_id⟩⟩,
    ⟨⟨Sq.k i.hom, Sq.k i.inv, congrArg Sq.k i.hom_inv_id, congrArg Sq.k i.inv_hom_id⟩⟩⟩

/-- cat.ends-examples.arrow-category.proof steps 3 and 4. -/
theorem endsOfInitial {f : Ar C} (h : Initial f) : Initial f.src ∧ Initial f.tar := by
  -- Step 3. The arrows from f to 1_W are the pairs (k ∘ f, k).
  have target : Initial f.tar := by
    intro W
    let pair (k : f.tar ⟶ W) : f ⟶ still W := (⟨f.arr ≫ k, k, (Category.comp_id _).symm⟩ : Sq f (still W))
    obtain ⟨s, only⟩ := h (still W)
    exact ⟨Sq.k s, fun k => congrArg Sq.k (only (pair k))⟩
  -- Step 4. The arrow 1_Y is initial too.
  have identity : Initial (still f.tar) := initialArrow target target
  obtain ⟨i⟩ := initialIso identity h
  obtain ⟨j⟩ := (entries i).1
  exact ⟨(initialCopy j target).1, target⟩

/-- cat.ends-examples.arrow-category.proof step 5. -/
theorem endsOfTerminal {f : Ar C} (h : Terminal f) : Terminal f.src ∧ Terminal f.tar := by
  have source : Terminal f.src := by
    intro W
    let pair (j : W ⟶ f.src) : still W ⟶ f := (⟨j, j ≫ f.arr, Category.id_comp _⟩ : Sq (still W) f)
    obtain ⟨s, only⟩ := h (still W)
    exact ⟨Sq.j s, fun j => congrArg Sq.j (only (pair j))⟩
  have identity : Terminal (still f.src) := terminalArrow source source
  obtain ⟨p, _⟩ := h (still f.src)
  obtain ⟨q, _⟩ := identity f
  have i : still f.src ≅ f := ⟨p, q, sameInto identity _ _, sameInto h _ _⟩
  obtain ⟨k⟩ := (entries i).2
  exact ⟨source, ((closedUnderIso k).2.1 source).1⟩

/-- A function as an object of the arrow category of sets. -/
def fnAr {X Y : Type u} (f : X → Y) : Ar (Type u) := ⟨X, Y, ↾f⟩

/-- cat.ends-examples.arrow-category.proof, all steps, and the example with one empty set. -/
theorem arrowCategory :
    (∀ {C : Type u} [Category.{v} C],
      (∀ {X Y : C} (f : X ⟶ Y), Initial X → Initial Y → Initial (⟨X, Y, f⟩ : Ar C)) ∧
      (∀ {O : C}, Initial O → Initial (still O)) ∧
      (∀ {X Y : C} (f : X ⟶ Y), Terminal X → Terminal Y → Terminal (⟨X, Y, f⟩ : Ar C)) ∧
      (∀ {T : C}, Terminal T → Terminal (still T)) ∧
      (∀ {X Y : C} (f : X ⟶ Y), Initial (⟨X, Y, f⟩ : Ar C) → Initial X ∧ Initial Y) ∧
      (∀ {X Y : C} (f : X ⟶ Y), Terminal (⟨X, Y, f⟩ : Ar C) → Terminal X ∧ Terminal Y) ∧
      ((∃ f : Ar C, Initial f) ↔ ∃ X : C, Initial X) ∧
      ((∃ f : Ar C, Terminal f) ↔ ∃ X : C, Terminal X)) ∧
    ((∀ {X Y : Type w} (f : X → Y), Initial (fnAr f) ↔ IsEmpty X ∧ IsEmpty Y) ∧
      (∀ {X : Type w} (f : X → X), IsEmpty X → fnAr f = still X) ∧
      ∀ {X Y : Type w} (f : X → Y), Terminal (fnAr f) ↔ (∃! _x : X, True) ∧ ∃! _y : Y, True) ∧
    (¬ Initial (fnAr (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1})) ∧
      ∀ y : ULift.{w} Bool, ∃ s : Sq (fnAr (PEmpty.elim : PEmpty.{w + 1} → PUnit.{w + 1}))
        (fnAr (PEmpty.elim : PEmpty.{w + 1} → ULift.{w} Bool)), s.k PUnit.unit = y) := by
  refine ⟨⟨fun _ hX hY => initialArrow hX hY, fun h => initialArrow h h,
    fun _ hX hY => terminalArrow hX hY, fun h => terminalArrow h h, fun _ h => endsOfInitial h,
    fun _ h => endsOfTerminal h, ⟨fun ⟨_, h⟩ => ⟨_, (endsOfInitial h).1⟩, fun ⟨_, h⟩ => ⟨_, initialArrow (f := still _) h h⟩⟩,
    ⟨fun ⟨_, h⟩ => ⟨_, (endsOfTerminal h).1⟩, fun ⟨_, h⟩ => ⟨_, terminalArrow (f := still _) h h⟩⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Step 6. The initial sets are the empty ones.
    intro X Y f
    rw [← initialSet X, ← initialSet Y]
    exact ⟨endsOfInitial, fun h => initialArrow h.1 h.2⟩
  · intro X f none
    have same : (↾f : X ⟶ X) = 𝟙 X := ConcreteCategory.hom_ext _ _ fun x => none.elim x
    exact congrArg (Ar.mk X X) same
  · intro X Y f
    rw [← terminalSet X, ← terminalSet Y]
    exact ⟨endsOfTerminal, fun h => terminalArrow h.1 h.2⟩
  · exact fun h => ((initialSet _).mp (endsOfInitial h).2).false PUnit.unit
  · exact fun y => ⟨⟨𝟙 PEmpty, ↾fun _ => y, ConcreteCategory.hom_ext _ _ fun x => PEmpty.elim x⟩, rfl⟩

end ArrowCategory

/-! ### Graphs -/

section Graphs

open MultigraphCategory

/-- Homomorphisms with equal components are equal, for graphs in any universes. -/
theorem homEq {G : Graph.{u, w}} {H : Graph.{v, t}} {f g : MultigraphCategory.Hom G H}
    (hV : ∀ x, f.onV x = g.onV x) (hE : ∀ e, f.onE e = g.onE e) : f = g := by
  obtain ⟨fV, fE, _, _⟩ := f
  obtain ⟨gV, gE, _, _⟩ := g
  obtain rfl : fV = gV := funext hV
  obtain rfl : fE = gE := funext hE
  rfl

/-- cat.ends-examples.graph.proof step 1. The target lies in any universes. -/
theorem fromEmptyGraph (G : Graph.{u, w}) (none : IsEmpty G.V) :
    IsEmpty G.E ∧ ∀ H : Graph.{v, t}, ∃ f : MultigraphCategory.Hom G H,
      ∀ g : MultigraphCategory.Hom G H, g = f := by
  have edges : IsEmpty G.E := ⟨fun e => none.false (G.s e)⟩
  refine ⟨edges, fun H => ⟨⟨fun x => none.elim x, fun e => edges.elim e, funext fun e => edges.elim e,
    funext fun e => edges.elim e⟩, fun g => homEq (fun x => none.elim x) fun e => edges.elim e⟩⟩

/-- cat.ends-examples.graph.proof step 2. The source lies in any universes. -/
theorem toLoop (L : Graph.{u, w}) {v₀ : L.V} {l : L.E} (hv : ∀ x, x = v₀) (hl : ∀ e, e = l) :
    (L.s l = v₀ ∧ L.t l = v₀) ∧ ∀ G : Graph.{v, t}, ∃ f : MultigraphCategory.Hom G L,
      ∀ g : MultigraphCategory.Hom G L, g = f :=
  ⟨⟨hv _, hv _⟩, fun _ => ⟨⟨fun _ => v₀, fun _ => l, funext fun _ => hv _, funext fun _ => (hv _)⟩,
    fun _ => homEq (fun _ => (hv _).trans (hv _).symm) fun _ => (hl _).trans (hl _).symm⟩⟩

/-- The graph with one vertex and one edge. -/
def oneLoop : Graph.{u, w} := ⟨PUnit, PUnit, fun _ => .unit, fun _ => .unit⟩

/-- cat.ends-examples.graph.proof steps 1 to 4, and the two near misses. -/
theorem graphs :
    (∀ G : Graph.{u, w}, (Initial G ↔ IsEmpty G.V) ∧ (IsEmpty G.V → IsEmpty G.E) ∧
      (IsEmpty G.V → ∀ H : Graph.{v, t}, ∃ f : MultigraphCategory.Hom G H,
        ∀ g : MultigraphCategory.Hom G H, g = f)) ∧
    (∀ T : Graph.{u, w}, (Terminal T ↔ ∃ (x : T.V) (l : T.E), (∀ y, y = x) ∧ ∀ e, e = l) ∧
      ∀ (x : T.V) (l : T.E), (∀ y, y = x) → (∀ e, e = l) → (T.s l = x ∧ T.t l = x) ∧
        ∀ G : Graph.{v, t}, ∃ f : MultigraphCategory.Hom G T, ∀ g : MultigraphCategory.Hom G T, g = f) ∧
    (∀ (G : Graph.{u, w}) (H : Graph.{v, t}), Nonempty G.E → IsEmpty H.E →
      IsEmpty (MultigraphCategory.Hom G H)) ∧
    ∀ (G : Graph.{u, w}) (H : Graph.{v, t}) (x : H.V) (l m : H.E), (∃ e : G.E, ∀ d, d = e) →
      (∀ y, y = x) → l ≠ m → (∀ e, e = l ∨ e = m) →
      ∃ f g : MultigraphCategory.Hom G H, f ≠ g ∧ ∀ h : MultigraphCategory.Hom G H, h = f ∨ h = g := by
  refine ⟨fun G => ⟨⟨fun h => ?_, fun none H => (fromEmptyGraph G none).2 H⟩,
    fun none => (fromEmptyGraph.{u, v, w, t} G none).1, fun none => (fromEmptyGraph G none).2⟩,
    fun T => ⟨⟨fun h => ?_, fun ⟨x, l, hx, hl⟩ G => (toLoop T hx hl).2 G⟩,
      fun x l hx hl => toLoop T hx hl⟩, fun G H ⟨e⟩ none => ⟨fun f => none.false (f.onE e)⟩, ?_⟩
  · -- Step 3. A homomorphism to the empty graph.
    obtain ⟨f, _⟩ := h ⟨PEmpty, PEmpty, PEmpty.elim, PEmpty.elim⟩
    exact ⟨fun x => PEmpty.elim (MultigraphCategory.Hom.onV f x)⟩
  · -- Step 4. The composite T → L → T is the identity.
    obtain ⟨μ, _⟩ := h oneLoop
    obtain ⟨ω, _⟩ := (toLoop (oneLoop.{u, w}) (v₀ := .unit) (l := .unit) (fun _ => rfl) fun _ => rfl).2 T
    have home : (show T ⟶ oneLoop from ω) ≫ μ = 𝟙 T := sameInto h _ _
    exact ⟨MultigraphCategory.Hom.onV μ .unit, MultigraphCategory.Hom.onE μ .unit,
      fun y => (congrFun (congrArg MultigraphCategory.Hom.onV home) y).symm,
      fun e => (congrFun (congrArg MultigraphCategory.Hom.onE home) e).symm⟩
  · intro G H x l m ⟨e, he⟩ hx differ all
    let into (k : H.E) : MultigraphCategory.Hom G H :=
      ⟨fun _ => x, fun _ => k, funext fun _ => hx _, funext fun _ => hx _⟩
    have shape (h : MultigraphCategory.Hom G H) : h = into (h.onE e) :=
      homEq (fun _ => (hx _).trans (hx _).symm) fun d => by rw [he d]
    refine ⟨into l, into m, fun same => differ (congrFun (congrArg MultigraphCategory.Hom.onE same) e), fun h => ?_⟩
    rw [shape h]
    exact (all (h.onE e)).imp (fun k => by rw [k]) fun k => by rw [k]

end Graphs

/-- x.cat.ends-examples.three-categories.solution, parts (a), (b) and (c). -/
theorem threeCategories :
    ((∀ {X : Type u}, IsEmpty X → Initial (still (C := Type u) X)) ∧
      ∀ {X : Type u}, (∃! _x : X, True) → Terminal (still (C := Type u) X)) ∧
    ((∀ (R : Type v) [Ring R],
        ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧ ∀ g : ℤ →+* R, g = f) ∧
      (∀ {Z : Type u} [Ring Z], (∀ x : Z, x = 0) →
        (∀ (R : Type v) [Ring R], ∃ f : R →+* Z, ∀ g : R →+* Z, g = f) ∧ IsEmpty (Z →+* ℤ)) ∧
      (∃ f g : ℤ →ₙ+* ℤ, (∀ n, f n = 0) ∧ (∀ n, g n = n) ∧ f ≠ g) ∧
      ∀ {Z : Type u} [Ring Z], (∀ x : Z, x = 0) → ∀ (R : Type v) [Ring R],
        (∃ f : Z →ₙ+* R, ∀ g : Z →ₙ+* R, g = f) ∧ ∃ f : R →ₙ+* Z, ∀ g : R →ₙ+* Z, g = f) ∧
    ((∀ G : MultigraphCategory.Graph.{u, w}, IsEmpty G.V → Initial G) ∧
      Terminal oneLoop.{u, w} ∧
      ∀ G : MultigraphCategory.Graph.{u, w}, (∃! _x : G.V, True) → IsEmpty G.E →
        IsEmpty (MultigraphCategory.Hom oneLoop.{u, w} G) ∧ ¬ Terminal G) := by
  refine ⟨⟨fun none => ?_, fun one => ?_⟩, ⟨fromIntegers, fun {Z} _ zero => ⟨fun R _ => ?_, ⟨fun f => ?_⟩⟩,
    withoutOne.{u, v}.1, withoutOne.2⟩, ⟨fun G none H => (fromEmptyGraph G none).2 H,
      fun G => (toLoop oneLoop (v₀ := .unit) (l := .unit) (fun _ => rfl) fun _ => rfl).2 G, fun G _ none => ?_⟩⟩
  · exact initialArrow (f := still _) ((initialSet _).mpr none) ((initialSet _).mpr none)
  · exact terminalArrow (f := still _) ((terminalSet _).mpr one) ((terminalSet _).mpr one)
  · exact toOneRing (fun x y => (zero x).trans (zero y).symm) R
  · exact absurd (carryRing f (zero 1)) one_ne_zero
  · have nowhere : IsEmpty (MultigraphCategory.Hom oneLoop.{u, w} G) :=
      ⟨fun f => none.false (f.onE .unit)⟩
    exact ⟨nowhere, fun h => nowhere.false (h oneLoop).choose⟩

end Arche.Lessons.Category.EndsExamples
