import Arche.Lessons.Category.Ferry
import Arche.Lessons.Category.MultigraphCategory
import Arche.Lessons.Category.ProductArrows
import Arche.Lessons.Category.SetsWithAction
import Arche.Lessons.Category.SliceCategories
import Arche.Lessons.Category.StructuredCategories
import Arche.Lessons.Category.Universal

/-!
Products and coproducts in particular categories (issue 498). In Lean, `f ≫ g` is the prose `g ∘ f`.
Products are `PairCodes.Binary` and coproducts `Universal.Coproduct`: exactly one arrow such that. The
mediating maps are written out. Mathlib's limits, its lemmas on greatest lower bounds as products, its
coding of pairs of finite ordinals and its products in `Over` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ProductExamples

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Thin Arche.Lessons.Category.Universal
open Arche.Lessons.Category.ConcreteCategories Arche.Lessons.Category.StructuredCategories

universe u v w u' v' w' t

section Functions

variable {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}

/-- A product among sets with structure, read on the functions. -/
theorem binary_of (K : IsConcrete U Adm) {X Y P : Ob} (p₁ : Arrow Adm P X) (p₂ : Arrow Adm P Y)
    (h : ∀ (S : Ob) (f : U S → U X) (g : U S → U Y), Adm S X f → Adm S Y g →
      ∃! m : U S → U P, Adm S P m ∧ p₁.fn ∘ m = f ∧ p₂.fn ∘ m = g) :
    @Binary Ob (cat K).toCategory X Y P p₁ p₂ := by
  intro S a b
  obtain ⟨m, ⟨hm, one, two⟩, only⟩ := h S a.fn b.fn a.adm b.adm
  refine ⟨⟨m, hm⟩, ⟨Arrow.eq (congrFun one), Arrow.eq (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  exact Arrow.eq (congrFun (only n.fn ⟨n.adm, congrArg Arrow.fn one', congrArg Arrow.fn two'⟩))

/-- A coproduct among sets with structure, read on the functions. -/
theorem coproduct_of (K : IsConcrete U Adm) {X Y P : Ob} (i₁ : Arrow Adm X P) (i₂ : Arrow Adm Y P)
    (h : ∀ (S : Ob) (f : U X → U S) (g : U Y → U S), Adm X S f → Adm Y S g →
      ∃! m : U P → U S, Adm P S m ∧ m ∘ i₁.fn = f ∧ m ∘ i₂.fn = g) :
    @Coproduct Ob (cat K).toCategory X Y P i₁ i₂ := by
  intro S a b
  obtain ⟨m, ⟨hm, one, two⟩, only⟩ := h S a.fn b.fn a.adm b.adm
  refine ⟨⟨m, hm⟩, ⟨Arrow.eq (congrFun one), Arrow.eq (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  exact Arrow.eq (congrFun (only n.fn ⟨n.adm, congrArg Arrow.fn one', congrArg Arrow.fn two'⟩))

/-- cat.internal.pair, with each set in its own universe. -/
theorem pair_function {S : Type w} {X : Type u} {Y : Type v} (f : S → X) (g : S → Y) :
    ∃! m : S → X × Y, Prod.fst ∘ m = f ∧ Prod.snd ∘ m = g :=
  ⟨fun s => (f s, g s), ⟨rfl, rfl⟩, fun _ h =>
    funext fun s => Prod.ext (congrFun h.1 s) (congrFun h.2 s)⟩

end Functions

section OrderedSets

instance : Category.{v} Pre.{v} := (cat orders.{v, v}.2.2.2.1).toCategory

/-- cat.examples.orders, part 3. The objects of `Pos`. -/
def Pos : Type (v + 1) := {P : Pre.{v} // P.IsPartial}

instance : Category.{v} Pos.{v} := (cat orders.{v, v}.2.2.2.2).toCategory

/-- cat.product-examples.ordered-sets. The componentwise relation. -/
def Componentwise {X : Type u} {Y : Type v} (r : X → X → Prop) (s : Y → Y → Prop) (p q : X × Y) : Prop :=
  r p.1 q.1 ∧ s p.2 q.2

/-- cat.product-examples.ordered-sets.proof step 1. Each law is checked in the two components. -/
def prodPre (X : Pre.{u}) (Y : Pre.{v}) : Pre.{max u v} where
  carrier := X.carrier × Y.carrier
  rel := Componentwise X.rel Y.rel
  refl p := ⟨X.refl p.1, Y.refl p.2⟩
  trans _ _ _ h k := ⟨X.trans _ _ _ h.1 k.1, Y.trans _ _ _ h.2 k.2⟩

/-- cat.product-examples.ordered-sets.proof step 1, antisymmetry. -/
theorem prodPre_partial {X : Pre.{u}} {Y : Pre.{v}} (hX : X.IsPartial) (hY : Y.IsPartial) :
    (prodPre X Y).IsPartial :=
  fun _ _ h k => Prod.ext (hX _ _ h.1 k.1) (hY _ _ h.2 k.2)

/-- cat.product-examples.ordered-sets.proof step 2. -/
theorem fst_mono (X : Pre.{u}) (Y : Pre.{v}) : Mono (prodPre X Y).rel X.rel Prod.fst := fun _ _ h => h.1

theorem snd_mono (X : Pre.{u}) (Y : Pre.{v}) : Mono (prodPre X Y).rel Y.rel Prod.snd := fun _ _ h => h.2

/-- cat.product-examples.ordered-sets.proof steps 3 and 4, with each set in its own universe. -/
theorem monotone_pair (X : Pre.{u}) (Y : Pre.{v}) (S : Pre.{w}) (f : S.carrier → X.carrier)
    (g : S.carrier → Y.carrier) (hf : Mono S.rel X.rel f) (hg : Mono S.rel Y.rel g) :
    ∃! m : S.carrier → X.carrier × Y.carrier,
      Mono S.rel (prodPre X Y).rel m ∧ Prod.fst ∘ m = f ∧ Prod.snd ∘ m = g := by
  -- Step 3.
  obtain ⟨m, ⟨rfl, rfl⟩, only⟩ := pair_function f g
  -- Step 4.
  have monotone : Mono S.rel (prodPre X Y).rel m := fun a b h => ⟨hf a b h, hg a b h⟩
  exact ⟨m, ⟨monotone, rfl, rfl⟩, fun n hn => only n hn.2⟩

/-- Two comparable elements give a monotone function from the ordered set `0 ≤ 1`. -/
theorem two_steps (P : Pre.{u}) {a b : P.carrier} (hab : P.rel a b) :
    Mono (fun i j : Fin 2 => i ≤ j) P.rel ![a, b] := by
  intro i j hij
  match i, j with
  | 0, 0 => exact P.refl a
  | 0, 1 => exact hab
  | 1, 0 => exact absurd hij (by decide)
  | 1, 1 => exact P.refl b

/-- cat.product-examples.ordered-sets.proof, last remark. Only the componentwise relation makes the
projections and all pairings from the ordered set `0 ≤ 1` monotone. -/
theorem no_other_order (X : Pre.{u}) (Y : Pre.{v}) (r : X.carrier × Y.carrier → X.carrier × Y.carrier → Prop)
    (one : Mono r X.rel Prod.fst) (two : Mono r Y.rel Prod.snd)
    (pairs : ∀ (f : Fin 2 → X.carrier) (g : Fin 2 → Y.carrier), Mono (· ≤ ·) X.rel f →
      Mono (· ≤ ·) Y.rel g → Mono (· ≤ ·) r fun s => (f s, g s)) :
    r = (prodPre X Y).rel := by
  funext p q
  refine propext ⟨fun h => ⟨one p q h, two p q h⟩, fun h => ?_⟩
  exact pairs ![p.1, q.1] ![p.2, q.2] (two_steps X h.1) (two_steps Y h.2) 0 1 (by decide)

/-- cat.product-examples.ordered-sets.proof steps 1–5, and the examples. -/
theorem ordered_sets :
    (∀ (X : Pre.{u}) (Y : Pre.{v}), X.IsPartial → Y.IsPartial → (prodPre X Y).IsPartial) ∧
    (∀ (X : Pre.{u}) (Y : Pre.{v}), Mono (prodPre X Y).rel X.rel Prod.fst ∧
      Mono (prodPre X Y).rel Y.rel Prod.snd ∧
      ∀ (S : Pre.{w}) (f : S.carrier → X.carrier) (g : S.carrier → Y.carrier), Mono S.rel X.rel f →
        Mono S.rel Y.rel g → ∃! m : S.carrier → X.carrier × Y.carrier,
          Mono S.rel (prodPre X Y).rel m ∧ Prod.fst ∘ m = f ∧ Prod.snd ∘ m = g) ∧
    (∀ X Y : Pre.{v}, Binary (C := Pre.{v}) (P := prodPre X Y)
      (⟨Prod.fst, fst_mono X Y⟩ : Arrow _ (prodPre X Y) X) (⟨Prod.snd, snd_mono X Y⟩ : Arrow _ (prodPre X Y) Y)) ∧
    (∀ X Y : Pos.{v}, Binary (C := Pos.{v}) (P := ⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩)
      (⟨Prod.fst, fst_mono X.1 Y.1⟩ : Arrow _ (⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩ : {P : Pre.{v} // P.IsPartial}) X)
      (⟨Prod.snd, snd_mono X.1 Y.1⟩ : Arrow _ (⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩ : {P : Pre.{v} // P.IsPartial}) Y)) ∧
    (let le := Componentwise (fun a b : Fin 2 => a ≤ b) fun a b : Fin 2 => a ≤ b;
      (∀ p, le (0, 0) p ∧ le p (1, 1)) ∧ ¬ le (0, 1) (1, 0) ∧ ¬ le (1, 0) (0, 1)) ∧
    ¬ Mono (fun p q : Fin 2 × Fin 2 => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2) (· ≤ ·) Prod.snd := by
  refine ⟨fun _ _ => prodPre_partial, fun X Y => ⟨fst_mono X Y, snd_mono X Y, monotone_pair X Y⟩,
    fun X Y => ?_, fun X Y => ?_, ?_, ?_⟩
  · exact binary_of _ _ _ fun S f g => monotone_pair X Y S f g
  · exact binary_of _ _ _ fun S f g => monotone_pair X.1 Y.1 S.1 f g
  · unfold Componentwise
    decide
  · exact fun h => absurd (h (0, 1) (1, 0) (Or.inl (by decide))) (by decide)

end OrderedSets

section Preorders

variable {P : Type u} {r : P → P → Prop}

/-- The elements of `P` as objects of the category made from the preorder `r`. -/
def ThinOb (_ : ∀ a, r a a) (_ : ∀ a b c, r a b → r b c → r a c) : Type u := P

instance (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) : Category (ThinOb hr ht) :=
  (thinCat hr ht).toCategory

/-- cat.product-examples.preorder. `m` is a greatest lower bound of `p` and `q`. -/
def IsMeet (r : P → P → Prop) (p q m : P) : Prop := (r m p ∧ r m q) ∧ ∀ s, r s p → r s q → r s m

/-- cat.product-examples.preorder. `n` is a least upper bound of `p` and `q`. -/
def IsJoin (r : P → P → Prop) (p q n : P) : Prop := (r p n ∧ r q n) ∧ ∀ s, r p s → r q s → r n s

/-- cat.product-examples.preorder.proof steps 1 and 2. The triangles commute by themselves. -/
theorem product_iff (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (p q m : ThinOb hr ht) :
    (∃ (p₁ : m ⟶ p) (p₂ : m ⟶ q), Binary p₁ p₂) ↔ IsMeet r p q m := by
  constructor
  · rintro ⟨p₁, p₂, test⟩
    refine ⟨⟨p₁.holds, p₂.holds⟩, fun s hp hq => ?_⟩
    obtain ⟨k, _, _⟩ := test s ⟨hp⟩ ⟨hq⟩
    exact k.holds
  · rintro ⟨⟨hp, hq⟩, greatest⟩
    exact ⟨⟨hp⟩, ⟨hq⟩, fun s a b => ⟨⟨greatest s a.holds b.holds⟩, ⟨ends _ _, ends _ _⟩,
      fun _ _ => ends _ _⟩⟩

/-- cat.product-examples.preorder.proof step 3. Reverse all arrows. -/
theorem coproduct_iff (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (p q n : ThinOb hr ht) :
    (∃ (i₁ : p ⟶ n) (i₂ : q ⟶ n), Coproduct i₁ i₂) ↔ IsJoin r p q n := by
  constructor
  · rintro ⟨i₁, i₂, test⟩
    refine ⟨⟨i₁.holds, i₂.holds⟩, fun s hp hq => ?_⟩
    obtain ⟨k, _, _⟩ := test s ⟨hp⟩ ⟨hq⟩
    exact k.holds
  · rintro ⟨⟨hp, hq⟩, least⟩
    exact ⟨⟨hp⟩, ⟨hq⟩, fun s a b => ⟨⟨least s a.holds b.holds⟩, ⟨ends _ _, ends _ _⟩,
      fun _ _ => ends _ _⟩⟩

/-- cat.product-examples.preorder.proof step 4. -/
theorem meets_iff (ht : ∀ a b c, r a b → r b c → r a c) {p q m : P} (h : IsMeet r p q m) (m' : P) :
    IsMeet r p q m' ↔ r m m' ∧ r m' m := by
  constructor
  · exact fun h' => ⟨h'.2 m h.1.1 h.1.2, h.2 m' h'.1.1 h'.1.2⟩
  · rintro ⟨up, down⟩
    exact ⟨⟨ht _ _ _ down h.1.1, ht _ _ _ down h.1.2⟩, fun s hp hq => ht _ _ _ (h.2 s hp hq) up⟩

/-- cat.product-examples.preorder.proof step 4, with the relation reversed. -/
theorem joins_iff (ht : ∀ a b c, r a b → r b c → r a c) {p q n : P} (h : IsJoin r p q n) (n' : P) :
    IsJoin r p q n' ↔ r n n' ∧ r n' n :=
  (meets_iff (r := fun a b => r b a) (fun a b c h k => ht c b a k h) h n').trans and_comm

/-- cat.product-examples.preorder.proof steps 1–4, partial orders, and the example on divisibility. -/
theorem preorder :
    (∀ (P : Type u) (r : P → P → Prop) (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      (p q : ThinOb hr ht),
      (∀ m, (∃ (p₁ : m ⟶ p) (p₂ : m ⟶ q), Binary p₁ p₂) ↔ IsMeet r p q m) ∧
      (∀ n, (∃ (i₁ : p ⟶ n) (i₂ : q ⟶ n), Coproduct i₁ i₂) ↔ IsJoin r p q n) ∧
      (∀ (a b : ThinOb hr ht) (f g : a ⟶ b), f = g) ∧
      (∀ m, IsMeet r p q m → ∀ m', IsMeet r p q m' ↔ r m m' ∧ r m' m) ∧
      (∀ n, IsJoin r p q n → ∀ n', IsJoin r p q n' ↔ r n n' ∧ r n' n) ∧
      ((∀ a b, r a b → r b a → a = b) →
        (∀ m m', IsMeet r p q m → IsMeet r p q m' → m = m') ∧
        ∀ n n', IsJoin r p q n → IsJoin r p q n' → n = n')) ∧
    (IsMeet (· ∣ ·) (4 : ℤ) 6 2 ∧ IsMeet (· ∣ ·) (4 : ℤ) 6 (-2) ∧ IsJoin (· ∣ ·) (4 : ℤ) 6 12 ∧
      IsJoin (· ∣ ·) (4 : ℤ) 6 (-12)) := by
  refine ⟨fun P r hr ht p q => ⟨product_iff hr ht p q, coproduct_iff hr ht p q, fun _ _ => ends,
    fun m h => meets_iff ht h, fun n h => joins_iff ht h, fun anti => ⟨fun m m' h h' => ?_,
      fun n n' h h' => ?_⟩⟩, ?_⟩
  · have both := (meets_iff ht h m').mp h'
    exact anti _ _ both.1 both.2
  · have both := (joins_iff ht h n').mp h'
    exact anti _ _ both.1 both.2
  · have trans (a b c : ℤ) (h : a ∣ b) (k : b ∣ c) : a ∣ c := h.trans k
    have two : IsMeet (· ∣ ·) (4 : ℤ) 6 2 :=
      ⟨⟨by decide, by decide⟩, fun s h k => by simpa using dvd_sub k h⟩
    have twelve : IsJoin (· ∣ ·) (4 : ℤ) 6 12 := ⟨⟨by decide, by decide⟩, fun s h k => by omega⟩
    exact ⟨two, (meets_iff trans two _).mpr ⟨by decide, by decide⟩, twelve,
      (joins_iff trans twelve _).mpr ⟨by decide, by decide⟩⟩

/-- cat.product-examples.entailment. The category `Prop_L`. `truth m X` says that the sentence `X` is
true in the structure `m`. -/
abbrev Sentences {M : Type v} {S : Type u} (truth : M → S → Prop) : Type u :=
  ThinOb (entails_preorder truth).1 (entails_preorder truth).2

/-- cat.product-examples.entailment.proof step 2. -/
theorem conjunction {M : Type v} {S : Type u} (truth : M → S → Prop) (X Y c : S)
    (meaning : ∀ m, truth m c ↔ truth m X ∧ truth m Y) : IsMeet (Entails truth) X Y c :=
  ⟨⟨fun m h => ((meaning m).mp h).1, fun m h => ((meaning m).mp h).2⟩,
    fun _ hX hY m h => (meaning m).mpr ⟨hX m h, hY m h⟩⟩

/-- cat.product-examples.entailment.proof step 3. -/
theorem disjunction {M : Type v} {S : Type u} (truth : M → S → Prop) (X Y d : S)
    (meaning : ∀ m, truth m d ↔ truth m X ∨ truth m Y) : IsJoin (Entails truth) X Y d := by
  refine ⟨⟨fun m h => (meaning m).mpr (Or.inl h), fun m h => (meaning m).mpr (Or.inr h)⟩,
    fun D hX hY m h => ?_⟩
  rcases (meaning m).mp h with x | y
  · exact hX m x
  · exact hY m y

/-- cat.product-examples.entailment.proof steps 1–3. The last clause of each part describes all
products and all coproducts. -/
theorem entailment_products {M : Type v} {S : Type u} (truth : M → S → Prop) (X Y : Sentences truth) :
    (∀ c : Sentences truth, (∀ m, truth m c ↔ truth m X ∧ truth m Y) →
      (∃ (p₁ : c ⟶ X) (p₂ : c ⟶ Y), Binary p₁ p₂) ∧
      ∀ Z : Sentences truth, (∃ (p₁ : Z ⟶ X) (p₂ : Z ⟶ Y), Binary p₁ p₂) ↔ ∀ m, truth m Z ↔ truth m c) ∧
    ∀ d : Sentences truth, (∀ m, truth m d ↔ truth m X ∨ truth m Y) →
      (∃ (i₁ : X ⟶ d) (i₂ : Y ⟶ d), Coproduct i₁ i₂) ∧
      ∀ Z : Sentences truth, (∃ (i₁ : X ⟶ Z) (i₂ : Y ⟶ Z), Coproduct i₁ i₂) ↔ ∀ m, truth m Z ↔ truth m d := by
  have ht := (entails_preorder truth).2
  constructor
  · intro c meaning
    have meet := conjunction truth X Y c meaning
    refine ⟨(product_iff _ ht X Y c).mpr meet, fun Z => ?_⟩
    refine (product_iff _ ht X Y Z).trans ((meets_iff ht meet Z).trans ?_)
    exact ⟨fun h m => ⟨h.2 m, h.1 m⟩, fun h => ⟨fun m => (h m).mpr, fun m => (h m).mp⟩⟩
  · intro d meaning
    have join := disjunction truth X Y d meaning
    refine ⟨(coproduct_iff _ ht X Y d).mpr join, fun Z => ?_⟩
    refine (coproduct_iff _ ht X Y Z).trans ((joins_iff ht join Z).trans ?_)
    exact ⟨fun h m => ⟨h.2 m, h.1 m⟩, fun h => ⟨fun m => (h m).mpr, fun m => (h m).mp⟩⟩

/-- cat.product-examples.missing. The order on `a, b, c, d`, written `0, 1, 2, 3`. -/
def square (x y : Fin 4) : Prop := x = y ∨ (x.val < 2 ∧ 2 ≤ y.val)

instance (x y : Fin 4) : Decidable (square x y) := inferInstanceAs (Decidable (_ ∨ _))

theorem square_order : (∀ a, square a a) ∧ (∀ a b c, square a b → square b c → square a c) ∧
    ∀ a b, square a b → square b a → a = b := by decide

/-- The objects are the elements of the partial order. -/
abbrev Square : Type := ThinOb square_order.1 square_order.2.1

/-- cat.product-examples.missing. The category of sets with at most two members. -/
def AtMostTwo : Type (u + 1) := {X : Type u // ∃ c : X → Fin 2, Function.Injective c}

instance : Category.{u} AtMostTwo.{u} :=
  (cat (finite_sets.{u + 1, u}.1 AtMostTwo.{u} Subtype.val)).toCategory

/-- cat.product-examples.missing, second half. Four functions from a one-element set are needed. -/
theorem no_square (X : AtMostTwo.{u}) (x x' : X.1) (different : x ≠ x') (Q : AtMostTwo.{u})
    (p₁ p₂ : Q ⟶ X) : ¬ Binary p₁ p₂ := by
  intro test
  let one : AtMostTwo.{u} := ⟨PUnit, fun _ => 0, fun _ _ _ => rfl⟩
  let name : Bool → X.1 := fun b => if b then x else x'
  have names : Function.Injective name := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact absurd h.symm different
    · exact absurd h different
    · rfl
  -- Each pair of elements needs an arrow of its own.
  have arrow (b : Bool × Bool) : ∃ m : one ⟶ Q,
      m ≫ p₁ = (⟨fun _ => name b.1, trivial⟩ : Arrow _ one X) ∧
      m ≫ p₂ = (⟨fun _ => name b.2, trivial⟩ : Arrow _ one X) := (test one _ _).exists
  choose m h₁ h₂ using arrow
  let value : Bool × Bool → Q.1 := fun b => Arrow.fn (m b) PUnit.unit
  have values : Function.Injective value := by
    intro b d h
    have left (e : Bool × Bool) : Arrow.fn p₁ (value e) = name e.1 :=
      congrFun (congrArg Arrow.fn (h₁ e)) PUnit.unit
    have right (e : Bool × Bool) : Arrow.fn p₂ (value e) = name e.2 :=
      congrFun (congrArg Arrow.fn (h₂ e)) PUnit.unit
    refine Prod.ext (names ?_) (names ?_)
    · rw [← left, ← left, h]
    · rw [← right, ← right, h]
  -- But `Q` has at most two members.
  obtain ⟨c, hc⟩ := Q.2
  have count := Fintype.card_le_of_injective (c ∘ value) (hc.comp values)
  simp at count

/-- cat.product-examples.missing, both categories. -/
theorem missing :
    ((∀ s, square s 2 ∧ square s 3 ↔ s = 0 ∨ s = 1) ∧ ¬ square 0 1 ∧ ¬ square 1 0 ∧
      (∀ s, ¬ (square s 0 ∧ square s 1)) ∧ (∀ s, square 0 s ∧ square 1 s ↔ s = 2 ∨ s = 3) ∧
      ∀ s, ¬ (square 2 s ∧ square 3 s)) ∧
    ((¬ ∃ (m : Square) (p₁ : m ⟶ (2 : Fin 4)) (p₂ : m ⟶ (3 : Fin 4)), Binary p₁ p₂) ∧
      (¬ ∃ (m : Square) (p₁ : m ⟶ (0 : Fin 4)) (p₂ : m ⟶ (1 : Fin 4)), Binary p₁ p₂) ∧
      (¬ ∃ (n : Square) (i₁ : (show Square from (0 : Fin 4)) ⟶ n)
        (i₂ : (show Square from (1 : Fin 4)) ⟶ n), Coproduct i₁ i₂) ∧
      (¬ ∃ (n : Square) (i₁ : (show Square from (2 : Fin 4)) ⟶ n)
        (i₂ : (show Square from (3 : Fin 4)) ⟶ n), Coproduct i₁ i₂) ∧
      ∀ x y : Square, square x y → ∃ (p₁ : x ⟶ x) (p₂ : x ⟶ y), Binary p₁ p₂) ∧
    ∀ (X : AtMostTwo.{u}) (x x' : X.1), x ≠ x' →
      ¬ ∃ (Q : AtMostTwo.{u}) (p₁ p₂ : Q ⟶ X), Binary p₁ p₂ := by
  have lower : ∀ s, square s 2 ∧ square s 3 ↔ s = 0 ∨ s = 1 := by decide
  have upper : ∀ s, square 0 s ∧ square 1 s ↔ s = 2 ∨ s = 3 := by decide
  have none : ∀ s, ¬ (square s 0 ∧ square s 1) := by decide
  have none' : ∀ s, ¬ (square 2 s ∧ square 3 s) := by decide
  refine ⟨⟨lower, by decide, by decide, none, upper, none'⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨m, h⟩
    obtain ⟨bound, greatest⟩ := (product_iff _ _ _ _ _).mp h
    have zero := greatest (0 : Fin 4) (by decide) (by decide)
    have one := greatest (1 : Fin 4) (by decide) (by decide)
    rcases (lower m).mp bound with rfl | rfl
    · exact absurd one (by decide)
    · exact absurd zero (by decide)
  · rintro ⟨m, h⟩
    exact none m ((product_iff _ _ _ _ _).mp h).1
  · rintro ⟨n, h⟩
    obtain ⟨bound, least⟩ := (coproduct_iff _ _ _ _ _).mp h
    have two := least (2 : Fin 4) (by decide) (by decide)
    have three := least (3 : Fin 4) (by decide) (by decide)
    rcases (upper n).mp bound with rfl | rfl
    · exact absurd three (by decide)
    · exact absurd two (by decide)
  · rintro ⟨n, h⟩
    exact none' n ((coproduct_iff _ _ _ _ _).mp h).1
  · exact fun x y h => (product_iff _ _ _ _ _).mpr ⟨⟨square_order.1 x, h⟩, fun _ hx _ => hx⟩
  · rintro X x x' different ⟨Q, p₁, p₂, test⟩
    exact no_square X x x' different Q p₁ p₂ test

end Preorders


section Sets

/-- cat.product-examples.disjoint-union.proof steps 1 and 2, with each set in its own universe. `Sum` is
the set of tagged members, `Sum.inl x` is `(x, 0)` and `Sum.inr y` is `(y, 1)`. -/
theorem by_cases_on_tag {X : Type u} {Y : Type v} {S : Type w} (f : X → S) (g : Y → S) :
    ∃! m : X ⊕ Y → S, m ∘ Sum.inl = f ∧ m ∘ Sum.inr = g := by
  refine ⟨fun | .inl x => f x | .inr y => g y, ⟨rfl, rfl⟩, ?_⟩
  rintro m ⟨one, two⟩
  funext z
  cases z with
  | inl x => exact congrFun one x
  | inr y => exact congrFun two y

/-- cat.product-examples.disjoint-union. The coproduct in the category of sets, the formula by cases,
the plain union, and the case of an empty set. -/
theorem disjoint_union :
    (∀ X Y : Type u, Coproduct (C := Type u) (↾(Sum.inl : X → X ⊕ Y)) (↾(Sum.inr : Y → X ⊕ Y))) ∧
    (∀ (X : Type u) (Y : Type v) (S : Type w) (f : X → S) (g : Y → S),
      ∃! m : X ⊕ Y → S, m ∘ Sum.inl = f ∧ m ∘ Sum.inr = g) ∧
    (∀ (X : Type u) (Y : Type v) (S : Type w) (m : X ⊕ Y → S) (f : X → S) (g : Y → S),
      m ∘ Sum.inl = f → m ∘ Sum.inr = g → (∀ x, m (.inl x) = f x) ∧ ∀ y, m (.inr y) = g y) ∧
    (¬ ∃ m : PUnit.{u + 1} → Fin 2, (∀ x, m x = 0) ∧ ∀ x, m x = 1) ∧
    (∀ (X : Type u) (Y : Type v), IsEmpty X → Function.Bijective (Sum.inr : Y → X ⊕ Y)) := by
  refine ⟨fun X Y S a b => ?_, fun _ _ _ => by_cases_on_tag, ?_, ?_, ?_⟩
  · obtain ⟨m, ⟨one, two⟩, only⟩ := by_cases_on_tag (fun x => a x) fun y => b y
    refine ⟨↾m, ⟨ConcreteCategory.hom_ext _ _ (congrFun one), ConcreteCategory.hom_ext _ _ (congrFun two)⟩, ?_⟩
    rintro n ⟨one', two'⟩
    have same : (fun z => n z) = m :=
      only _ ⟨funext (types_congr_hom one'), funext (types_congr_hom two')⟩
    exact ConcreteCategory.hom_ext _ _ (congrFun same)
  · rintro X Y S m _ _ rfl rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨m, zero, one⟩
    exact absurd ((zero PUnit.unit).symm.trans (one PUnit.unit)) (by decide)
  · intro X Y none
    refine ⟨fun a b h => Sum.inr.inj h, fun z => ?_⟩
    cases z with
    | inl x => exact none.elim x
    | inr y => exact ⟨y, rfl⟩

/-- Pairs with their coordinates are a product in the category of sets. -/
theorem pairs (X Y : Type u) : Binary (C := Type u) (↾(Prod.fst : X × Y → X)) (↾(Prod.snd : X × Y → Y)) := by
  intro S a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := pair_function (fun s => a s) fun s => b s
  refine ⟨↾m, ⟨ConcreteCategory.hom_ext _ _ (congrFun one), ConcreteCategory.hom_ext _ _ (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  have same : (fun z => n z) = m :=
    only _ ⟨funext (types_congr_hom one'), funext (types_congr_hom two')⟩
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

end Sets

section FiniteOrdinals

/-- cat.examples.finite-sets. The object `n` of `FinOrd`. -/
def FinOrd : Type := ℕ

instance : Category.{0} FinOrd := (cat (finite_sets.{0, 0}.1 ℕ Fin)).toCategory

/-- A function between finite ordinals, as an arrow. -/
def arrow {m n : ℕ} (f : Fin m → Fin n) : (show FinOrd from m) ⟶ (show FinOrd from n) :=
  (⟨f, trivial⟩ : Arrow (U := Fin) (fun _ _ _ => True) m n)

/-- cat.product-examples.finite-ordinals, part 1. The numbers below `m`, and `m + j` for `j < n`. -/
def first (m n : ℕ) (i : Fin m) : Fin (m + n) := ⟨i.1, by omega⟩

def second (m n : ℕ) (j : Fin n) : Fin (m + n) := ⟨m + j.1, by omega⟩

/-- cat.product-examples.finite-ordinals.proof step 1, with `S` any set. -/
theorem add_function (m n : ℕ) {S : Type w} (f : Fin m → S) (g : Fin n → S) :
    ∃! v : Fin (m + n) → S, v ∘ first m n = f ∧ v ∘ second m n = g := by
  refine ⟨fun k => if h : k.1 < m then f ⟨k.1, h⟩ else g ⟨k.1 - m, by omega⟩, ⟨?_, ?_⟩, ?_⟩
  · funext i
    exact dite_eq_left i.2
  · funext j
    have not_below : ¬ m + j.1 < m := by omega
    refine (dite_eq_right not_below).trans (congrArg g (Fin.ext ?_))
    change m + j.1 - m = j.1
    omega
  · rintro v ⟨rfl, rfl⟩
    funext k
    change v k = if h : k.1 < m then v (first m n ⟨k.1, h⟩) else v (second m n ⟨k.1 - m, by omega⟩)
    split
    · rfl
    · refine congrArg v (Fin.ext ?_)
      change k.1 = m + (k.1 - m)
      omega

/-- cat.product-examples.finite-ordinals.proof step 2. Every `k < m * n` has exactly one row `i` and one
place `j`. The row is the largest `i` with `i * n ≤ k`. -/
theorem rows (m n k : ℕ) (hk : k < m * n) :
    (k / n < m ∧ k % n < n ∧ k = k / n * n + k % n) ∧
    ∀ i j, j < n → k = i * n + j → i = k / n ∧ j = k % n := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have below : k / n * n ≤ k := Nat.div_mul_le_self k n
  have split : k = k / n * n + k % n := (Nat.div_add_mod' k n).symm
  have small : k % n < n := Nat.mod_lt k pos
  have above : k < (k / n + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have row : k / n < m := lt_of_mul_lt_mul_right (below.trans_lt hk) (Nat.zero_le n)
  refine ⟨⟨row, small, split⟩, fun i j hj e => ?_⟩
  have below' : i * n ≤ k := by omega
  have above' : k < (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have one : i < k / n + 1 := lt_of_mul_lt_mul_right (below'.trans_lt above) (Nat.zero_le n)
  have two : k / n < i + 1 := lt_of_mul_lt_mul_right (below.trans_lt above') (Nat.zero_le n)
  have same : i = k / n := by omega
  exact ⟨same, by rw [← same] at split; omega⟩

/-- cat.product-examples.finite-ordinals.proof step 2, converse. -/
theorem in_range {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  calc
    i * n + j < i * n + n := by omega
    _ = (i + 1) * n := (Nat.succ_mul i n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n hi

/-- cat.product-examples.finite-ordinals, part 2. The row and the place. -/
def row (m n : ℕ) (k : Fin (m * n)) : Fin m := ⟨k.1 / n, (rows m n k.1 k.2).1.1⟩

def place (m n : ℕ) (k : Fin (m * n)) : Fin n := ⟨k.1 % n, (rows m n k.1 k.2).1.2.1⟩

/-- cat.product-examples.finite-ordinals.proof step 3, with `S` any set. -/
theorem mul_function (m n : ℕ) {S : Type w} (a : S → Fin m) (b : S → Fin n) :
    ∃! u : S → Fin (m * n), row m n ∘ u = a ∧ place m n ∘ u = b := by
  let u : S → Fin (m * n) := fun x => ⟨(a x).1 * n + (b x).1, in_range (a x).2 (b x).2⟩
  have read (x : S) : (a x).1 = (u x).1 / n ∧ (b x).1 = (u x).1 % n :=
    (rows m n (u x).1 (u x).2).2 _ _ (b x).2 rfl
  refine ⟨u, ⟨funext fun x => Fin.ext (read x).1.symm, funext fun x => Fin.ext (read x).2.symm⟩, ?_⟩
  rintro w ⟨rfl, rfl⟩
  exact funext fun x => Fin.ext (rows m n (w x).1 (w x).2).1.2.2

/-- cat.product-examples.finite-ordinals.proof step 4. Count the arrows from `1`. -/
theorem only_product (m n s : ℕ) (p₁ : (show FinOrd from s) ⟶ (show FinOrd from m))
    (p₂ : (show FinOrd from s) ⟶ (show FinOrd from n)) (h : Binary p₁ p₂) : s = m * n := by
  let test : (Fin 1 → Fin s) → (Fin 1 → Fin m) × (Fin 1 → Fin n) :=
    fun u => (Arrow.fn p₁ ∘ u, Arrow.fn p₂ ∘ u)
  have matched : Function.Bijective test := by
    constructor
    · intro u u' e
      have same := sameReadings h (arrow u) (arrow u')
        (Arrow.eq (congrFun (congrArg Prod.fst e))) (Arrow.eq (congrFun (congrArg Prod.snd e)))
      exact congrArg Arrow.fn same
    · rintro ⟨a, b⟩
      obtain ⟨u, ⟨one, two⟩, _⟩ := h (show FinOrd from (1 : ℕ)) (arrow a) (arrow b)
      exact ⟨Arrow.fn u, Prod.ext (congrArg Arrow.fn one) (congrArg Arrow.fn two)⟩
  have count := Fintype.card_of_bijective matched
  simpa using count

/-- cat.product-examples.finite-ordinals.proof step 5. Count the arrows to `2`. -/
theorem only_coproduct (m n s : ℕ) (i₁ : (show FinOrd from m) ⟶ (show FinOrd from s))
    (i₂ : (show FinOrd from n) ⟶ (show FinOrd from s)) (h : Coproduct i₁ i₂) : s = m + n := by
  let test : (Fin s → Fin 2) → (Fin m → Fin 2) × (Fin n → Fin 2) :=
    fun u => (u ∘ Arrow.fn i₁, u ∘ Arrow.fn i₂)
  have matched : Function.Bijective test := by
    constructor
    · intro u u' e
      have same := (h (show FinOrd from (2 : ℕ)) (i₁ ≫ arrow u) (i₂ ≫ arrow u)).unique (y₁ := arrow u)
        (y₂ := arrow u') ⟨rfl, rfl⟩ ⟨Arrow.eq (congrFun (congrArg Prod.fst e).symm),
          Arrow.eq (congrFun (congrArg Prod.snd e).symm)⟩
      exact congrArg Arrow.fn same
    · rintro ⟨a, b⟩
      obtain ⟨u, ⟨one, two⟩, _⟩ := h (show FinOrd from (2 : ℕ)) (arrow a) (arrow b)
      exact ⟨Arrow.fn u, Prod.ext (congrArg Arrow.fn one) (congrArg Arrow.fn two)⟩
  have count := Fintype.card_of_bijective matched
  have powers : 2 ^ s = 2 ^ (m + n) := by
    rw [pow_add]
    simpa using count
  exact Nat.pow_right_injective le_rfl powers

/-- A coproduct is a product in the opposite category. -/
theorem coproduct_op {C : Type u} [Category.{v} C] {X Y P : C} {i₁ : X ⟶ P} {i₂ : Y ⟶ P}
    (h : Coproduct i₁ i₂) : Binary i₁.op i₂.op := by
  intro S a b
  obtain ⟨m, ⟨one, two⟩, only⟩ := h S.unop a.unop b.unop
  refine ⟨m.op, ⟨congrArg Quiver.Hom.op one, congrArg Quiver.Hom.op two⟩, ?_⟩
  rintro n ⟨one', two'⟩
  exact Quiver.Hom.unop_inj (only n.unop ⟨congrArg Quiver.Hom.unop one', congrArg Quiver.Hom.unop two'⟩)

/-- cat.product-examples.finite-ordinals.proof steps 1–5, the opposite category, the example and the
law that duality does not give. -/
theorem finite_ordinals :
    (∀ m n : ℕ, Coproduct (arrow (first m n)) (arrow (second m n))) ∧
    (∀ m n k : ℕ, k < m * n → ∃! ij : ℕ × ℕ, (ij.1 < m ∧ ij.2 < n) ∧ k = ij.1 * n + ij.2) ∧
    (∀ m n : ℕ, (∀ k, k.1 = (row m n k).1 * n + (place m n k).1) ∧
      Binary (arrow (row m n)) (arrow (place m n))) ∧
    (∀ (m n s : ℕ) (i₁ : (show FinOrd from m) ⟶ (show FinOrd from s))
      (i₂ : (show FinOrd from n) ⟶ (show FinOrd from s)), Coproduct i₁ i₂ → s = m + n) ∧
    (∀ (m n s : ℕ) (p₁ : (show FinOrd from s) ⟶ (show FinOrd from m))
      (p₂ : (show FinOrd from s) ⟶ (show FinOrd from n)), Binary p₁ p₂ → s = m * n) ∧
    (∀ m n : ℕ, Binary (arrow (first m n)).op (arrow (second m n)).op) ∧
    ((∀ k, row 2 3 k = ![0, 0, 0, 1, 1, 1] k) ∧ ∀ k, place 2 3 k = ![0, 1, 2, 0, 1, 2] k) ∧
    ((∀ a b c : ℕ, a * (b + c) = a * b + a * c) ∧ 1 + 1 * 1 = 2 ∧ (1 + 1) * (1 + 1) = 4) := by
  have sums (m n : ℕ) : Coproduct (arrow (first m n)) (arrow (second m n)) :=
    coproduct_of _ _ _ fun S f g _ _ => by
      obtain ⟨v, hv, only⟩ := add_function m n f g
      exact ⟨v, ⟨trivial, hv⟩, fun w hw => only w hw.2⟩
  refine ⟨sums, fun m n k hk => ?_, fun m n => ⟨fun k => (rows m n k.1 k.2).1.2.2, ?_⟩, only_coproduct,
    only_product, fun m n => coproduct_op (sums m n), ⟨by decide, by decide⟩, Nat.mul_add, rfl, rfl⟩
  · obtain ⟨⟨hi, hj, e⟩, only⟩ := rows m n k hk
    exact ⟨(k / n, k % n), ⟨⟨hi, hj⟩, e⟩, fun ij h =>
      Prod.ext (only _ _ h.1.2 h.2).1 (only _ _ h.1.2 h.2).2⟩
  · exact binary_of _ _ _ fun S a b _ _ => by
      obtain ⟨u, hu, only⟩ := mul_function m n a b
      exact ⟨u, ⟨trivial, hu⟩, fun w hw => only w hw.2⟩

end FiniteOrdinals

section Graphs

open MultigraphCategory

instance : Category.{max u w} Graph.{u, w} :=
  CatOn.toCategory (Hom := fun G H : Graph.{u, w} => Hom G H)
    { id := Hom.one
      comp := fun f g => g.after f
      id_comp := fun _ => Hom.eq rfl rfl
      comp_id := fun _ => Hom.eq rfl rfl
      assoc := fun _ _ _ => Hom.eq rfl rfl }

/-- cat.product-examples.graphs. Pairs of vertices and pairs of edges. -/
def prodGraph (G : Graph.{u, w}) (H : Graph.{u', w'}) : Graph.{max u u', max w w'} where
  V := G.V × H.V
  E := G.E × H.E
  s e := (G.s e.1, H.s e.2)
  t e := (G.t e.1, H.t e.2)

/-- cat.product-examples.graphs.proof step 1. -/
def graphFst (G : Graph.{u, w}) (H : Graph.{u', w'}) : Hom (prodGraph G H) G :=
  ⟨Prod.fst, Prod.fst, rfl, rfl⟩

def graphSnd (G : Graph.{u, w}) (H : Graph.{u', w'}) : Hom (prodGraph G H) H :=
  ⟨Prod.snd, Prod.snd, rfl, rfl⟩

/-- cat.product-examples.graphs.proof steps 2 and 3. The three graphs may lie in different universes, so
the composites with the projections are written on vertices and on edges. -/
theorem graph_pair (G : Graph.{u, w}) (H : Graph.{u', w'}) (K : Graph.{v, t}) (φ : Hom K G) (ψ : Hom K H) :
    ∃! m : Hom K (prodGraph G H), (Prod.fst ∘ m.onV = φ.onV ∧ Prod.fst ∘ m.onE = φ.onE) ∧
      Prod.snd ∘ m.onV = ψ.onV ∧ Prod.snd ∘ m.onE = ψ.onE := by
  obtain ⟨mV, ⟨v₁, v₂⟩, onlyV⟩ := pair_function φ.onV ψ.onV
  obtain ⟨mE, ⟨e₁, e₂⟩, onlyE⟩ := pair_function φ.onE ψ.onE
  -- Step 3. Read sources and targets in the two entries.
  have source : (prodGraph G H).s ∘ mE = mV ∘ K.s := by
    funext d
    refine Prod.ext ?_ ?_
    · calc
        G.s (mE d).1 = G.s (φ.onE d) := congrArg G.s (congrFun e₁ d)
        _ = φ.onV (K.s d) := congrFun φ.source d
        _ = (mV (K.s d)).1 := (congrFun v₁ (K.s d)).symm
    · calc
        H.s (mE d).2 = H.s (ψ.onE d) := congrArg H.s (congrFun e₂ d)
        _ = ψ.onV (K.s d) := congrFun ψ.source d
        _ = (mV (K.s d)).2 := (congrFun v₂ (K.s d)).symm
  have target : (prodGraph G H).t ∘ mE = mV ∘ K.t := by
    funext d
    refine Prod.ext ?_ ?_
    · calc
        G.t (mE d).1 = G.t (φ.onE d) := congrArg G.t (congrFun e₁ d)
        _ = φ.onV (K.t d) := congrFun φ.target d
        _ = (mV (K.t d)).1 := (congrFun v₁ (K.t d)).symm
    · calc
        H.t (mE d).2 = H.t (ψ.onE d) := congrArg H.t (congrFun e₂ d)
        _ = ψ.onV (K.t d) := congrFun ψ.target d
        _ = (mV (K.t d)).2 := (congrFun v₂ (K.t d)).symm
  refine ⟨⟨mV, mE, source, target⟩, ⟨⟨v₁, e₁⟩, v₂, e₂⟩, ?_⟩
  -- Step 2. The equations fix both components.
  rintro ⟨nV, nE, hs, ht⟩ ⟨⟨a, b⟩, c, d⟩
  obtain rfl : nV = mV := onlyV nV ⟨a, c⟩
  obtain rfl : nE = mE := onlyE nE ⟨b, d⟩
  rfl

theorem graph_binary (G H : Graph.{u, w}) :
    Binary (C := Graph.{u, w}) (P := prodGraph G H) (graphFst G H) (graphSnd G H) := by
  intro K φ ψ
  obtain ⟨m, ⟨⟨a, b⟩, c, d⟩, only⟩ := graph_pair G H K φ ψ
  refine ⟨m, ⟨Hom.eq a b, Hom.eq c d⟩, ?_⟩
  rintro n ⟨rfl, rfl⟩
  exact only n ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- cat.product-examples.graphs, the example. Two vertices and a single edge. -/
def oneEdge : Graph.{0, 0} := ⟨Fin 2, Unit, fun _ => 0, fun _ => 1⟩

/-- cat.product-examples.graphs.proof steps 1–3, the example and the small cases. -/
theorem graph_products :
    (∀ (G : Graph.{u, w}) (H : Graph.{u', w'}),
      (∀ e : (prodGraph G H).E, (prodGraph G H).s e = (G.s e.1, H.s e.2) ∧
        (prodGraph G H).t e = (G.t e.1, H.t e.2)) ∧
      ∀ (K : Graph.{v, t}) (φ : Hom K G) (ψ : Hom K H),
        ∃! m : Hom K (prodGraph G H), (Prod.fst ∘ m.onV = φ.onV ∧ Prod.fst ∘ m.onE = φ.onE) ∧
          Prod.snd ∘ m.onV = ψ.onV ∧ Prod.snd ∘ m.onE = ψ.onE) ∧
    (∀ G H : Graph.{u, w}, Binary (C := Graph.{u, w}) (P := prodGraph G H) (graphFst G H) (graphSnd G H)) ∧
    (Nat.card (prodGraph oneEdge oneEdge).V = 4 ∧ Nat.card (prodGraph oneEdge oneEdge).E = 1 ∧
      (∀ e, (prodGraph oneEdge oneEdge).s e = ((0, 0) : Fin 2 × Fin 2) ∧
        (prodGraph oneEdge oneEdge).t e = ((1, 1) : Fin 2 × Fin 2)) ∧
      ∀ (K : Graph.{u, w}) (φ : Hom K oneEdge) (e : K.E), φ.onV (K.s e) ≠ φ.onV (K.t e)) ∧
    ∀ (G : Graph.{u, w}) (H : Graph.{u', w'}),
      (IsEmpty G.E ∨ IsEmpty H.E → IsEmpty (prodGraph G H).E) ∧
      (IsEmpty G.V ∨ IsEmpty H.V → IsEmpty (prodGraph G H).V) := by
  refine ⟨fun G H => ⟨fun _ => ⟨rfl, rfl⟩, graph_pair G H⟩, graph_binary,
    ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩, fun K φ e same => ?_⟩, fun G H => ⟨?_, ?_⟩⟩
  · change Nat.card (Fin 2 × Fin 2) = 4
    simp
  · change Nat.card (Unit × Unit) = 1
    simp
  · have zero : (0 : Fin 2) = φ.onV (K.s e) := congrFun φ.source e
    have one : (1 : Fin 2) = φ.onV (K.t e) := congrFun φ.target e
    exact absurd (zero.trans (same.trans one.symm)) (by decide)
  · rintro (h | h)
    exacts [⟨fun e => h.false e.1⟩, ⟨fun e => h.false e.2⟩]
  · rintro (h | h)
    exacts [⟨fun x => h.false x.1⟩, ⟨fun x => h.false x.2⟩]

end Graphs

section Idempotents

open SetsWithAction ProductArrows

/-- cat.product-examples.idempotents.proof steps 2–4, for any two functions `e` and `d`. The laws for
arrows into a product are applied to the product of sets. -/
theorem self_map_pair {X Y S : Type v} (e : X ⟶ X) (d : Y ⟶ Y) (s : S ⟶ S) (j : S ⟶ X) (k : S ⟶ Y)
    (hj : s ≫ j = j ≫ e) (hk : s ≫ k = k ≫ d) :
    (times (pairs X Y) (pairs X Y) e d ≫ (↾Prod.fst : X × Y ⟶ X) = (↾Prod.fst : X × Y ⟶ X) ≫ e ∧
      times (pairs X Y) (pairs X Y) e d ≫ (↾Prod.snd : X × Y ⟶ Y) = (↾Prod.snd : X × Y ⟶ Y) ≫ d) ∧
    ∃! m : S ⟶ X × Y, s ≫ m = m ≫ times (pairs X Y) (pairs X Y) e d ∧
      m ≫ (↾Prod.fst : X × Y ⟶ X) = j ∧ m ≫ (↾Prod.snd : X × Y ⟶ Y) = k := by
  have h := pairs X Y
  -- Step 2.
  refine ⟨⟨times_fst h h e d, times_snd h h e d⟩, pairing h j k, ⟨?_, pairing_fst h j k, pairing_snd h j k⟩,
    -- Step 3.
    fun m hm => recognise h hm.2.1 hm.2.2⟩
  -- Step 4.
  calc
    s ≫ pairing h j k = pairing h (s ≫ j) (s ≫ k) := precompose h s j k
    _ = pairing h (j ≫ e) (k ≫ d) := by rw [hj, hk]
    _ = pairing h j k ≫ times h h e d := (timesAfterPair h h j k e d).symm

/-- cat.product-examples.idempotents. `e × d` is `(x, y) ↦ (e(x), d(y))`. -/
theorem times_apply {X Y : Type v} (e : X ⟶ X) (d : Y ⟶ Y) :
    times (pairs X Y) (pairs X Y) e d = ↾fun z : X × Y => (e z.1, d z.2) :=
  (recognise (pairs X Y) (a := ↾Prod.fst ≫ e) (b := ↾Prod.snd ≫ d) rfl rfl).symm

/-- cat.product-examples.idempotents.proof step 1. The interchange law. -/
theorem times_idempotent {X Y : Type v} (e : X ⟶ X) (d : Y ⟶ Y) (he : e ≫ e = e) (hd : d ≫ d = d) :
    times (pairs X Y) (pairs X Y) e d ≫ times (pairs X Y) (pairs X Y) e d =
      times (pairs X Y) (pairs X Y) e d := by
  have h := pairs X Y
  calc
    times h h e d ≫ times h h e d = times h h (e ≫ e) (d ≫ d) := (interchange h).2.1 h h e e d d
    _ = times h h e d := by rw [he, hd]

/-- cat.product-examples.idempotents. The object `(X × Y, e × d)`. -/
def prodIdem (A B : IdemSet.{v}) : IdemSet.{v} where
  carrier := A.carrier × B.carrier
  e z := (A.e z.1, B.e z.2)
  idem := by
    have arrows := times_idempotent (↾A.e) (↾B.e) (ConcreteCategory.hom_ext _ _ (congrFun A.idem))
      (ConcreteCategory.hom_ext _ _ (congrFun B.idem))
    rw [times_apply] at arrows
    exact funext (types_congr_hom arrows)

def idemFst (A B : IdemSet.{v}) : prodIdem A B ⟶ A := (⟨Prod.fst, rfl⟩ : Arrow _ (prodIdem A B) A)

def idemSnd (A B : IdemSet.{v}) : prodIdem A B ⟶ B := (⟨Prod.snd, rfl⟩ : Arrow _ (prodIdem A B) B)

/-- cat.product-examples.idempotents.proof steps 1–4. -/
theorem idem_binary (A B : IdemSet.{v}) : Binary (idemFst A B) (idemSnd A B) := by
  refine binary_of _ _ _ fun S f g hf hg => ?_
  obtain ⟨_, m, ⟨law, one, two⟩, only⟩ := self_map_pair (↾A.e) (↾B.e) (↾S.e) (↾f) (↾g)
    (ConcreteCategory.hom_ext _ _ fun x => congrFun hf x) (ConcreteCategory.hom_ext _ _ fun x => congrFun hg x)
  rw [times_apply] at law
  refine ⟨fun x => m x, ⟨funext (types_congr_hom law), funext (types_congr_hom one),
    funext (types_congr_hom two)⟩, ?_⟩
  rintro n ⟨law', one', two'⟩
  have same := only (↾n) ⟨by rw [times_apply]; exact ConcreteCategory.hom_ext _ _ fun x => congrFun law' x,
    ConcreteCategory.hom_ext _ _ (congrFun one'), ConcreteCategory.hom_ext _ _ (congrFun two')⟩
  exact funext (types_congr_hom same)

/-- x.cat.product-examples.two-categories.solution, part (b), with each set in its own universe. -/
theorem idempotent_pair {X : Type u} {Y : Type v} {S : Type w} (e : X → X) (d : Y → Y) (s : S → S)
    (j : S → X) (k : S → Y) (hj : Commutes s e j) (hk : Commutes s d k) :
    ∃! m : S → X × Y, Commutes s (fun z : X × Y => (e z.1, d z.2)) m ∧
      Prod.fst ∘ m = j ∧ Prod.snd ∘ m = k := by
  obtain ⟨m, ⟨rfl, rfl⟩, only⟩ := pair_function j k
  refine ⟨m, ⟨funext fun z => ?_, rfl, rfl⟩, fun n hn => only n hn.2⟩
  exact Prod.ext (congrFun hj z) (congrFun hk z)

/-- cat.product-examples.idempotents, the example. -/
def collapse : Fin 3 → Fin 3 := ![0, 0, 2]

/-- cat.product-examples.idempotents.proof steps 1–4, the fixed elements, the example, and the remark
that idempotence is used only in step 1. The elements 1, 2, 3 are `0, 1, 2`. -/
theorem idempotents :
    (∀ A B : IdemSet.{v}, (∀ z, (prodIdem A B).e z = (A.e z.1, B.e z.2)) ∧
      Binary (idemFst A B) (idemSnd A B)) ∧
    (∀ (X : Type u) (Y : Type v) (e : X → X) (d : Y → Y),
      (∀ x y, (e x, d y) = (x, y) ↔ e x = x ∧ d y = y) ∧
      (Commutes (fun z : X × Y => (e z.1, d z.2)) e Prod.fst ∧
        Commutes (fun z : X × Y => (e z.1, d z.2)) d Prod.snd) ∧
      ∀ (S : Type w) (s : S → S) (j : S → X) (k : S → Y), Commutes s e j → Commutes s d k →
        ∃! m : S → X × Y, Commutes s (fun z : X × Y => (e z.1, d z.2)) m ∧
          Prod.fst ∘ m = j ∧ Prod.snd ∘ m = k) ∧
    ((∀ x, collapse (collapse x) = collapse x) ∧ Fintype.card (Fin 3 × Fin 2) = 6 ∧
      (∀ z : Fin 3 × Fin 2, (collapse z.1, (0 : Fin 2)) = z ↔ z = (0, 0) ∨ z = (2, 0)) ∧
      (collapse 1, (0 : Fin 2)) = (0, 0)) :=
  ⟨fun A B => ⟨fun _ => rfl, idem_binary A B⟩,
    fun _ _ e d => ⟨fun _ _ => Prod.mk_inj, ⟨rfl, rfl⟩, fun _ s j k => idempotent_pair e d s j k⟩,
    by decide, by decide, by decide, by decide⟩

open MultigraphCategory in
/-- x.cat.product-examples.two-categories.solution, parts (a) and (b). -/
theorem two_categories :
    (∀ G H : Graph.{u, w}, ∃ (P : Graph.{u, w}) (p₁ : P ⟶ G) (p₂ : P ⟶ H), Binary p₁ p₂) ∧
    (∀ (G : Graph.{u, w}) (H : Graph.{u', w'}) (K : Graph.{v, t}) (φ : Hom K G) (ψ : Hom K H),
      ∃! m : Hom K (prodGraph G H), (Prod.fst ∘ m.onV = φ.onV ∧ Prod.fst ∘ m.onE = φ.onE) ∧
        Prod.snd ∘ m.onV = ψ.onV ∧ Prod.snd ∘ m.onE = ψ.onE) ∧
    (∀ A B : IdemSet.{v}, ∃ (P : IdemSet.{v}) (p₁ : P ⟶ A) (p₂ : P ⟶ B), Binary p₁ p₂) ∧
    ∀ (X : Type u) (Y : Type v) (S : Type w) (e : X → X) (d : Y → Y) (s : S → S) (j : S → X) (k : S → Y),
      e ∘ e = e → d ∘ d = d → Commutes s e j → Commutes s d k →
      (∀ z : X × Y, (e (e z.1), d (d z.2)) = (e z.1, d z.2)) ∧
      ∃! m : S → X × Y, Commutes s (fun z : X × Y => (e z.1, d z.2)) m ∧
        Prod.fst ∘ m = j ∧ Prod.snd ∘ m = k :=
  ⟨fun G H => ⟨_, _, _, graph_binary G H⟩, graph_pair, fun A B => ⟨_, _, _, idem_binary A B⟩,
    fun _ _ _ e d s j k he hd hj hk =>
      ⟨fun z => Prod.ext (congrFun he z.1) (congrFun hd z.2), idempotent_pair e d s j k hj hk⟩⟩

end Idempotents

section Slices

open SliceCategories

variable {C : Type u} [Category.{v} C] {X A B : C}

/-- cat.product-examples.slice.proof step 1. Two triangles out of `s` are two arrows that agree after
`f` and `g`, and `s` is the common composite. -/
theorem test_data (f : A ⟶ X) (g : B ⟶ X) {S : C} (a : S ⟶ A) (b : S ⟶ B) (s : S ⟶ X) :
    (a ≫ f = s ∧ b ≫ g = s) ↔ a ≫ f = b ≫ g ∧ s = a ≫ f :=
  ⟨fun h => ⟨h.1.trans h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm.trans h.2.symm⟩⟩

/-- cat.product-examples.slice.proof step 3. The equation over `X` follows from the equation with a
projection. -/
theorem over_free {E S : C} {f : A ⟶ X} {p : E ⟶ A} {e : E ⟶ X} {s : S ⟶ X} {a : S ⟶ A} {m : S ⟶ E}
    (he : p ≫ f = e) (ha : a ≫ f = s) (hm : m ≫ p = a) : m ≫ e = s := by
  calc
    m ≫ e = m ≫ p ≫ f := by rw [he]
    _ = (m ≫ p) ≫ f := (Category.assoc _ _ _).symm
    _ = a ≫ f := by rw [hm]
    _ = s := ha

/-- cat.product-examples.slice.proof steps 1–4, for an object of the slice with two triangles. -/
theorem slice_iff (f g o : Sl X) (p : o ⟶ f) (q : o ⟶ g) :
    Binary p q ↔ Pullback f.arr g.arr (Tri.mid p) (Tri.mid q) := by
  have agree : Tri.mid p ≫ f.arr = Tri.mid q ≫ g.arr := (Tri.comm p).trans (Tri.comm q).symm
  constructor
  · intro test
    refine ⟨agree, fun S a b h => ?_⟩
    let s : Sl X := ⟨S, a ≫ f.arr⟩
    let a' : s ⟶ f := (⟨a, rfl⟩ : Tri s f)
    let b' : s ⟶ g := (⟨b, h.symm⟩ : Tri s g)
    obtain ⟨m, ⟨one, two⟩, only⟩ := test s a' b'
    refine ⟨Tri.mid m, ⟨congrArg Tri.mid one, congrArg Tri.mid two⟩, fun n hn => ?_⟩
    let n' : s ⟶ o := (⟨n, over_free (Tri.comm p) rfl hn.1⟩ : Tri s o)
    exact congrArg Tri.mid (only n' ⟨Tri.eq hn.1, Tri.eq hn.2⟩)
  · intro pull s a b
    have h : Tri.mid a ≫ f.arr = Tri.mid b ≫ g.arr := (Tri.comm a).trans (Tri.comm b).symm
    obtain ⟨m, ⟨one, two⟩, only⟩ := pull.mediate s.dom (Tri.mid a) (Tri.mid b) h
    refine ⟨(⟨m, over_free (Tri.comm p) (Tri.comm a) one⟩ : Tri s o), ⟨Tri.eq one, Tri.eq two⟩, ?_⟩
    exact fun n hn => Tri.eq (only _ ⟨congrArg Tri.mid hn.1, congrArg Tri.mid hn.2⟩)

/-- cat.product-examples.slice.proof step 5. The matching pairs, from `Ferry.book`. -/
theorem matching_pairs {X A B : Type u} (f : A → X) (g : B → X) :
    Pullback (↾f) (↾g) (↾Ferry.train f g) (↾Ferry.sailing f g) := by
  obtain ⟨agree, mediate⟩ := Ferry.book f g
  refine ⟨ConcreteCategory.hom_ext _ _ (congrFun agree), fun S a b h => ?_⟩
  obtain ⟨m, ⟨one, two⟩, only⟩ := mediate S (fun s => a s) (fun s => b s) (funext (types_congr_hom h))
  refine ⟨↾m, ⟨ConcreteCategory.hom_ext _ _ (congrFun one), ConcreteCategory.hom_ext _ _ (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  have same : (fun z => n z) = m :=
    only _ ⟨funext (types_congr_hom one'), funext (types_congr_hom two')⟩
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

/-- cat.product-examples.slice, the coloured sets. `0` is red and `1` is blue. -/
def colourA : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

def colourB : Fin 5 → Fin 2 := ![0, 0, 0, 0, 1]

/-- cat.product-examples.slice.proof steps 1–5, the coloured sets and the small cases. -/
theorem slice_products :
    (∀ (C : Type u) [Category.{v} C] (X A B E : C) (f : A ⟶ X) (g : B ⟶ X) (p : E ⟶ A) (q : E ⟶ B)
      (h : p ≫ f = q ≫ g),
      Binary (C := Sl X) (X := ⟨A, f⟩) (Y := ⟨B, g⟩) (P := ⟨E, p ≫ f⟩)
        (⟨p, rfl⟩ : Tri ⟨E, p ≫ f⟩ ⟨A, f⟩) (⟨q, h.symm⟩ : Tri ⟨E, p ≫ f⟩ ⟨B, g⟩) ↔ Pullback f g p q) ∧
    (∀ (C : Type u) [Category.{v} C] (X : C) (f g o : Sl X) (p : o ⟶ f) (q : o ⟶ g), Binary p q →
      Tri.mid p ≫ f.arr = o.arr ∧ Tri.mid q ≫ g.arr = o.arr ∧
        Pullback f.arr g.arr (Tri.mid p) (Tri.mid q)) ∧
    (∀ (X A B : Type u) (f : A → X) (g : B → X),
      ∃ (p : (⟨Ferry.Tickets f g, ↾fun z => f z.1.1⟩ : Sl X) ⟶ ⟨A, ↾f⟩)
        (q : (⟨Ferry.Tickets f g, ↾fun z => f z.1.1⟩ : Sl X) ⟶ ⟨B, ↾g⟩),
        Tri.mid p = ↾Ferry.train f g ∧ Tri.mid q = ↾Ferry.sailing f g ∧ Binary p q) ∧
    (Fintype.card {z : Fin 5 × Fin 5 // colourA z.1 = colourB z.2 ∧ colourA z.1 = 0} = 8 ∧
      Fintype.card {z : Fin 5 × Fin 5 // colourA z.1 = colourB z.2 ∧ colourA z.1 = 1} = 3 ∧
      Fintype.card (Fin 5 × Fin 5) = 25) ∧
    (∀ (X A B : Type u) (f : A → X) (g : B → X),
      ((∀ x y : X, x = y) → ∀ a b, f a = g b) ∧ ((∀ a b, f a ≠ g b) → IsEmpty (Ferry.Tickets f g))) := by
  refine ⟨fun C _ X A B E f g p q h => slice_iff _ _ _ _ _,
    fun C _ X f g o p q h => ⟨Tri.comm p, Tri.comm q, (slice_iff f g o p q).mp h⟩, fun X A B f g => ?_,
    ⟨by decide, by decide, by decide⟩,
    fun X A B f g => ⟨fun h a b => h _ _, fun h => ⟨fun z => h _ _ z.2⟩⟩⟩
  refine ⟨(⟨↾Ferry.train f g, rfl⟩ : Tri _ _), (⟨↾Ferry.sailing f g, ?_⟩ : Tri _ _), rfl, rfl, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun z => z.2.symm
  · exact (slice_iff _ _ _ _ _).mpr (matching_pairs f g)

end Slices

section Swap

variable {C : Type u} [Category.{v} C] {X P : C} {p₁ p₂ : P ⟶ X}

/-- cat.product-examples.swap.proof step 1. The identity has the same two projections. -/
theorem swap_twice (h : Binary p₁ p₂) {σ : P ⟶ P} (one : σ ≫ p₁ = p₂) (two : σ ≫ p₂ = p₁) :
    σ ≫ σ = 𝟙 P := by
  have first : (σ ≫ σ) ≫ p₁ = p₁ := by rw [Category.assoc, one, two]
  have second : (σ ≫ σ) ≫ p₂ = p₂ := by rw [Category.assoc, two, one]
  exact stay h (σ ≫ σ) first second

/-- cat.product-examples.swap.proof steps 2–4. -/
theorem swap_trivial (h : Binary p₁ p₂) {σ : P ⟶ P} (one : σ ≫ p₁ = p₂) (two : σ ≫ p₂ = p₁) :
    (σ = 𝟙 P ↔ p₁ = p₂) ∧ (p₁ = p₂ ↔ ∀ (S : C) (a b : S ⟶ X), a = b) := by
  -- Step 2.
  have ab : σ = 𝟙 P → p₁ = p₂ := by
    intro e
    rw [← one, e, Category.id_comp]
  -- Step 3.
  have bc : p₁ = p₂ → ∀ (S : C) (a b : S ⟶ X), a = b := by
    intro e S a b
    obtain ⟨u, ⟨ha, hb⟩, _⟩ := h S a b
    calc
      a = u ≫ p₁ := ha.symm
      _ = u ≫ p₂ := by rw [e]
      _ = b := hb
  -- Step 4.
  have ca : (∀ (S : C) (a b : S ⟶ X), a = b) → σ = 𝟙 P := by
    intro small
    have e : p₁ = p₂ := small P p₁ p₂
    exact stay h σ (one.trans e.symm) (two.trans e)
  exact ⟨⟨ab, fun e => ca (bc e)⟩, ⟨bc, fun small => ab (ca small)⟩⟩

/-- cat.product-examples.swap.proof step 5. -/
theorem swap_sets (X : Type u) :
    ((↾(Prod.swap : X × X → X × X)) ≫ (↾Prod.fst : X × X ⟶ X) = ↾Prod.snd ∧
      (↾(Prod.swap : X × X → X × X)) ≫ (↾Prod.snd : X × X ⟶ X) = ↾Prod.fst) ∧
    ((Prod.swap : X × X → X × X) = id ↔ ∀ x x' : X, x = x') := by
  refine ⟨⟨rfl, rfl⟩, fun h x x' => ?_, fun h => funext fun z => Prod.ext (h _ _) (h _ _)⟩
  exact (congrArg Prod.fst (congrFun h (x, x'))).symm

/-- cat.product-examples.swap.proof steps 1–5, with the swap itself, and the closing warning. -/
theorem swap :
    (∀ (C : Type u) [Category.{v} C] (X P : C) (p₁ p₂ : P ⟶ X), Binary p₁ p₂ →
      (∃! σ : P ⟶ P, σ ≫ p₁ = p₂ ∧ σ ≫ p₂ = p₁) ∧
      ∀ σ : P ⟶ P, σ ≫ p₁ = p₂ → σ ≫ p₂ = p₁ →
        (σ ≫ σ = 𝟙 P ∧ ∃ i : P ≅ P, i.hom = σ ∧ i.inv = σ) ∧
        (σ = 𝟙 P ↔ p₁ = p₂) ∧ (p₁ = p₂ ↔ ∀ (S : C) (a b : S ⟶ X), a = b)) ∧
    (∀ (X : Type u) (σ : X × X ⟶ X × X), σ ≫ (↾Prod.fst : X × X ⟶ X) = ↾Prod.snd →
      σ ≫ (↾Prod.snd : X × X ⟶ X) = ↾Prod.fst →
      (∀ x x' : X, σ (x, x') = (x', x)) ∧ (σ = 𝟙 (X × X) ↔ ∀ x x' : X, x = x')) ∧
    ∀ (C : Type u) [Category.{v} C] (X P : C) (p₁ p₂ : P ⟶ X), Binary p₁ p₂ →
      ∀ i : P ≅ P, i.hom ≫ p₁ = p₁ → i.hom ≫ p₂ = p₂ → i.hom = 𝟙 P := by
  refine ⟨fun C _ X P p₁ p₂ h => ⟨h P p₂ p₁, fun σ one two => ?_⟩, fun X σ one two => ?_,
    fun C _ X P p₁ p₂ h i => stay h i.hom⟩
  · have twice := swap_twice h one two
    exact ⟨⟨twice, ⟨σ, σ, twice, twice⟩, rfl, rfl⟩, swap_trivial h one two⟩
  · obtain ⟨⟨one', two'⟩, small⟩ := swap_sets X
    have same : σ = ↾(Prod.swap : X × X → X × X) := (pairs X X _ _ _).unique ⟨one, two⟩ ⟨one', two'⟩
    refine ⟨fun x x' => types_congr_hom same (x, x'), ?_⟩
    rw [← small, same]
    exact ⟨fun h => funext (types_congr_hom h), fun h => ConcreteCategory.hom_ext _ _ (congrFun h)⟩

end Swap

section Injections

/-- cat.product-examples.injections. A ring, as an object. -/
structure Rg : Type (u + 1) where
  carrier : Type u
  [ring : Ring carrier]

attribute [instance] Rg.ring

/-- cat.examples.rings-and-boolean-algebras, part 1. The category `Ring`. -/
instance : Category.{u} Rg.{u} :=
  (cat (rings_and_boolean_algebras.{u + 1, u}.1 Rg.{u} fun R => R.carrier)).toCategory

/-- cat.product-examples.injections.witness step 1, for a ring in any universe. Only the rule for sums
and the rule for `1` are used. -/
theorem one_element {S : Type u} [Ring S] (f : ZMod 2 → S) (g : ZMod 3 → S)
    (fadd : ∀ a b, f (a + b) = f a + f b) (gadd : ∀ a b, g (a + b) = g a + g b) (fone : f 1 = 1)
    (gone : g 1 = 1) (s : S) : s = 0 := by
  have fzero : f 0 = 0 := by simpa using fadd 0 0
  have gzero : g 0 = 0 := by simpa using gadd 0 0
  have two : (1 : S) + 1 = 0 := by
    calc
      (1 : S) + 1 = f (1 + 1) := by rw [fadd, fone]
      _ = f 0 := congrArg f (by decide)
      _ = 0 := fzero
  have three : (1 : S) + 1 + 1 = 0 := by
    calc
      (1 : S) + 1 + 1 = g (1 + 1 + 1) := by rw [gadd, gadd, gone]
      _ = g 0 := congrArg g (by decide)
      _ = 0 := gzero
  have zero : (1 : S) = 0 := by
    calc
      (1 : S) = (1 + 1 + 1) - (1 + 1) := by abel
      _ = 0 := by rw [three, two, sub_zero]
  calc
    s = s * 1 := (mul_one s).symm
    _ = s * 0 := by rw [zero]
    _ = 0 := mul_zero s

/-- The only function to the zero ring is a homomorphism. -/
def toZero (R : Rg.{0}) : R ⟶ (⟨PUnit⟩ : Rg.{0}) :=
  (⟨fun _ => PUnit.unit, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩⟩ : Arrow (U := fun R : Rg.{0} => R.carrier)
    (fun _ _ f => RingMap f) R ⟨PUnit⟩)

/-- cat.product-examples.injections.witness step 2. -/
theorem zero_ring : Coproduct (toZero ⟨ZMod 2⟩) (toZero ⟨ZMod 3⟩) := by
  refine coproduct_of _ _ _ fun S f g hf hg => ?_
  have all (s t : S.carrier) : s = t :=
    (one_element f g hf.add hg.add hf.one hg.one s).trans
      (one_element f g hf.add hg.add hf.one hg.one t).symm
  exact ⟨fun _ => 0, ⟨⟨fun _ _ => all _ _, fun _ _ => all _ _, all _ _⟩, funext fun _ => all _ _,
    funext fun _ => all _ _⟩, fun _ _ => funext fun _ => all _ _⟩

/-- cat.product-examples.injections, "what is missing". If there is an arrow `Y ⟶ X`, the first
injection has an arrow back, and so it is injective. -/
theorem injective_if_arrow {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}
    (K : IsConcrete U Adm) {X Y P : Ob} (i₁ : Arrow Adm X P) (i₂ : Arrow Adm Y P)
    (h : @Coproduct Ob (cat K).toCategory X Y P i₁ i₂) (g : Arrow Adm Y X) :
    Function.Injective i₁.fn := by
  let _ := (cat K).toCategory
  obtain ⟨m, ⟨back, _⟩, _⟩ := h X (𝟙 X) g
  have one (x : U X) : Arrow.fn m (i₁.fn x) = x := congrFun (congrArg Arrow.fn back) x
  intro x y e
  rw [← one x, ← one y, e]

/-- cat.product-examples.injections.witness steps 1–3 and the closing remark. The claim is stated for
categories made from sets with admissible functions. -/
theorem injections :
    (Coproduct (toZero ⟨ZMod 2⟩) (toZero ⟨ZMod 3⟩) ∧
      ¬ Function.Injective (Arrow.fn (toZero ⟨ZMod 2⟩)) ∧ ¬ Function.Injective (Arrow.fn (toZero ⟨ZMod 3⟩)) ∧
      ¬ CategoryTheory.Mono (toZero ⟨ZMod 2⟩)) ∧
    ¬ ∀ (Ob : Type 1) (U : Ob → Type) (Adm : ∀ A B : Ob, (U A → U B) → Prop) (K : IsConcrete U Adm)
      (X Y P : Ob) (i₁ : Arrow Adm X P) (i₂ : Arrow Adm Y P),
      @Coproduct Ob (cat K).toCategory X Y P i₁ i₂ → Function.Injective i₁.fn ∧ Function.Injective i₂.fn := by
  have two : ¬ Function.Injective (Arrow.fn (toZero ⟨ZMod 2⟩)) := fun h =>
    absurd (h (a₁ := (0 : ZMod 2)) (a₂ := (1 : ZMod 2)) rfl) (by decide)
  have three : ¬ Function.Injective (Arrow.fn (toZero ⟨ZMod 3⟩)) := fun h =>
    absurd (h (a₁ := (0 : ZMod 3)) (a₂ := (1 : ZMod 3)) rfl) (by decide)
  refine ⟨⟨zero_ring, two, three, fun monic => ?_⟩, fun claim => two (claim _ _ _ _ _ _ _ _ _ zero_ring).1⟩
  let left : (⟨ZMod 2 × ZMod 2⟩ : Rg.{0}) ⟶ ⟨ZMod 2⟩ :=
    (⟨Prod.fst, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩⟩ : Arrow (U := fun R : Rg.{0} => R.carrier)
      (fun _ _ f => RingMap f) ⟨ZMod 2 × ZMod 2⟩ ⟨ZMod 2⟩)
  let right : (⟨ZMod 2 × ZMod 2⟩ : Rg.{0}) ⟶ ⟨ZMod 2⟩ :=
    (⟨Prod.snd, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩⟩ : Arrow (U := fun R : Rg.{0} => R.carrier)
      (fun _ _ f => RingMap f) ⟨ZMod 2 × ZMod 2⟩ ⟨ZMod 2⟩)
  have same : left = right := monic.right_cancellation left right rfl
  have value : (0 : ZMod 2) = 1 := congrFun (congrArg Arrow.fn same) ((0, 1) : ZMod 2 × ZMod 2)
  exact absurd value (by decide)

end Injections

end Arche.Lessons.Category.ProductExamples
