import Arche.Lessons.First.W1Types.Quantifiers

set_option autoImplicit false

namespace Arche.Developments.EachItsOwn.Claim3

/-!
Certificate for the claim `m3` of `dev.logic.objects.dependent.each-its-own`, stated in the section
"Moving things about", and for what the section "An answer for each" says about the way back in the
fourth law. The functions are written here with Lean's own types, and `certificate` does
not depend on any axioms. That the same terms have their types in the calculus of
`logic.lambda.dependent-types` is `terms_in_calculus`, taken from the certificate of
`logic.typed.quantifiers`.
-/

universe u v w

section
variable {A : Type u} {B : A → Type v}

/-- `λ x. λ y. f (x, y)` -/
def curry {C : (x : A) → B x → Type w} (f : (p : Σ x, B x) → C p.1 p.2) : (x : A) → (y : B x) → C x y :=
  fun x y => f ⟨x, y⟩

/-- `λ p. g (π₁ p) (π₂ p)` -/
def uncurry {C : (x : A) → B x → Type w} (g : (x : A) → (y : B x) → C x y) :
    (p : Σ x, B x) → C p.1 p.2 :=
  fun p => g p.1 p.2

/-- `(λ x. π₁ (h x), λ x. π₂ (h x))` -/
def choose {D : Type v} {R : A → D → Type w} (h : (x : A) → Σ y : D, R x y) :
    Σ f : A → D, (x : A) → R x (f x) :=
  ⟨fun x => (h x).1, fun x => (h x).2⟩

/-- `λ x. ((π₁ k) x, (π₂ k) x)` -/
def unchoose {D : Type v} {R : A → D → Type w} (k : Σ f : A → D, (x : A) → R x (f x)) :
    (x : A) → Σ y : D, R x y :=
  fun x => ⟨k.1 x, k.2 x⟩

/-- `λ q. λ f. (π₂ q) (f (π₁ q))` -/
def against (q : Σ x, (B x → Empty)) : ((x : A) → B x) → Empty :=
  fun f => q.2 (f q.1)

end

set_option linter.checkUnivs false in
/-- A function back in the fourth law, for all types: from "not every `x` has `B`" to "some `x` has not
`B`". It is only assumed, never given. -/
abbrev Back : Type (max (u + 1) (v + 1)) :=
  (A : Type u) → (B : A → Type v) → (((x : A) → B x) → Empty) → Σ x, (B x → Empty)

/-- It would give a function from `¬¬A` to `A`: take the empty type for every `B(x)`. -/
def fromNotNot (e : Back.{u, v}) (A : Type u) : ((A → Empty) → Empty) → A :=
  fun k => (e A (fun _ => PEmpty) fun f => k fun x => (f x).elim).1

/-- The element of `¬¬(P + ¬P)` -/
def merchant (P : Type u) : ((P ⊕ (P → Empty)) → Empty) → Empty :=
  fun k => k (.inr fun p => k (.inl p))

/-- The claim `m3`, with `Empty` for the type `0`. It does not depend on any axioms. -/
theorem certificate (A : Type u) (B : A → Type v) :
    -- 1. a function of a pair, and a function whose values are functions
    (∀ C : (x : A) → B x → Type w,
      ∃ (F : ((p : Σ x, B x) → C p.1 p.2) → (x : A) → (y : B x) → C x y)
        (G : ((x : A) → (y : B x) → C x y) → (p : Σ x, B x) → C p.1 p.2),
        (F = fun f x y => f ⟨x, y⟩) ∧ (G = fun g p => g p.1 p.2) ∧
          (∀ f, G (F f) = f) ∧ ∀ g, F (G g) = g) ∧
    -- 2. choice
    (∀ (D : Type v) (R : A → D → Type w),
      ∃ (F : ((x : A) → Σ y : D, R x y) → Σ f : A → D, (x : A) → R x (f x))
        (G : (Σ f : A → D, (x : A) → R x (f x)) → (x : A) → Σ y : D, R x y),
        (F = fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩) ∧
          (G = fun k x => ⟨k.1 x, k.2 x⟩) ∧ (∀ h, G (F h) = h) ∧ ∀ k, F (G k) = k) ∧
    -- 3. the first law with the empty type for every `C(x, y)`
    (∃ (F : ((Σ x, B x) → Empty) → (x : A) → B x → Empty)
        (G : ((x : A) → B x → Empty) → (Σ x, B x) → Empty),
        (F = fun f x y => f ⟨x, y⟩) ∧ (G = fun g p => g p.1 p.2)) ∧
    -- 4. an example against `B`
    (∃ F : (Σ x, (B x → Empty)) → ((x : A) → B x) → Empty, F = fun q f => q.2 (f q.1)) ∧
    -- 5. a function back in the fourth law, for all types, would give one from `¬¬A` to `A` for every
    -- type `A`, with the empty type for every `B(x)`; `¬¬(P + ¬P)` has an element; so it would give
    -- an element of `P + ¬P` for every type `P`
    (∃ (F : Back.{u, v} → (A : Type u) → ((A → Empty) → Empty) → A)
        (c : (P : Type u) → ((P ⊕ (P → Empty)) → Empty) → Empty)
        (G : Back.{u, v} → (P : Type u) → P ⊕ (P → Empty)),
        (F = fun e A k => (e A (fun _ => PEmpty) fun f => k fun x => (f x).elim).1) ∧
          (c = fun _ k => k (.inr fun p => k (.inl p))) ∧ G = fun e P => F e _ (c P)) :=
  ⟨fun _ => ⟨curry, uncurry, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => ⟨choose, unchoose, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨curry (C := fun _ _ => Empty), uncurry (C := fun _ _ => Empty), rfl, rfl⟩, ⟨against, rfl⟩,
    ⟨fromNotNot, merchant, fun e P => fromNotNot e _ (merchant P), rfl, rfl, rfl⟩⟩

open Arche.Lessons Arche.Lessons.TypesAndTruth.DependentTypes
open Arche.Lessons.TypesAndTruth.DependentTypes.Tm Arche.Lessons.TypesAndTruth.DependentTypes.Judg
open Arche.Lessons.TypesAndTruth.EgDependentTypes
open Arche.Lessons.First Arche.Lessons.First.W1Types.Quantifiers

/-- The same terms in the calculus: for types `A` and `B(x)` in any context they have the types of the
page, by the rules for dependent types. This is the certificate of `logic.typed.quantifiers`, which
also contains the functions as closed terms. -/
theorem terms_in_calculus {s : Prop} {Γ : Ctx} {A B : Tm} (hA : Der s (ty Γ A))
    (hB : Der s (ty (A :: Γ) B)) :
    (∀ C, Der s (ty (B :: A :: Γ) C) →
      (∀ f, Der s (tm Γ f (onPairs A B C)) → Der s (tm Γ (W1Types.Quantifiers.curry A B f) (onTwo A B C))) ∧
      (∀ g, Der s (tm Γ g (onTwo A B C)) →
        Der s (tm Γ (W1Types.Quantifiers.uncurry A B g) (onPairs A B C)))) ∧
    (∀ D R, Der s (ty Γ D) → Der s (ty (D.wk :: A :: Γ) R) →
      (∀ h, Der s (tm Γ h (someY A D R)) → Der s (tm Γ (choice A h) (someF A D R))) ∧
      (∀ k, Der s (tm Γ k (someF A D R)) → Der s (tm Γ (unchoice A k) (someY A D R)))) ∧
    ((∀ f, Der s (tm Γ f (arr (.sig A B) .bot)) →
        Der s (tm Γ (W1Types.Quantifiers.curry A B f) (.pi A (arr B .bot)))) ∧
      (∀ g, Der s (tm Γ g (.pi A (arr B .bot))) →
        Der s (tm Γ (W1Types.Quantifiers.uncurry A B g) (arr (.sig A B) .bot)))) ∧
    (∀ q, Der s (tm Γ q (.sig A (arr B .bot))) →
      Der s (tm Γ (W1Types.Quantifiers.against A B q) (arr (.pi A B) .bot))) :=
  terms hA hB

end Arche.Developments.EachItsOwn.Claim3
