import Arche.Lessons.First.W2Laws.Preserved

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim2
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Preserved

/-!
Certificate for the claim `m2` of `dev.alg.laws.preserved.none-and-some`, the entries "yes" in the last
three rows of the table. (The first row, on laws, is the atom `alg.laws.preserved`.)

The signature, the sets of variables and the number of factors of a product are arbitrary. The rule "if
`p = q`, then `t = t'`" is `Implication A p q t t'`.
-/

universe s u v w x y

variable {σ : Signature.{s}} {X : Type x} {Y : Type y}

/-- "To all `x` there is a `y` with `t(x, y) = t'(x, y)`." The variables of the terms are of two sorts,
those of `X` are given and those of `Y` are sought. With one variable of each sort this is the statement
in the table. -/
def Existence (A : Alg.{s, u} σ) (t t' : Term σ (X ⊕ Y)) : Prop :=
  ∀ a : X → A, ∃ b : Y → A, value (Sum.elim a b) t = value (Sum.elim a b) t'

/-- "Always `t = t'` or `p = q`." -/
def Choice (A : Alg.{s, u} σ) (t t' p q : Term σ X) : Prop :=
  ∀ a : X → A, value a t = value a t' ∨ value a p = value a q

/-- Existence passes to an image: lift the given elements, take a partner there, and send it down. -/
theorem existence_image {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} {t t' : Term σ (X ⊕ Y)}
    (H : Existence A t t') (f : Hom A B) (hf : Function.Surjective f) : Existence B t t' := by
  intro a
  choose c hc using fun i => hf (a i)
  obtain ⟨b, hb⟩ := H c
  refine ⟨fun j => f (b j), ?_⟩
  have e : Sum.elim a (fun j => f (b j)) = fun z => f (Sum.elim c b z) := by
    funext z
    cases z with
    | inl i => exact (hc i).symm
    | inr j => rfl
  rw [e, ← f.map_value, ← f.map_value, hb]

/-- Existence passes to a product: take a partner in each component. -/
theorem existence_prod {I : Type w} {A : I → Alg.{s, u} σ} {t t' : Term σ (X ⊕ Y)}
    (H : ∀ i, Existence (A i) t t') : Existence (prod A) t t' := by
  intro a
  choose b hb using fun i => H i (fun j => a j i)
  refine ⟨fun j i => b i j, funext fun i => ?_⟩
  rw [value_prod, value_prod]
  have e : (fun z => (Sum.elim a (fun j i => b i j) : X ⊕ Y → prod A) z i) =
      Sum.elim (fun j => a j i) (b i) := by
    funext z
    cases z <;> rfl
  rw [e]
  exact hb i

/-- A choice passes to a part, whose elements are elements of the whole. -/
theorem choice_sub {A : Alg.{s, u} σ} {t t' p q : Term σ X} (H : Choice A t t' p q) (U : Subalg A) :
    Choice U.alg t t' p q := by
  intro a
  refine (H fun i => (a i).1).imp (fun h => Subtype.ext ?_) (fun h => Subtype.ext ?_) <;>
    rwa [value_sub, value_sub]

/-- A choice passes to an image: lift the elements. -/
theorem choice_image {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} {t t' p q : Term σ X}
    (H : Choice A t t' p q) (f : Hom A B) (hf : Function.Surjective f) : Choice B t t' p q := by
  intro b
  choose a ha using fun i => hf (b i)
  obtain rfl : (fun i => f (a i)) = b := funext ha
  refine (H a).imp (fun h => ?_) (fun h => ?_) <;> rw [← f.map_value, ← f.map_value, h]

/-- The claim `m2`. -/
theorem certificate (σ : Signature.{s}) (X : Type x) (Y : Type y) :
    -- the rule "if `p = q`, then `t = t'`" passes to subalgebras and to products
    (∀ p q t t' : Term σ X,
      (∀ A : Alg.{s, u} σ, Implication A p q t t' → ∀ U : Subalg A, Implication U.alg p q t t') ∧
      ∀ (I : Type w) (A : I → Alg.{s, u} σ), (∀ i, Implication (A i) p q t t') →
        Implication (prod A) p q t t') ∧
    -- "to all `x` there is a `y` with `t(x, y) = t'(x, y)`" passes to images and to products
    (∀ t t' : Term σ (X ⊕ Y),
      (∀ (A : Alg.{s, u} σ) (B : Alg.{s, v} σ) (f : Hom A B), Function.Surjective f →
        Existence A t t' → Existence B t t') ∧
      ∀ (I : Type w) (A : I → Alg.{s, u} σ), (∀ i, Existence (A i) t t') →
        Existence (prod A) t t') ∧
    -- "for all values `t = t'` or `p = q`" passes to subalgebras and to images
    (∀ t t' p q : Term σ X,
      (∀ A : Alg.{s, u} σ, Choice A t t' p q → ∀ U : Subalg A, Choice U.alg t t' p q) ∧
      ∀ (A : Alg.{s, u} σ) (B : Alg.{s, v} σ) (f : Hom A B), Function.Surjective f →
        Choice A t t' p q → Choice B t t' p q) :=
  ⟨fun p q t t' => implications_pass p q t t',
    fun _ _ => ⟨fun _ _ f hf H => existence_image H f hf, fun _ _ H => existence_prod H⟩,
    fun _ _ _ _ => ⟨fun _ H U => choice_sub H U, fun _ _ f hf H => choice_image H f hf⟩⟩

end Arche.Developments.NoneAndSome.Claim2
