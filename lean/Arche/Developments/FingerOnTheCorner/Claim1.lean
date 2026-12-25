import Arche.Lessons.First.W1Types.Paths
import Mathlib.Data.Nat.Notation

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.logic.objects.identity.finger-on-the-corner`, stated in the
sections "One way to make, one way to use" and "Paths". The type of an equation, written `a ≐ b`, is the
inductive type of `logic.typed.paths`, with values in `Type`. Everything about its elements is proved
with its recursor `J`; there is no pattern matching on them. Lean's own equality `=` stands only where
two terms compute to the same, with the proof `rfl`.
-/

namespace Arche.Developments.FingerOnTheCorner.Claim1
open Arche.Lessons.First.W1Types.Paths

universe u v w

noncomputable section
variable {A : Type u} {B : Type v}

/-- An element of `f a = f a'`: the rule J with `C(x, y, q) = (f x = f y)` and `d(x) = refl_(f x)` -/
def ap (f : A → B) {a a' : A} (q : a ≐ a') : f a ≐ f a' :=
  J (C := fun x y _ => f x ≐ f y) (fun x => refl (f x)) q

/-- An element of `0 + n = n`, by recursion on `n`, with "the number after" for `f` -/
def zeroAdd (n : ℕ) : 0 + n ≐ n :=
  Nat.rec (motive := fun n => 0 + n ≐ n) (refl 0) (fun _ q => ap Nat.succ q) n

/-- An element of `(p · q)⁻¹ = q⁻¹ · p⁻¹` -/
def invOfComp {a b c : A} (p : a ≐ b) (q : b ≐ c) : inv (comp p q) ≐ comp (inv q) (inv p) :=
  J (C := fun _ y p => ∀ (c : A) (q : y ≐ c), inv (comp p q) ≐ comp (inv q) (inv p))
    (fun _ _ q => inv (compRefl (inv q))) p c q

/-- An element of `(p⁻¹)⁻¹ = p` -/
def invInv {a b : A} (p : a ≐ b) : inv (inv p) ≐ p :=
  J (C := fun _ _ p => inv (inv p) ≐ p) (fun x => refl (refl x)) p

/-- The claim `m1`. It does not depend on any axioms. -/
theorem certificate (A : Type u) :
    -- the rule J, with its computation
    (∀ (C : (x y : A) → x ≐ y → Type v) (d : ∀ x, C x x (refl x)),
      ∃ j : ∀ (a a' : A) (q : a ≐ a'), C a a' q, ∀ a, j a a (refl a) = d a) ∧
    -- an equation can be turned round: `C(x, y, q)` is `y = x`, and `d(x)` is `refl_x`
    (∃ s : ∀ a a' : A, a ≐ a' → a' ≐ a,
      (s = fun _ _ q => J (C := fun x y _ => y ≐ x) (fun x => refl x) q) ∧
        (s = fun _ _ q => inv q) ∧ ∀ a, s a a (refl a) = refl a) ∧
    -- from `a = a'` one gets `f a = f a'`
    (∀ (B : Type v) (f : A → B), ∃ t : ∀ a a' : A, a ≐ a' → f a ≐ f a',
      (t = fun _ _ q => J (C := fun x y _ => f x ≐ f y) (fun x => refl (f x)) q) ∧
        ∀ a, t a a (refl a) = refl (f a)) ∧
    -- `0 + n = n`, where `m + 0` is `m` and `m + n'` is `(m + n)'`
    ((∀ m : ℕ, m + 0 = m) ∧ (∀ m n : ℕ, m + n.succ = (m + n).succ) ∧
      Nonempty (∀ n : ℕ, 0 + n ≐ n)) ∧
    -- backwards and joining: they compute along `refl`
    ((∀ a : A, inv (refl a) = refl a) ∧ (∀ (a c : A) (q : a ≐ c), comp (refl a) q = q)) ∧
    -- the four laws
    (Nonempty (∀ (a b : A) (p : a ≐ b), comp p (refl b) ≐ p) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), comp p (inv p) ≐ refl a) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), comp (inv p) p ≐ refl b) ∧
      Nonempty (∀ (a b c d : A) (p : a ≐ b) (q : b ≐ c) (r : c ≐ d),
        comp (comp p q) r ≐ comp p (comp q r))) ∧
    -- `(p · q)⁻¹ = q⁻¹ · p⁻¹` and `(p⁻¹)⁻¹ = p`
    (Nonempty (∀ (a b c : A) (p : a ≐ b) (q : b ≐ c),
        inv (comp p q) ≐ comp (inv q) (inv p)) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), inv (inv p) ≐ p)) ∧
    -- transport: the rule J with `B(x) → B(y)` for `C(x, y, p)`, and its two properties
    (∀ B : A → Type v,
      (∀ (a b : A) (p : a ≐ b),
        transport B p = J (C := fun x y _ => B x → B y) (fun _ u => u) p) ∧
      (∀ (a : A) (u : B a), transport B (refl a) u = u) ∧
      Nonempty (∀ (a b c : A) (p : a ≐ b) (q : b ≐ c) (u : B a),
        transport B (comp p q) u ≐ transport B q (transport B p u))) :=
  have ⟨h, ⟨h1, h2, h3, h4⟩, ht⟩ := paths.{u, v} A
  ⟨fun _ d => ⟨fun _ _ q => J d q, fun _ => rfl⟩,
    ⟨fun _ _ q => inv q, rfl, rfl, fun _ => rfl⟩,
    fun _ f => ⟨fun _ _ q => ap f q, rfl, fun _ => rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl, ⟨zeroAdd⟩⟩, h, ⟨h1, h3, h2, h4⟩,
    ⟨⟨fun _ _ _ => invOfComp⟩, ⟨fun _ _ => invInv⟩⟩,
    fun B => ⟨fun _ _ _ => rfl, (ht B).1, (ht B).2⟩⟩

end

end Arche.Developments.FingerOnTheCorner.Claim1
