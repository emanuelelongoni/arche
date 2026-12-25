import Arche.Lessons.First.W1Types.Inductive

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
section "What was missing". The type of an equation, `Id a b`, is the inductive type of
`logic.typed.paths`, with values in `Type` and used only through its recursor `J`. The types `Two`,
`Plus A B` and `N` and the notion of a universe are those of the certificate of `logic.typed.disjoint`.
Lean's own `=` stands only where two terms compute to the same.
-/

noncomputable section

namespace Arche.Developments.AWorldOfPoints.Claim2
open Arche.Lessons.First.W1Types
open Paths (Id refl transport inv)
open Inductive (Two Plus N Universe ap pred zero_ne_succ)

universe u v w w'

variable {U : Type u} {El : U → Type v}

/-- From `s(m) = s(n)` one gets `P(s(m)) = P(s(n))`, and this is `m = n`. -/
def succInj {m n : N} (p : Id (N.s m) (N.s n)) : Id m n := ap pred p

/-- The answer for `s(m)` and `s(n)`, made from the one for `m` and `n` -/
def next {m n : N} (d : Plus (Id m n) (Id m n → Empty)) :
    Plus (Id (N.s m) (N.s n)) (Id (N.s m) (N.s n) → Empty) :=
  Plus.rec (fun p => .inl (ap N.s p)) (fun h => .inr fun q => h (succInj q)) d

/-- The function that decides, by recursion on `m` and then on `n` -/
def decide (𝒰 : Universe U El) : ∀ m n : N, Plus (Id m n) (Id m n → Empty) :=
  N.rec
    (N.rec (.inl (refl _)) fun n _ => .inr (zero_ne_succ 𝒰 n))
    fun m ih => N.rec (.inr fun q => zero_ne_succ 𝒰 m (inv q)) fun n _ => next (ih n)

/-- The claim `m2`, for every universe `U` that contains `0` and `1`; and there is one. It does not
depend on any axioms. -/
theorem certificate :
    (∀ (U : Type u) (El : U → Type v) (𝒰 : Universe U El),
      -- the family `F`, and the transport along `p : 0 = 1`
      (∃ F : N → U, F .zero = 𝒰.one ∧ (∀ n, F (.s n) = 𝒰.bot) ∧
        Nonempty (Id N.zero (.s .zero) → El (F .zero) → El (F (.s .zero)))) ∧
      -- telling things apart
      Nonempty (Id Two.tt Two.ff → Empty) ∧
      Nonempty (∀ n : N, Id N.zero (N.s n) → Empty) ∧
      (∀ (A : Type w) (B : Type w'),
        Nonempty (∀ (a : A) (b : B), Id (Plus.inl a : Plus A B) (Plus.inr b) → Empty)) ∧
      -- the function that decides, with its answers
      ∃ dec : ∀ m n : N, Plus (Id m n) (Id m n → Empty),
        dec .zero .zero = .inl (refl _) ∧ (∀ n, ∃ h, dec .zero (.s n) = .inr h) ∧
        (∀ m, ∃ h, dec (.s m) .zero = .inr h) ∧
        (∀ m n p, dec m n = .inl p → dec (.s m) (.s n) = .inl (ap N.s p)) ∧
        ∀ m n h, dec m n = .inr h → ∃ h', dec (.s m) (.s n) = .inr h') ∧
    -- the number before, without a universe
    ((pred .zero = .zero ∧ ∀ n, pred (.s n) = n) ∧
      Nonempty (∀ m n : N, Id (N.s m) (N.s n) → Id m n)) ∧
    -- there is such a universe, so all this holds without an assumption
    Nonempty (Universe Type fun A => A) := by
  refine ⟨fun U El 𝒰 => ?_, ⟨⟨rfl, fun _ => rfl⟩, ⟨fun _ _ => succInj⟩⟩, ⟨Inductive.small⟩⟩
  obtain ⟨h1, h2, h3, -⟩ := Inductive.disjoint.{u, v, w, w'} 𝒰
  let F : N → U := N.rec 𝒰.one fun _ _ => 𝒰.bot
  exact ⟨⟨F, rfl, fun _ => rfl, ⟨fun p => transport (fun n => El (F n)) p⟩⟩, h1, h2, h3,
    decide 𝒰, rfl, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ _ h => congrArg next h,
    fun _ _ _ h => ⟨_, congrArg next h⟩⟩

end Arche.Developments.AWorldOfPoints.Claim2
