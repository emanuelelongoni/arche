import Arche.Developments.EveryNumberIsZero.Claim3

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.logic.sentences.rules.every-number-is-zero`, stated in "The rules
respect the truth, with nothing in front of you". The structure `S` on the non-empty set `M` is fixed.
-/

namespace Arche.Developments.EveryNumberIsZero.Claim4

open Arche.Lessons.First.W1Sentences.Syntax Arche.Lessons.First.W1Sentences.Rules Claim1 Claim3
open scoped Classical

universe u v w

/-- The claim `m4`. -/
theorem certificate (L : Language.{u, v}) (M : Type w) [Nonempty M] (S : Str L M) :
    -- part 1, to prove "every"
    (∀ (Γ : Finset (Formula L)) (φ : Formula L) (x : ℕ), (∀ γ ∈ Γ, x ∉ γ.free) →
      CorrectIn S (Γ, φ) → CorrectIn S (Γ, .all x φ)) ∧
    -- part 2, to use "some"
    (∀ (Γ : Finset (Formula L)) (φ χ : Formula L) (x : ℕ), (∀ γ ∈ Γ, x ∉ γ.free) → x ∉ χ.free →
      CorrectIn S (Γ, .ex x φ) → CorrectIn S (insert φ Γ, χ) → CorrectIn S (Γ, χ)) ∧
    -- part 3: every other rule respects correctness too, so every line of a derivation is correct
    (∀ (r : Name) (ps : List (Line L)) (c : Line L), Rule r ps c →
      (∀ p ∈ ps, CorrectIn S p) → CorrectIn S c) ∧
    (∀ ls : List (Line L), IsDerivation ls → ∀ c ∈ ls, CorrectIn S c) ∧
    -- the line `⊢ ⊥` is not correct, and so `⊥` is not derivable without assumptions
    ¬ CorrectIn S (∅, .bot) ∧ ¬ Derivable (∅ : Finset (Formula L)) .bot := by
  have bot : ¬ CorrectIn S (∅, .bot) := fun h => h (fun _ => Classical.arbitrary M) (by simp)
  exact ⟨fun _ _ _ hx h => prove_every S hx h, fun _ _ _ _ hx hχ h k => use_some S hx hχ h k,
    fun _ _ _ hr h => rule_correct S hr h,
    fun _ d => d.all_lines (P := CorrectIn S) fun _ _ _ hr h => rule_correct S hr h,
    bot, fun h => bot (derivable_correct S h)⟩

end Arche.Developments.EveryNumberIsZero.Claim4
