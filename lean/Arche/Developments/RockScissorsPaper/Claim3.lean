import Arche.Developments.OneEqualsTwo.Claim2
import Arche.Lessons.First.W2Laws.Derivation
import Arche.Lessons.First.W2Laws.JonssonTarski

set_option autoImplicit false

namespace Arche.Developments.RockScissorsPaper.Claim3

/-!
Certificate for the claim `m3` of `dev.alg.laws.derivation.rock-scissors-paper`, "Which of the two is
it?".

`Laws m l r` are the three laws `l(m(x, y)) = x`, `r(m(x, y)) = y` and `m(l(x), r(x)) = x`, as in the
reading `dev.alg.laws.rank.one-equals-two`. `JonssonTarski.identities` are the same laws as written
terms, and `Derives` means "can be derived from".
-/

open Arche.Developments.OneEqualsTwo.Claim2 (Laws bijective)
open Arche.Lessons.First.W2Laws
open Arche.Lessons.First.W2Laws.Derivation

universe u

/-- The claim `m3`. -/
theorem certificate :
    -- in a finite algebra `m` is a bijection from the pairs to the elements, so `c * c = c` for the
    -- number `c` of elements; there is at most one element, and `x = y` holds
    (∀ (A : Type u) [Finite A] (m : A → A → A) (l r : A → A), Laws m l r →
      (Function.Bijective fun p : A × A => m p.1 p.2) ∧ Nat.card A * Nat.card A = Nat.card A ∧
        Nat.card A ≤ 1 ∧ ∀ x y : A, x = y) ∧
    -- the numbers `0, 1, 2, …` have such operations, and there `x = y` fails
    (∃ (m : ℕ → ℕ → ℕ) (l r : ℕ → ℕ), Laws m l r ∧ ¬ ∀ x y : ℕ, x = y) ∧
    -- so no finite algebra satisfies the laws and refutes `x = y`
    (¬ ∃ (A : Type u) (m : A → A → A) (l r : A → A), Finite A ∧ Laws m l r ∧ ¬ ∀ x y : A, x = y) ∧
    -- and `x ≈ y` cannot be derived from the laws
    ¬ Derives JonssonTarski.identities JonssonTarski.x JonssonTarski.y := by
  have fin : ∀ (A : Type u) [Finite A] (m : A → A → A) (l r : A → A), Laws m l r →
      (Function.Bijective fun p : A × A => m p.1 p.2) ∧ Nat.card A * Nat.card A = Nat.card A ∧
        Nat.card A ≤ 1 ∧ ∀ x y : A, x = y := by
    intro A _ m l r h
    have square : Nat.card A * Nat.card A = Nat.card A := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ (bijective h))
    have le : Nat.card A ≤ 1 := by
      by_contra! c
      nlinarith
    have := Finite.card_le_one_iff_subsingleton.1 le
    exact ⟨bijective h, square, le, fun x y => Subsingleton.elim x y⟩
  refine ⟨fin, ⟨Nat.pair, fun z => z.unpair.1, fun z => z.unpair.2, ⟨fun x y => ?_, fun x y => ?_,
    Nat.pair_unpair⟩, fun h => Nat.zero_ne_one (h 0 1)⟩, ?_, fun h => ?_⟩
  · simp
  · simp
  · rintro ⟨A, m, l, r, _, h, ne⟩
    exact ne (fin A m l r h).2.2.2
  · exact Nat.zero_ne_one (sound h (A := JonssonTarski.naturals)
      (fun p q hp => JonssonTarski.naturals_mem (p, q) hp) ![(0 : ℕ), (1 : ℕ)])

end Arche.Developments.RockScissorsPaper.Claim3
