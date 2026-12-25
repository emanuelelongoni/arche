import Arche.Lessons.First.W2Laws.Follows

set_option autoImplicit false

namespace Arche.Developments.RockScissorsPaper.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.laws.derivation.rock-scissors-paper`, "The opening".

The moves `r`, `s`, `p`, the product `win` and the algebra `game` are those of the certificate of the
problem `x.alg.laws.follows`. There `E₁` consists of `xx ≈ x` and `xy ≈ yx`, and `Derives E₁` means
"can be derived from these two laws".
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation
open Arche.Lessons.First.W2Laws.Follows.Exercise

/-- `Beats x y`: the move `x` beats the move `y`. In the figure an arrow leads from `x` to `y`. -/
inductive Beats : Move → Move → Prop
  /-- Rock beats scissors. -/
  | rock : Beats .r .s
  /-- Scissors beat paper. -/
  | scissors : Beats .s .p
  /-- Paper beats rock. -/
  | paper : Beats .p .r

/-- The claim `m1`. -/
theorem certificate :
    -- of two different moves exactly one beats the other
    (∀ x y : Move, x ≠ y → (Beats x y ∨ Beats y x) ∧ ¬ (Beats x y ∧ Beats y x)) ∧
    -- the product is the winner, whoever is named first, and a move times itself is itself; there is
    -- only one such product
    ((∀ x y, Beats x y → win x y = x ∧ win y x = x) ∧ (∀ x, win x x = x) ∧
      ∀ mul : Move → Move → Move, (∀ x y, Beats x y → mul x y = x ∧ mul y x = x) →
        (∀ x, mul x x = x) → mul = win) ∧
    -- its values
    (win .r .s = .r ∧ win .s .p = .s ∧ win .p .r = .p) ∧
    -- the two laws hold
    ((∀ x y, win x y = win y x) ∧ ∀ x, win x x = x) ∧
    -- `(rs)p = rp = p` and `r(sp) = rs = r`
    ((win (win .r .s) .p = win .r .p ∧ win .r .p = .p) ∧
      win .r (win .s .p) = win .r .s ∧ win .r .s = .r) ∧
    -- so brackets matter, and the associative law cannot be derived from the two laws
    (¬ ∀ x y z, win (win x y) z = win x (win y z)) ∧
    ¬ Derives E₁ (mul (mul x y) z) (mul x (mul y z)) := by
  refine ⟨?_, ⟨?_, ?_, fun mul h h' => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
    fun h => ?_, fun h => game_not_assoc (sound h game_model)⟩
  · intro x y hxy
    refine ⟨?_, fun h => ?_⟩
    · cases x <;> cases y <;>
        first | exact absurd rfl hxy | exact .inl (by constructor) | exact .inr (by constructor)
    · obtain ⟨h1, h2⟩ := h
      cases h1 <;> cases h2
  · rintro x y (_ | _ | _) <;> exact ⟨rfl, rfl⟩
  · intro x; cases x <;> rfl
  · funext x y
    cases x <;> cases y <;>
      first
        | exact h' _
        | exact (h _ _ (by constructor)).1
        | exact (h _ _ (by constructor)).2
  · intro x y; cases x <;> cases y <;> rfl
  · intro x; cases x <;> rfl
  · exact Move.noConfusion (h .r .s .p)

end Arche.Developments.RockScissorsPaper.Claim1
