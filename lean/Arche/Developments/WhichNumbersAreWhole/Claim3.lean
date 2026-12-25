import Mathlib
import Arche.Lessons.Characters.Integers

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in "The test
with a list".

`IsIntegral ℤ α` says that `α` is a root of a polynomial with integer coefficients and leading
coefficient `1`, so that `α` is an algebraic integer. A list of `r` numbers is a function on `Fin r`.
-/

open Matrix

/-- The claim `m3`. -/
theorem certificate (α : ℂ) :
    -- α is an algebraic integer if and only if there is a list, not all 0, that α sends to integer
    -- combinations of itself
    (IsIntegral ℤ α ↔ ∃ (r : ℕ) (v : Fin r → ℂ), (∃ i, v i ≠ 0) ∧
      ∀ i, ∃ c : Fin r → ℤ, α * v i = ∑ j, (c j : ℂ) * v j) ∧
    -- the other wording of the text: α is an eigenvalue of a square matrix with integer entries
    (IsIntegral ℤ α ↔ ∃ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℂ), v ≠ 0 ∧
      M.map (Int.cast : ℤ → ℂ) *ᵥ v = α • v) := by
  have h := Arche.Lessons.Characters.Integers.integers.1 α
  constructor
  · rw [h]
    constructor
    · rintro ⟨r, M, v, hv, hM⟩
      exact ⟨r, v, Function.ne_iff.1 hv, fun i => ⟨M i, (hM i).symm⟩⟩
    · rintro ⟨r, v, hv, hc⟩
      choose M hM using hc
      exact ⟨r, M, v, Function.ne_iff.2 hv, fun i => (hM i).symm⟩
  · rw [h]
    refine exists_congr fun r => exists_congr fun M => exists_congr fun v =>
      and_congr_right fun _ => ?_
    rw [funext_iff]
    simp [Matrix.mulVec, dotProduct]

end Arche.Developments.WhichNumbersAreWhole.Claim3
