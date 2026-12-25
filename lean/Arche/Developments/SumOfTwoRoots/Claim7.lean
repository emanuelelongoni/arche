import Arche.Lessons.First.W7Extensions.FalseFinite

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim7

/-!
Certificate for the claim `m7` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "Finite and not finite". The proof is the one of the witness for
`fld.extensions.false-finite`.
-/

open IntermediateField Module
open Arche.Lessons.First.W7Extensions

/-- The claim `m7`. -/
theorem certificate :
    -- for each `n` there is exactly one positive real number with `c ^ (2 ^ n) = 2`
    (∀ n : ℕ, ∃! x : ℝ, 0 < x ∧ x ^ 2 ^ n = 2) ∧
    -- let `c n` be this number
    ∀ c : ℕ → ℝ, (∀ n, 0 < c n ∧ c n ^ 2 ^ n = 2) →
      -- each is the square root of the one before, and `c 1 = √2`
      (∀ n, c (n + 1) = √(c n)) ∧ c 1 = √2 ∧
      -- the fields increase, and `ℚ(c n)` has degree `2 ^ n`
      (∀ n, ℚ⟮c n⟯ ≤ ℚ⟮c (n + 1)⟯) ∧ (∀ n, finrank ℚ ℚ⟮c n⟯ = 2 ^ n) ∧
      -- their union is a field `L`, algebraic and not finite over `ℚ`
      ∃ L : IntermediateField ℚ ℝ, (∀ x, x ∈ L ↔ ∃ n, x ∈ ℚ⟮c n⟯) ∧
        (∀ x : L, IsAlgebraic ℚ x) ∧ ¬ FiniteDimensional ℚ L := by
  have unique (n : ℕ) (x : ℝ) (h : 0 < x ∧ x ^ 2 ^ n = 2) : x = FalseFinite.c n :=
    (pow_left_inj₀ h.1.le (FalseFinite.c_pos n).le (by positivity)).mp
      (h.2.trans (FalseFinite.c_pow n).symm)
  refine ⟨fun n => ⟨_, ⟨FalseFinite.c_pos n, FalseFinite.c_pow n⟩, unique n⟩, fun c hc => ?_⟩
  obtain rfl : c = FalseFinite.c := funext fun n => unique n _ (hc n)
  exact ⟨fun _ => rfl, rfl, fun n => FalseFinite.chain n.le_succ,
    fun n => (FalseFinite.degree n).2, FalseFinite.union, fun _ => Iff.rfl, FalseFinite.algebraic,
    FalseFinite.not_finite⟩

end Arche.Developments.SumOfTwoRoots.Claim7
