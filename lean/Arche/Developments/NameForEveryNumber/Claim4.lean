import Arche.Developments.NameForEveryNumber.Common

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
section "How close?". The rest `α_k` is `t α k`, `p_k = p α (k + 1)`, `q_k = q α (k + 1)`, and
`p_{k-1} = p α k`, `q_{k-1} = q α k`; see `Common.lean`.
-/

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.First.W8Digits.Finite (value)

/-- The claim `m4`. -/
theorem certificate (α : ℝ) (h : Irrational α) (k : ℕ) :
    -- p_k/q_k is the convergent [a_0; a_1, …, a_k] in lowest terms, with q_k ≥ 1
    ((p α (k + 1) / q α (k + 1) : ℝ) = value (a α 0) ((List.range' 1 k).map (a α)) ∧
      IsCoprime (p α (k + 1)) (q α (k + 1)) ∧ 1 ≤ q α (k + 1)) ∧
    -- the bracket is positive, so that one may divide by it
    0 < t α (k + 1) * q α (k + 1) + q α k ∧
    -- α from the exact rest
    α = (t α (k + 1) * p α (k + 1) + p α k) / (t α (k + 1) * q α (k + 1) + q α k) ∧
    -- the exact error
    α - p α (k + 1) / q α (k + 1) =
      (-1) ^ k / (q α (k + 1) * (t α (k + 1) * q α (k + 1) + q α k)) := by
  have Q : (0 : ℝ) < q α (k + 1) := by exact_mod_cast (pos h k).2
  have Q0 : (0 : ℝ) ≤ q α k := by exact_mod_cast (pos h k).1
  have D : 0 < t α (k + 1) * q α (k + 1) + q α k :=
    add_pos_of_pos_of_nonneg (mul_pos (one_pos.trans (large h k)) Q) Q0
  refine ⟨convergent_eq h k, D, value h k, ?_⟩
  have d := congrArg (Int.cast : ℤ → ℝ) (det α k)
  push_cast at d
  have v := (eq_div_iff D.ne').mp (value h k)
  rw [eq_div_iff (mul_pos Q D).ne', sub_mul, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_left₀ _ Q.ne']
  linear_combination (q α (k + 1) : ℝ) * v - d

end Arche.Developments.NameForEveryNumber.Claim4
