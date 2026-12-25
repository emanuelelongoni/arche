import Arche.Developments.NameForEveryNumber.Common
import Arche.Lessons.ContinuedFractions.Pi

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.approx.convergents.name-for-every-number`: the digits and
convergents of `√2` and of `π`. The digit `a_k` is `a x k` and the convergent at the place `k` is
`p x (k + 1) / q x (k + 1)`; see `Common.lean`.
-/

open Arche.Lessons.Approximation.ContinuedFraction
open Real

/-- The claim `m3`. -/
theorem certificate :
    -- √2 is irrational and has the digits 1, 2, 2, 2, …
    (Irrational √2 ∧ a √2 0 = 1 ∧ ∀ k, 1 ≤ k → a √2 k = 2) ∧
    -- the convergents of √2 at the places 0 to 7; the last one is the eighth
    (List.range 8).map (fun k => (p √2 (k + 1), q √2 (k + 1))) =
      [(1, 1), (3, 2), (7, 5), (17, 12), (41, 29), (99, 70), (239, 169), (577, 408)] ∧
    -- π is irrational and begins with the digits 3, 7, 15, 1, 292
    (Irrational π ∧ (List.range 5).map (a π) = [3, 7, 15, 1, 292]) ∧
    -- the convergents of π at the places 0 to 3
    (List.range 4).map (fun k => (p π (k + 1), q π (k + 1))) =
      [(3, 1), (22, 7), (333, 106), (355, 113)] ∧
    -- the first four convergents of √2 in their order
    ((1 / 1 : ℝ) < 7 / 5 ∧ (7 / 5 : ℝ) < √2 ∧ √2 < 17 / 12 ∧ (17 / 12 : ℝ) < 3 / 2) := by
  have A (n : ℕ) := (digits.2 n).2
  obtain ⟨a0, a1, a2, a3, a4⟩ := Arche.Lessons.ContinuedFractions.Pi.digits
  refine ⟨⟨irrational_sqrt_two, digits.1, fun k hk => ?_⟩, ?_,
    ⟨Arche.Lessons.Approximation.Pi.piIrrational, ?_⟩, ?_, by norm_num,
    Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    by norm_num⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact A n
  · rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    norm_num [p, q, A, digits.1]
  · rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
    simp [a0, a1, a2, a3, a4]
  · rw [show List.range 4 = [0, 1, 2, 3] by decide]
    norm_num [p, q, a0, a1, a2, a3]

end Arche.Developments.NameForEveryNumber.Claim3
