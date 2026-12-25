import Arche.Lessons.First.W8Digits.Matrix

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber

/-!
The names for the claims of `dev.nt.approx.convergents.name-for-every-number`.

For an irrational number `x` the certificates use the objects of the existing file on continued
fractions, where the index of `p` and `q` is shifted by one:

* `t x k` is the rest `α_k`: `t x 0 = x` and `t x (k + 1) = 1 / (t x k - ⌊t x k⌋)`;
* `a x k = ⌊t x k⌋` is the digit `a_k`;
* `p x (k + 1)` is `p_k` and `q x (k + 1)` is `q_k`, so that `p x 0 = 1` and `q x 0 = 0` are the
  terms at the place `-1`.

The theorem `convergent_eq` says that `p x (k + 1) / q x (k + 1)` is the convergent
`[a_0; a_1, …, a_k]` in lowest terms, as in the box of the reading.
-/

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions (EverySequence.p_eq EverySequence.q_eq Error.digit_pos)
open Arche.Lessons.First.W8Digits.Finite (value)

/-- `p_k / q_k = [a_0; a_1, …, a_k]` in lowest terms, with `q_k ≥ 1`. -/
theorem convergent_eq {x : ℝ} (h : Irrational x) (k : ℕ) :
    (p x (k + 1) / q x (k + 1) : ℝ) = value (a x 0) ((List.range' 1 k).map (a x)) ∧
    IsCoprime (p x (k + 1)) (q x (k + 1)) ∧ 1 ≤ q x (k + 1) := by
  have M := Arche.Lessons.First.W8Digits.Matrix.matrix (s := a x) (Error.digit_pos h)
  rw [EverySequence.p_eq, EverySequence.q_eq]
  exact ⟨(M.2.2.1 k).1.symm, (M.2.2.2.1 k).2, (M.2.2.1 k).2⟩

end Arche.Developments.NameForEveryNumber
