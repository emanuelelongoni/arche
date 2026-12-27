import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Quotient

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Powers
open Polynomial

theorem intersections :
    (∀ P : Ideal ℤ[X], P.IsPrime → 2*X+1 ∈ P → 2*X+3 ∉ P) ∧
    (5^1 ∣ (2^2+1 : ℕ) ∧ ¬5^2 ∣ (2^2+1 : ℕ)) ∧
    (5^2 ∣ (7^2+1 : ℕ) ∧ ¬5^3 ∣ (7^2+1 : ℕ)) ∧
    (5^3 ∣ (57^2+1 : ℕ) ∧ ¬5^4 ∣ (57^2+1 : ℕ)) ∧
    (5^4 ∣ (182^2+1 : ℕ) ∧ ¬5^5 ∣ (182^2+1 : ℕ)) := by
  refine ⟨?_, by decide⟩
  intro P hp h k
  have two : (2 : ℤ[X]) ∈ P := by
    convert P.sub_mem k h using 1
    ring
  apply hp.one_notMem
  convert P.sub_mem h (P.mul_mem_right X two) using 1
  ring

end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Powers
