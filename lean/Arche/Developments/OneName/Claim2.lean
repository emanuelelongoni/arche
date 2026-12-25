import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.bases.basis.one-name`: a dependent family in the plane
with a member that is not a combination of the others, and the reason why the scalars must form a
field.
-/

/-- The family `(1, 0)`, `(0, 1)`, `(0, 2)` in the plane over `K`. -/
def b (K : Type*) [Field K] : Fin 3 → Fin 2 → K := ![![1, 0], ![0, 1], ![0, 2]]

/-- The claim `m2`. -/
theorem certificate :
    (∀ (K : Type*) [Field K],
      -- the relation of the page, in which the last number is not 0
      ((0 : K) • b K 0 + (2 : K) • b K 1 + (-1 : K) • b K 2 = 0 ∧ (-1 : K) ≠ 0) ∧
      -- the family is dependent
      ¬ LinearIndependent K (b K) ∧
      -- the first member is not a combination of the other two
      ¬ ∃ x y : K, b K 0 = x • b K 1 + y • b K 2) ∧
    -- whole numbers: a relation between 2 and 3, and neither is a whole multiple of the other
    ((2 : ℤ) * 3 - 3 * 2 = 0 ∧ (¬ ∃ k : ℤ, (2 : ℤ) = k * 3) ∧ ¬ ∃ k : ℤ, (3 : ℤ) = k * 2) := by
  refine ⟨fun K _ => ?_, by norm_num, by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩
  have hrel : (0 : K) • b K 0 + (2 : K) • b K 1 + (-1 : K) • b K 2 = 0 := by
    ext i
    fin_cases i <;> simp [b]
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  refine ⟨⟨hrel, hne⟩, fun h => ?_, ?_⟩
  · refine hne (Fintype.linearIndependent_iff.1 h ![0, 2, -1] ?_ 2)
    rw [Fin.sum_univ_three]
    exact hrel
  · rintro ⟨x, y, h⟩
    simpa [b] using congrFun h 0

end Arche.Developments.OneName.Claim2
