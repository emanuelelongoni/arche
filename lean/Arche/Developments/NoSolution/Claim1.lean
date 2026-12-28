import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.NoSolution.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.systems.obstruction.no-solution`, stated in the opening and
in the pause on the table.

A table `t` with three rows and three columns has the number `t i j` in row `i` and column `j`, both
counted from `0`.
-/

variable {K : Type*} [Field K]

/-- The table `t` has the row sums `r` and the column sums `s`. -/
def HasSums (t : Fin 3 → Fin 3 → K) (r s : Fin 3 → K) : Prop :=
  (∀ i, ∑ j, t i j = r i) ∧ ∀ j, ∑ i, t i j = s j

/-- The left side of the combination that takes the equation of row `i` with the factor `p i` and the
equation of column `j` with the factor `q j`. -/
def leftSide (p q : Fin 3 → K) (t : Fin 3 → Fin 3 → K) : K :=
  ∑ i, p i * ∑ j, t i j + ∑ j, q j * ∑ i, t i j

/-- The combination is zero for every table exactly if all `p i` are one number and all `q j` are its
negative. -/
theorem leftSide_eq_zero_iff (p q : Fin 3 → K) :
    (∀ t, leftSide p q t = 0) ↔ ∃ c, (∀ i, p i = c) ∧ ∀ j, q j = -c := by
  constructor
  · intro h
    -- the table with `1` at one place and `0` elsewhere gives `p a + q b = 0`
    have key : ∀ a b, p a + q b = 0 := by
      intro a b
      have := h fun i j => if i = a ∧ j = b then 1 else 0
      fin_cases a <;> fin_cases b <;> simpa [leftSide, Fin.sum_univ_three, -Finset.sum_boole] using this
    refine ⟨p 0, fun i => ?_, fun j => ?_⟩
    · linear_combination key i 0 - key 0 0
    · linear_combination key 0 j
  · rintro ⟨c, hp, hq⟩ t
    simp only [leftSide, hp, hq, Fin.sum_univ_three]
    ring

/-- A table with given row and column sums exists exactly if both have the same total. -/
theorem exists_iff (r s : Fin 3 → K) : (∃ t, HasSums t r s) ↔ ∑ i, r i = ∑ j, s j := by
  constructor
  · rintro ⟨t, hr, hs⟩
    simp only [← hr, ← hs]
    exact Finset.sum_comm
  · intro h
    simp only [Fin.sum_univ_three] at h
    refine ⟨![![s 0 - r 1 - r 2, s 1, s 2], ![r 1, 0, 0], ![r 2, 0, 0]], fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_three]
      linear_combination -h
    · fin_cases j <;> simp [Fin.sum_univ_three]
      ring

/-- The claim `m1`. -/
theorem certificate :
    -- the table of the opening does not exist
    (¬ ∃ t : Fin 3 → Fin 3 → ℚ, HasSums t ![6, 15, 24] ![12, 15, 19]) ∧
    -- the combinations whose left side is zero for every table, over every field
    (∀ (K : Type*) [Field K] (p q : Fin 3 → K),
      (∀ t, leftSide p q t = 0) ↔ ∃ c, (∀ i, p i = c) ∧ ∀ j, q j = -c) ∧
    -- a table exists exactly if the totals agree, over every field
    ∀ (K : Type*) [Field K] (r s : Fin 3 → K),
      (∃ t, HasSums t r s) ↔ ∑ i, r i = ∑ j, s j := by
  refine ⟨?_, fun K _ => leftSide_eq_zero_iff, fun K _ => exists_iff⟩
  rw [exists_iff]
  norm_num [Fin.sum_univ_three]

end Arche.Developments.NoSolution.Claim1
