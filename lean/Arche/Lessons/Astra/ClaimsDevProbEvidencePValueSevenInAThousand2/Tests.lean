import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Tests

noncomputable section

/-- The probability of rejection when the probability mass is p and the
conditional chance of rejecting on outcome x is t x. -/
def reject {X : Type} [Fintype X] (p t : X → ℝ) : ℝ := ∑ x, p x * t x

/-- Index 0 is result 1, and so on. -/
def null : Fin 5 → ℝ := ![2/100, 3/100, 5/100, 40/100, 50/100]
def rival : Fin 5 → ℝ := ![12/100, 3/100, 25/100, 50/100, 10/100]

theorem best_region :
    (∀ i, rival i / null i = ![6, 1, 5, 5/4, 1/5] i) ∧
    reject null ![1,0,1,0,0] = 7/100 ∧ reject rival ![1,0,1,0,0] = 37/100 ∧
    reject null ![1,1,0,0,0] = 5/100 ∧ reject rival ![1,1,0,0,0] = 15/100 ∧
    reject null ![0,0,1,0,0] = 5/100 ∧ reject rival ![0,0,1,0,0] = 25/100 ∧
    reject null ![0,0,0,1,0] = 40/100 ∧ 7/100 < reject null ![0,0,0,1,0] ∧
    ∀ t : Fin 5 → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      reject null t ≤ 7/100 → reject rival t ≤ 37/100 ∧
      (reject rival t = 37/100 → t = ![1,0,1,0,0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [rival, null]
  case refine_10 =>
    intro t ht hs
    norm_num [reject, null, rival, Fin.sum_univ_succ] at hs ⊢
    -- At threshold 2, only results 1 and 3 have a positive surplus.
    constructor
    · linarith [(ht 0).2, (ht 1).1, (ht 2).2, (ht 3).1, (ht 4).1]
    intro he
    funext i
    fin_cases i <;> norm_num <;>
      linarith [(ht 0).2, (ht 1).1, (ht 2).2, (ht 3).1, (ht 4).1]
  all_goals norm_num [reject, null, rival, Fin.sum_univ_succ]

abbrev Tosses := Bool × Bool × Bool

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Product probabilities on ordered outcomes of three independent tosses. -/
def three (p : ℝ) (x : Tosses) := coin p x.1 * coin p x.2.1 * coin p x.2.2

def heads : Tosses := (true, true, true)

def allHeads (x : Tosses) : ℝ := if x = heads then 1 else 0

theorem size_and_power :
    reject (three (1/2)) allHeads = 1/8 ∧
    reject (three (4/5)) allHeads = 64/125 ∧
    three (4/5) heads / three (1/2) heads = 512/125 ∧
    (512/125 : ℝ) = (8/5)^3 ∧
    (∀ x, three (4/5) x / three (1/2) x ≤ 512/125) ∧
    ∀ t : Tosses → ℝ, (∀ x, t x ∈ Set.Icc (0 : ℝ) 1) →
      reject (three (1/2)) t ≤ 1/8 → reject (three (4/5)) t ≤ 64/125 := by
  have bound (x : Tosses) : three (4/5) x ≤ 512/125 * three (1/2) x := by
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> norm_num [three, coin]
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · simp only [reject, allHeads, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [heads, three, coin]
  · simp only [reject, allHeads, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [heads, three, coin]
  · norm_num [three, heads, coin]
  · intro x
    apply (div_le_iff₀ _).mpr (bound x)
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> norm_num [three, coin]
  intro t ht hs
  calc
    _ ≤ 512/125 * reject (three (1/2)) t := by
      unfold reject
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (bound x) (ht x).1
    _ ≤ 512/125 * (1/8) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by norm_num

end

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Tests
