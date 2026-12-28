import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Midrange

abbrev Ω := Bool × Bool × Bool

/-- Each of the eight outcomes has probability 1/8. -/
def expect (f : Ω → ℝ) : ℝ := (∑ w, f w) / 8

def variance (f : Ω → ℝ) : ℝ := expect fun w => (f w - expect f)^2

def sign (b : Bool) : ℝ := if b then 1 else -1

def error (i : Fin 3) (w : Ω) : ℝ := ![sign w.1, sign w.2.1, sign w.2.2] i

def Y (m : ℝ) (i : Fin 3) (w : Ω) : ℝ := m + error i w

def average (m : ℝ) (w : Ω) : ℝ := (Y m 0 w + Y m 1 w + Y m 2 w) / 3

def midpoint (m : ℝ) (w : Ω) : ℝ :=
  (min (Y m 0 w) (min (Y m 1 w) (Y m 2 w)) +
    max (Y m 0 w) (max (Y m 1 w) (Y m 2 w))) / 2

/-- Every sign has mass 1/2, and each triple has the product mass.
The two unbiased estimators have different variances for every common mean. -/
theorem better :
    (∀ i b, expect (fun w => if error i w = sign b then 1 else 0) = 1/2) ∧
    (∀ a b c, expect (fun w => if error 0 w = sign a ∧ error 1 w = sign b ∧
      error 2 w = sign c then 1 else 0) = (1/2)^3) ∧
    (∀ i, expect (error i) = 0 ∧ variance (error i) = 1) ∧
    (∀ i j, i ≠ j → expect (fun w => error i w * error j w) = 0) ∧
    (∀ m : ℝ, expect (average m) = m ∧ variance (average m) = 1/3 ∧
      expect (midpoint m) = m ∧ variance (midpoint m) = 1/4 ∧
      variance (midpoint m) < variance (average m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i b
    simp only [expect, Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases i <;> cases b <;>
      norm_num [error, sign]
  · intro a b c
    simp only [expect, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> cases c <;>
      norm_num [error, sign]
  · intro i
    fin_cases i <;>
      norm_num [variance, expect, Fintype.sum_prod_type, Fintype.sum_bool, error, sign]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, error, sign]
  · intro m
    have a : expect (average m) = m := by
      norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, average, Y, error, sign]
      ring
    have b : expect (midpoint m) = m := by
      norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, midpoint, Y, error, sign,
        ← add_min, ← add_max]
      ring
    have av : variance (average m) = 1/3 := by
      rw [variance, a]
      norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, average, Y, error, sign]
      ring
    have bv : variance (midpoint m) = 1/4 := by
      rw [variance, b]
      norm_num [expect, Fintype.sum_prod_type, Fintype.sum_bool, midpoint, Y, error, sign,
        ← add_min, ← add_max]
      ring
    exact ⟨a, av, b, bv, by rw [av, bv]; norm_num⟩

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Midrange
