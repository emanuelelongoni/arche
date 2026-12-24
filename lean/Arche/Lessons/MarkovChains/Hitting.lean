import Mathlib

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Hitting

variable {S : Type} [Fintype S] [DecidableEq S]

open scoped ENNReal
variable (P : Matrix S S ℝ≥0∞) (A : Set S) [DecidablePred (· ∈ A)]

/-- Finite path sum for avoiding A through time t, expanded at the first edge. -/
def tail : ℕ → S → ℝ≥0∞
  | 0, x => if x ∈ A then 0 else 1
  | t+1, x => if x ∈ A then 0 else ∑ y, P x y * tail t y

def mean (x : S) := ∑' t, tail P A t x

def solves (g : S → ℝ≥0∞) :=
  ∀ x, g x = if x ∈ A then 0 else 1 + ∑ y, P x y * g y

omit [DecidableEq S] in
lemma boundary (x : S) (hx : x ∈ A) (t : ℕ) : tail P A t x = 0 := by
  cases t <;> simp [tail, hx]

omit [DecidableEq S] in
lemma series (f : ℕ → S → ℝ≥0∞) (p : S → ℝ≥0∞) :
    (∑' t, ∑ y, p y * f t y) = ∑ y, p y * ∑' t, f t y := by
  rw [Summable.tsum_finsetSum (fun y _ => (CompleteLattice.summable :
    Summable fun t => p y * f t y))]
  simp only [ENNReal.tsum_mul_left]

lemma shift (f : ℕ → ℝ≥0∞) : (∑' t, f t) = f 0 + ∑' t, f (t+1) :=
  tsum_eq_zero_add' CompleteLattice.summable

omit [DecidableEq S] in
lemma equation : solves P A (mean P A) := by
  intro x
  split_ifs with hx
  · simp [mean, boundary P A x hx]
  unfold mean
  rw [shift (fun t => tail P A t x)]
  simp only [tail, hx, ite_false]
  exact congrArg (1 + ·) (series (tail P A) (P x))

omit [DecidableEq S] in
lemma stopped (g : S → ℝ≥0∞) (hg : solves P A g) (n : ℕ) (x : S) :
    ∑ t ∈ range n, tail P A t x ≤ g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [hg x]
    split_ifs with hx
    · simp [boundary P A x hx]
    rw [sum_range_succ', add_comm]
    simp only [tail, hx, ite_false]
    rw [sum_comm]
    refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
    rw [← mul_sum]
    exact mul_le_mul_right (ih y) _

omit [DecidableEq S] in
/-- prob.chains.hitting.proof. Infinite values and zero transition weights are allowed. -/
theorem leastMean : solves P A (mean P A) ∧ ∀ g, solves P A g → mean P A ≤ g := by
  refine ⟨equation P A, fun g hg x => ?_⟩
  rw [mean, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => stopped P A g hg n x

end Arche.Lessons.MarkovChains.Hitting
