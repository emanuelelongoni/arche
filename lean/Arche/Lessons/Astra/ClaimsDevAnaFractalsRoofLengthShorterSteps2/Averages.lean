import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Moments

/-! Mean absolute slope on the dyadic grid. Splitting each cell in two
pairs the positive and negative changes, even when some slopes coincide. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Averages

open Filter Topology Finset
open Shared Moments

/-- Uniform average over the cells, with the statistic g applied to each slope. -/
def avg (r : ℝ) (n : ℕ) (g : ℝ → ℝ) :=
  (∑ j ∈ range (2^n), g (Shared.slope r n j)) / (2:ℝ)^n

def size (r : ℝ) (n : ℕ) := avg r n (fun x => |x|)
def second (r : ℝ) (n : ℕ) := avg r n (fun x => x^2)
def fourth (r : ℝ) (n : ℕ) := avg r n (fun x => x^4)

variable {r : ℝ} {n : ℕ}

lemma avg_zero (r : ℝ) (f : ℝ → ℝ) : avg r 0 f = f 0 := by simp [avg]

lemma avg_const (r : ℝ) (n : ℕ) (c : ℝ) : avg r n (fun _ => c) = c := by
  simp [avg]

lemma avg_add (r : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    avg r n (fun x => f x + g x) = avg r n f + avg r n g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_mul (r : ℝ) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    avg r n (fun x => c * f x) = c * avg r n f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : avg r n f ≤ avg r n g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

lemma pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (2*k), f i = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, add_assoc]

section
variable (h0 : 0 ≤ r) (h1 : r < 1)
include h0 h1

lemma next (n : ℕ) (g : ℝ → ℝ) :
    avg r (n+1) g =
      avg r n (fun x => (g (x + (2*r)^n) + g (x - (2*r)^n))/2) := by
  unfold avg
  rw [pow_succ' (2:ℕ), pairs, ← sum_div, pow_succ]
  simp_rw [left h0 h1, right h0 h1]
  field_simp

lemma second_next (n : ℕ) :
    second r (n+1) = second r n + ((2*r)^n)^2 := by
  rw [second, next h0 h1]
  have e (x a : ℝ) : ((x+a)^2 + (x-a)^2)/2 = x^2 + a^2 := by ring
  simp_rw [e]
  rw [avg_add, avg_const]; rfl

lemma fourth_next (n : ℕ) :
    fourth r (n+1) = fourth r n + 6*((2*r)^n)^2 * second r n + ((2*r)^n)^4 := by
  rw [fourth, next h0 h1]
  have e (x a : ℝ) : ((x+a)^4 + (x-a)^4)/2 = x^4 + 6*a^2*x^2 + a^4 := by ring
  simp_rw [e]
  rw [avg_add, avg_add, avg_mul, avg_const]; rfl

lemma fourth_le (n : ℕ) : fourth r n ≤ 3 * second r n ^ 2 := by
  induction n with
  | zero => simp [second, fourth, avg_zero]
  | succ n ih =>
    rw [fourth_next h0 h1, second_next h0 h1]
    nlinarith only [ih, show 0 ≤ ((2*r)^n)^4 by positivity]

end

lemma weights (r : ℝ) (n : ℕ) (g : ℝ → ℝ) :
    ∑ i ∈ range (2^n), (1/(2:ℝ)^n) * g (Shared.slope r n i) = avg r n g := by
  rw [← mul_sum, avg, one_div, inv_mul_eq_div]

lemma lower (hr : 1/2 ≤ r) (h1 : r < 1) (n : ℕ) : Real.sqrt ((n:ℝ)/3) ≤ size r n := by
  have h0 : 0 ≤ r := by linarith
  have ge : (n:ℝ) ≤ second r n := by
    induction n with
    | zero => simp [second, avg_zero]
    | succ n ih =>
      rw [second_next h0 h1, Nat.cast_succ]
      exact add_le_add ih (one_le_pow₀ (one_le_pow₀ (by linarith)))
  by_cases hn : n = 0
  · simp [hn, size, avg_zero]
  have lt : 0 < second r n := lt_of_lt_of_le (by positivity) ge
  have b := Moments.squeeze (range (2^n)) (fun _ => 1/(2:ℝ)^n)
    (Shared.slope r n) (fun _ _ => by positivity) lt
    (weights r n (fun x => x^2)) ((weights r n (fun x => x^4)).trans_le
      (fourth_le h0 h1 n))
  exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ge (by norm_num : (0:ℝ) ≤ 3))).trans
    (b.trans_eq (weights r n (fun x => |x|)))

theorem grows (hr : 1/2 ≤ r) (h1 : r < 1) : Tendsto (size r) atTop atTop :=
  tendsto_atTop_mono (lower hr h1) growth

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Averages
