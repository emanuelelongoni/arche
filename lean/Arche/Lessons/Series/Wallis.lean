import Mathlib

noncomputable section
open Real Filter Finset intervalIntegral
open scoped Topology Interval

namespace Arche.Lessons.Series.Wallis

def I (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..π/2, sin x ^ m

lemma bases : I 0 = π/2 ∧ I 1 = 1 := by
  simp [I, integral_sin]

-- Step 1. Differentiate the first factor and integrate the last sine.
lemma recursion (m : ℕ) : I (m+2) = ((m:ℝ)+1)/(m+2) * I m := by
  have du : ∀ x ∈ [[(0:ℝ), π/2]],
      HasDerivAt (fun y => sin y ^ (m+1)) ((m+1:ℕ) * sin x ^ m * cos x) x :=
    fun x _ => by simpa using! (hasDerivAt_sin x).pow (m+1)
  have dv : ∀ x ∈ [[(0:ℝ), π/2]], HasDerivAt (-cos) (sin x) x :=
    fun x _ => by simpa using! (hasDerivAt_cos x).neg
  have parts := integral_mul_deriv_eq_deriv_mul du dv
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have eq : I (m+2) = (m+1:ℝ) * (I m - I (m+2)) := by
    calc
      _ = ∫ x in (0:ℝ)..π/2, sin x ^ (m+1) * sin x := by simp [I, pow_succ]
      _ = (m+1:ℝ) * ∫ x in (0:ℝ)..π/2, sin x ^ m * cos x ^ 2 := by
        rw [parts]
        simp only [Pi.neg_apply, cos_pi_div_two, sin_zero, zero_pow (Nat.succ_ne_zero m),
          neg_zero, zero_mul, mul_zero, sub_zero, zero_sub, ← integral_neg, ← integral_const_mul]
        apply integral_congr
        intro x _
        push_cast
        ring
      _ = _ := by
        unfold I
        rw [← integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        congr 1
        apply integral_congr
        intro x _
        dsimp only
        rw [cos_sq', pow_add]
        ring
  field_simp
  linarith

lemma positive (m : ℕ) : 0 < I m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [bases.1]; positivity
  | one => rw [bases.2]; norm_num
  | more m ih _ => rw [recursion]; positivity

lemma decrease (m : ℕ) : I (m+1) ≤ I m := by
  apply integral_mono_on (by positivity)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  have h := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [pi_pos]))
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h _) (sin_le_one x)

-- Step 2. Bound the ratio by 1 + 1/(2n+1).
lemma neighbours : Tendsto (fun n : ℕ => I (2*n) / I (2*n+1)) atTop (𝓝 1) := by
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => 2*n)
      (fun n => by omega) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 1 + 1 / ((↑(2*n:ℕ):ℝ)+1)) atTop (𝓝 1) by
      simpa [Function.comp_def] using lim.const_add 1) ?_ ?_
  · intro n
    exact (one_le_div (positive _)).2 (decrease _)
  · intro n
    refine (div_le_div_of_nonneg_left (positive _).le (positive _) (decrease (2*n+1))).trans ?_
    rw [recursion]
    have h := positive (2*n)
    field_simp
    linarith

def a (k : ℕ) : ℝ := (2*k+1:ℝ)/(2*k+2)
def b (k : ℕ) : ℝ := (2*k+2:ℝ)/(2*k+3)

lemma products (n : ℕ) :
    I (2*n) = π/2 * ∏ k ∈ range n, a k ∧ I (2*n+1) = ∏ k ∈ range n, b k := by
  induction n with
  | zero => simpa using bases
  | succ n ih =>
    rw [Nat.mul_succ, show 2*n+2+1 = 2*n+1+2 by omega, recursion, recursion (2*n+1),
      ih.1, ih.2, prod_range_succ, prod_range_succ]
    unfold a b
    push_cast
    constructor <;> ring

def W (n : ℕ) : ℝ := ∏ k ∈ range n,
  (2*((k:ℝ)+1))^2 / ((2*(k+1)-1)*(2*(k+1)+1))

-- Step 3. Divide the two products term by term.
lemma identity (n : ℕ) : W n = π/2 * (I (2*n+1) / I (2*n)) := by
  rw [(products n).1, (products n).2, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : π/2 ≠ 0),
    ← prod_div_distrib]
  apply prod_congr rfl
  intro k _
  unfold a b
  rw [show 2*((k:ℝ)+1)-1 = 2*k+1 by ring]
  field_simp
  ring

/-- ana.series.wallis.proof. The partial products indexed from k = 1 tend to π/2. -/
theorem wallis : Tendsto W atTop (𝓝 (π/2)) := by
  have h := (neighbours.inv₀ one_ne_zero).const_mul (π/2)
  simpa only [funext identity, inv_div, inv_one, mul_one] using h

end Arche.Lessons.Series.Wallis
