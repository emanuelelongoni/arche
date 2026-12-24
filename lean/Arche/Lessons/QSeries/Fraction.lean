import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Arche.Lessons.QSeries.Fraction
noncomputable section

open Finset Filter Topology

/-- `(q)_n = (1-q)(1-q²)⋯(1-qⁿ)`. -/
def poch (q : ℝ) (n : ℕ) := ∏ i ∈ range n, (1-q^(i+1))

/-- The coefficient of `zⁿ`. -/
def coef (q : ℝ) (n : ℕ) := q^(n^2)/poch q n

def G (q z : ℝ) := ∑' n, coef q n * z^n

/-- The finite fraction
`1 + q^(k+1)/(1 + q^(k+2)/(1 + ⋯ + q^(k+m)/y))`, which is `y` for `m = 0`. -/
def frac (q : ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, y => y
  | k, m+1, y => 1 + q^(k+1)/frac q (k+1) m y

variable {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
include h0 h1

lemma gap (i : ℕ) : 0 < 1-q^(i+1) := sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))

lemma poch_pos (n : ℕ) : 0 < poch q n := prod_pos fun i _ => gap h0 h1 i

lemma coef_pos (n : ℕ) : 0 < coef q n := div_pos (by positivity) (poch_pos h0 h1 n)

lemma poch_low (n : ℕ) : (1-q)^n ≤ poch q n := by
  unfold poch
  rw [← card_range n, ← prod_const, card_range]
  apply prod_le_prod₀ (fun _ _ => by linarith)
  intro i _
  have : q^(i+1) ≤ q := pow_le_of_le_one h0.le h1.le (by omega)
  linarith

/-- The series converges for every `z`. -/
lemma summable (z : ℝ) : Summable fun n => coef q n * z^n := by
  let w := |z|/(1-q)
  have d : 0 < 1-q := by linarith
  have T : Tendsto (fun n : ℕ => q^n*w) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const w
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [T.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (coef_pos h0 h1 n)]
  calc
    _ ≤ q^(n^2)/(1-q)^n*|z|^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (poch_low h0 h1 n)
    _ = (q^n*w)^n := by unfold w; rw [mul_pow, div_pow, ← pow_mul, sq]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn n

/-- Step 1. Compare the coefficients of `zⁿ` for `n ≥ 1`. -/
theorem equation (z : ℝ) : G q z = G q (q*z) + q*z*G q (q^2*z) := by
  have a := summable h0 h1 z
  have b := summable h0 h1 (q*z)
  have e := summable h0 h1 (q^2*z)
  have coefficient (n : ℕ) : coef q (n+1)*z^(n+1) - coef q (n+1)*(q*z)^(n+1) =
      q*z*(coef q n*(q^2*z)^n) := by
    have pn := (poch_pos h0 h1 n).ne'
    have g := (gap h0 h1 n).ne'
    have quotient : coef q (n+1)*(1-q^(n+1)) = q^((n+1)^2)/poch q n := by
      unfold coef
      rw [poch, prod_range_succ, ← poch]
      field_simp
    calc
      _ = coef q (n+1)*(1-q^(n+1))*z^(n+1) := by rw [mul_pow]; ring
      _ = _ := by
        rw [quotient, show (n+1)^2 = 1+n^2+2*n by ring, coef]
        ring
  have difference : G q z - G q (q*z) = q*z*G q (q^2*z) := by
    unfold G
    rw [← a.tsum_sub b, (a.sub b).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [coefficient]
    simp
  linarith

lemma G_pos (z : ℝ) (hz : 0 < z) : 0 < G q z :=
  (summable h0 h1 z).tsum_pos (fun n => mul_nonneg (coef_pos h0 h1 n).le (by positivity)) 0
    (mul_pos (coef_pos h0 h1 0) (by positivity))

omit h0 h1 in
/-- The quotient `c_k` of the solution. -/
def quot (q : ℝ) (k : ℕ) := G q (q^k)/G q (q^(k+1))

/-- Step 2. Insert `z = q^k` and divide. -/
theorem quot_step (k : ℕ) : quot q k = 1 + q^(k+1)/quot q (k+1) := by
  have a := (G_pos h0 h1 (q^(k+1)) (by positivity)).ne'
  have b := (G_pos h0 h1 (q^(k+1+1)) (by positivity)).ne'
  have e := equation h0 h1 (q^k)
  rw [show q*q^k = q^(k+1) by ring, show q^2*q^k = q^(k+1+1) by ring] at e
  unfold quot
  rw [e]
  field_simp

/-- Step 2, repeated `n` times. -/
lemma expand (k n : ℕ) : quot q k = frac q k n (quot q (k+n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [frac, quot_step h0 h1 k, ih (k+1), show k+1+n = k+(n+1) by omega]

lemma quot_pos (k : ℕ) : 0 < quot q k :=
  div_pos (G_pos h0 h1 _ (by positivity)) (G_pos h0 h1 _ (by positivity))

lemma quot_one (k : ℕ) : 1 ≤ quot q k := by
  rw [quot_step h0 h1]
  have := div_pos (pow_pos h0 (k+1)) (quot_pos h0 h1 (k+1))
  linarith

lemma quot_two (k : ℕ) : quot q k ≤ 2 := by
  rw [quot_step h0 h1]
  have : q^(k+1)/quot q (k+1) ≤ 1 := (div_le_one (quot_pos h0 h1 _)).mpr
    ((pow_le_one₀ h0.le h1.le).trans (quot_one h0 h1 _))
  linarith

omit h1 in
lemma frac_one (k n : ℕ) (y : ℝ) (hy : 1 ≤ y) : 1 ≤ frac q k n y := by
  induction n generalizing k with
  | zero => exact hy
  | succ n ih =>
    have := div_pos (pow_pos h0 (k+1)) (zero_lt_one.trans_le (ih (k+1)))
    rw [frac]; linarith

omit h1 in
/-- Step 3. A change at the end is multiplied by at most `q^(k+1)⋯q^(k+n)`. -/
lemma contract (k n : ℕ) (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |frac q k n x - frac q k n y| ≤ (∏ i ∈ range n, q^(k+i+1))*|x-y| := by
  induction n generalizing k with
  | zero => simp [frac]
  | succ n ih =>
    have a := frac_one h0 (k+1) n x hx
    have b := frac_one h0 (k+1) n y hy
    have a' := zero_lt_one.trans_le a
    have b' := zero_lt_one.trans_le b
    have e : frac q k (n+1) x - frac q k (n+1) y =
        q^(k+1)*(frac q (k+1) n y - frac q (k+1) n x)/(frac q (k+1) n x*frac q (k+1) n y) := by
      rw [frac, frac]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (pow_pos h0 (k+1)), abs_of_pos (mul_pos a' b'),
      abs_sub_comm]
    calc
      _ ≤ q^(k+1)*|frac q (k+1) n x - frac q (k+1) n y| :=
        div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le a b)
      _ ≤ q^(k+1)*((∏ i ∈ range n, q^(k+1+i+1))*|x-y|) :=
        mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity)
      _ = _ := by
        rw [prod_range_succ', add_zero, ← mul_assoc, mul_comm (q^(k+1))]
        congr 2
        exact prod_congr rfl fun i _ => by rw [show k+1+i+1 = k+(i+1)+1 by omega]

/-- Step 3. The finite fractions converge. -/
theorem limit : Tendsto (fun n => frac q 0 n 1) atTop (𝓝 (G q 1/G q q)) := by
  have start : quot q 0 = G q 1/G q q := by simp [quot]
  rw [← start, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
  intro n
  have c₁ := quot_one h0 h1 n
  have c₂ := quot_two h0 h1 n
  have e := expand h0 h1 0 n
  rw [zero_add] at e
  rw [Real.norm_eq_abs, e]
  refine (contract h0 0 n 1 (quot q n) le_rfl c₁).trans ?_
  have small : (∏ i ∈ range n, q^(0+i+1)) ≤ q^n := by
    conv_rhs => rw [← card_range n, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      fun i _ => pow_le_of_le_one h0.le h1.le (by omega)
  have : |1-quot q n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ q^n*1 := mul_le_mul small this (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- x.nt.q-series.fraction.solution. The series converge, `G(z) = G(qz) + qz G(q²z)`,
and `G(1)/G(q)` is the limit of the finite fractions `1 + q/(1 + q²/(1 + ⋯ + qⁿ/1))`. -/
theorem fraction :
    (∀ z, Summable fun n : ℕ => q^(n^2)/(∏ i ∈ range n, (1-q^(i+1))) * z^n) ∧
    (∀ z, G q z = G q (q*z) + q*z*G q (q^2*z)) ∧
    G q q ≠ 0 ∧
    Tendsto (fun n => frac q 0 n 1) atTop (𝓝 (G q 1/G q q)) :=
  ⟨summable h0 h1, equation h0 h1, (G_pos h0 h1 q h0).ne', limit h0 h1⟩

end
end Arche.Lessons.QSeries.Fraction
