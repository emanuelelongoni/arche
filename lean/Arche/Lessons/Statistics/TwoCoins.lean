import Arche.Lessons.Statistics.NeymanPearson

open MeasureTheory Set
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.NeymanPearson
noncomputable section
namespace Arche.Lessons.Statistics.TwoCoins

abbrev Seq := Fin 10 → Bool

lemma fair : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
lemma false' : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

/-- The probabilities of a sequence with `h` heads for the two coins. -/
lemma mass_fair (x : Seq) : ∏ i, coinMass (1 / 2) (x i) = 1 / 2 ^ 10 := by
  rw [prod_coinMass, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_cancel' (heads_le x)]
  norm_num

lemma mass_false (x : Seq) : ∏ i, coinMass (3 / 4) (x i) = 3 ^ heads x / 4 ^ 10 := by
  rw [prod_coinMass, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, div_pow, div_pow, one_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' (heads_le x), mul_one]

/-- The test by the number of heads with the value `γ` for exactly eight heads. -/
def test (γ : ℝ) (x : Seq) : ℝ := if 8 < heads x then 1 else if heads x = 8 then γ else 0

/-- Step 1: it is a likelihood ratio test with `k = 3^8/2^10`. -/
lemma ratio {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsRatioTest (fun x : Seq => ∏ i, coinMass (1 / 2) (x i))
      (fun x => ∏ i, coinMass (3 / 4) (x i)) (3 ^ 8 / 2 ^ 10) (test γ) := by
  refine ⟨⟨.of_discrete, fun x => ?_, fun x => ?_⟩, by positivity, fun x hx => ?_, fun x hx => ?_⟩
  · unfold test; split_ifs <;> linarith
  · unfold test; split_ifs <;> linarith
  · rw [mass_fair, mass_false, show (3 : ℝ) ^ 8 / 2 ^ 10 * (1 / 2 ^ 10) = 3 ^ 8 / 4 ^ 10 by norm_num,
      div_lt_div_iff_of_pos_right (by positivity)] at hx
    rw [test, ite_eq_left ((pow_lt_pow_iff_right₀ (by norm_num)).1 hx)]
  · rw [mass_fair, mass_false, show (3 : ℝ) ^ 8 / 2 ^ 10 * (1 / 2 ^ 10) = 3 ^ 8 / 4 ^ 10 by norm_num,
      div_lt_div_iff_of_pos_right (by positivity)] at hx
    have : heads x < 8 := (pow_lt_pow_iff_right₀ (by norm_num)).1 hx
    rw [test, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- There are `45, 10, 1` sequences with `8, 9, 10` heads. -/
lemma counts : (Finset.univ.filter fun x : Seq => heads x = 8).card = 45 ∧
    (Finset.univ.filter fun x : Seq => heads x = 9).card = 10 ∧
    (Finset.univ.filter fun x : Seq => heads x = 10).card = 1 := by
  unfold heads
  decide +kernel

/-- A sum of the test against a weight that depends on the number of heads. -/
lemma sumTest (γ : ℝ) (w : ℕ → ℝ) :
    ∑ x : Seq, test γ x * w (heads x) = 45 * (γ * w 8) + 10 * w 9 + w 10 := by
  have e (x : Seq) : test γ x * w (heads x) = (if heads x = 8 then γ * w 8 else 0) +
      (if heads x = 9 then w 9 else 0) + (if heads x = 10 then w 10 else 0) := by
    have := heads_le x
    unfold test
    generalize heads x = h at *
    interval_cases h <;> simp
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, counts.1,
    counts.2.1, counts.2.2]
  simp

lemma size (γ : ℝ) : ∫ x, test γ x ∂tosses 10 (1 / 2) = (11 + 45 * γ) / 1024 := by
  rw [integral_tosses fair]
  rw [sumTest γ (fun h => (1 / 2) ^ h * (1 - 1 / 2) ^ (10 - h))]
  norm_num; ring

lemma power (γ : ℝ) :
    ∫ x, test γ x ∂tosses 10 (3 / 4) = 3 ^ 8 * (39 + 45 * γ) / 4 ^ 10 := by
  rw [integral_tosses false']
  rw [sumTest γ (fun h => (3 / 4) ^ h * (1 - 3 / 4) ^ (10 - h))]
  norm_num; ring

/-- The set of the powers of all tests on the `2^10` sequences whose size is at most `α`. -/
def powers (α : ℝ) : Set ℝ :=
  {r | ∃ φ : Seq → ℝ, IsTest φ ∧ ∫ x, φ x ∂tosses 10 (1 / 2) ≤ α ∧ r = ∫ x, φ x ∂tosses 10 (3 / 4)}

/-- The theorem of Neyman and Pearson for the test by the number of heads. -/
lemma best {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsGreatest (powers ((11 + 45 * γ) / 1024)) (3 ^ 8 * (39 + 45 * γ) / 4 ^ 10) := by
  have := coin_prob fair
  have := coin_prob false'
  refine ⟨⟨test γ, (ratio h0 h1).toIsTest, (size γ).le, (power γ).symm⟩, ?_⟩
  rintro r ⟨φ, ht, hs, rfl⟩
  rw [← power]
  exact (neymanPearson ((coin_density fair).pi 10) ((coin_density false').pi 10)).1 _ _ _
    (ratio h0 h1) ht (by rwa [size])

/-- x.prob.statistics.two-coins.solution, parts (a) and (b), with the approximate values. -/
theorem twoCoins :
    IsGreatest (powers (7 / 128)) (137781 / 262144) ∧
    IsGreatest (powers (1 / 20)) (649539 / 1310720) ∧
    |(137781 / 262144 : ℝ) - 0.526| < 0.0005 ∧ |(649539 / 1310720 : ℝ) - 0.496| < 0.0005 := by
  refine ⟨?_, ?_, by norm_num [abs_lt], by norm_num [abs_lt]⟩
  · rw [show (7 / 128 : ℝ) = (11 + 45 * 1) / 1024 by norm_num,
      show (137781 / 262144 : ℝ) = 3 ^ 8 * (39 + 45 * 1) / 4 ^ 10 by norm_num]
    exact best (by norm_num) le_rfl
  · rw [show (1 / 20 : ℝ) = (11 + 45 * (67 / 75)) / 1024 by norm_num,
      show (649539 / 1310720 : ℝ) = 3 ^ 8 * (39 + 45 * (67 / 75)) / 4 ^ 10 by norm_num]
    exact best (by norm_num) (by norm_num)

end Arche.Lessons.Statistics.TwoCoins
