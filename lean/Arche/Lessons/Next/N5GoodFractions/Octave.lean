import Arche.Lessons.Next.N5GoodFractions.Simultaneous

/-! How many steps make an octave (`nt.good-fractions.eg-octave`). -/

namespace Arche.Lessons.Next.N5GoodFractions.Octave

/-- The fifth, in octaves. -/
noncomputable def fifth : ℝ := Real.logb 2 (3 / 2)

/-- The major third, in octaves. -/
noncomputable def third : ℝ := Real.logb 2 (5 / 4)

/-- Comparison of powers gives bounds for a logarithm. -/
lemma lower {m n a b : ℕ} (hn : 0 < n) (hb : 0 < b) (h : 2 ^ a * n ^ b < m ^ b) :
    (a / b : ℝ) < Real.logb 2 (m / n) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (2 : ℝ) ^ a < (m / n : ℝ) ^ b := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast h
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [div_lt_iff₀ b0]; linarith

lemma upper {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (h : m ^ b < 2 ^ a * n ^ b) :
    Real.logb 2 (m / n) < (a / b : ℝ) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (m / n : ℝ) ^ b < (2 : ℝ) ^ a := by
    rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [lt_div_iff₀ b0]; linarith

/-- `18641/31867 < log₂(3/2) < 1346/2301`. -/
lemma fifth_bounds : (18641 / 31867 : ℝ) < fifth ∧ fifth < (1346 / 2301 : ℝ) := by
  have h1 := lower (m := 3) (n := 2) (a := 18641) (b := 31867) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h2 := upper (m := 3) (n := 2) (a := 1346) (b := 2301) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `1082/3361 < log₂(5/4) < 207/643`. -/
lemma third_bounds : (1082 / 3361 : ℝ) < third ∧ third < (207 / 643 : ℝ) := by
  have h1 := lower (m := 5) (n := 4) (a := 1082) (b := 3361) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h2 := upper (m := 5) (n := 4) (a := 207) (b := 643) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `y` is `x`, rounded to four decimals. -/
def Rounded (x y : ℝ) : Prop := |x - y| ≤ 1 / 2 * (1 / 10 ^ 4)

/-- `nt.good-fractions.eg-octave`. The two intervals; the table, where the fifth for `q = 28` is
`16.3790` (`28 log₂(3/2) = 16.378950…`); the multiple `84`, for which the error of the fifth grows by
the factor `7`; the promise of the theorem for `N = 7` and `N = 16`, and what `12` and `53` do. -/
theorem octave :
    ((2 : ℝ) ^ fifth = 3 / 2 ∧ (2 : ℝ) ^ third = 5 / 4) ∧
    (Rounded (12 * fifth) 7.0196 ∧ Rounded (12 * third) 3.8631 ∧
      Rounded (28 * fifth) 16.3790 ∧ Rounded (28 * third) 9.0140 ∧
      Rounded (53 * fifth) 31.0030 ∧ Rounded (53 * third) 17.0622 ∧
      Rounded (84 * fifth) 49.1369 ∧ Rounded (84 * third) 27.0420) ∧
    ((84 : ℕ) = 7 * 12 ∧ (84 : ℕ) = 3 * 28 ∧
      |84 * fifth - 49| = 7 * |12 * fifth - 7|) ∧
    ((∃ (q : ℕ) (p r : ℤ), 1 ≤ q ∧ q ≤ 49 ∧ |q * fifth - p| < 1 / 7 ∧ |q * third - r| < 1 / 7) ∧
      |12 * fifth - 7| < 1 / 7 ∧ |12 * third - 4| < 1 / 7 ∧ Rounded |12 * third - 4| 0.1369) ∧
    ((∃ (q : ℕ) (p r : ℤ), 1 ≤ q ∧ q ≤ 256 ∧ |q * fifth - p| < 1 / 16 ∧
        |q * third - r| < 1 / 16) ∧
      |53 * fifth - 31| < 1 / 16 ∧ |53 * third - 17| < 1 / 16) := by
  obtain ⟨f1, f2⟩ := fifth_bounds
  obtain ⟨t1, t2⟩ := third_bounds
  have promise (N : ℕ) (hN : 1 ≤ N) : ∃ (q : ℕ) (p r : ℤ), 1 ≤ q ∧ q ≤ N ^ 2 ∧
      |q * fifth - p| < 1 / N ∧ |q * third - r| < 1 / N := by
    obtain ⟨q, p, q1, q2, h⟩ := (Simultaneous.simultaneous (m := 2) (by norm_num)
      ![fifth, third]).1 N hN
    exact ⟨q, p 0, p 1, q1, q2, h 0, h 1⟩
  have e4 : |12 * third - 4| = 4 - 12 * third := by
    rw [abs_of_neg (by norm_num at *; linarith)]; ring
  refine ⟨⟨Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by simpa using promise 7 (by norm_num), ?_, ?_, ?_⟩,
    ⟨by simpa using promise 16 (by norm_num), ?_, ?_⟩⟩
  · unfold Rounded
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num at * <;>
      linarith
  · rw [show 84 * fifth - 49 = 7 * (12 * fifth - 7) by ring, abs_mul]; norm_num
  · rw [abs_lt]; constructor <;> norm_num at * <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at * <;> linarith
  · unfold Rounded
    rw [e4, abs_le]; constructor <;> norm_num at * <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at * <;> linarith
  · rw [abs_lt]; constructor <;> norm_num at * <;> linarith

end Arche.Lessons.Next.N5GoodFractions.Octave
