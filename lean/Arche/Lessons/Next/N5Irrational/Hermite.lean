import Mathlib

/-! Hermite's polynomials for `e` and `e²` with `p = 3` and `p = 5` (`nt.irrational.eg-hermite`). -/

namespace Arche.Lessons.Next.N5Irrational.Hermite
open Finset Polynomial

/-- `f = x^(p-1) (x-1)^p (x-2)^p / (p-1)!`. -/
noncomputable def f (p : ℕ) : ℚ[X] :=
  C (1 / ((p - 1).factorial : ℚ)) * (X ^ (p - 1) * (X - 1) ^ p * (X - 2) ^ p)

/-- `F = f + f' + f'' + ⋯`, up to the derivative of the order `3p - 1`, the degree of `f`. -/
noncomputable def F (p : ℕ) : ℚ[X] := ∑ j ∈ range (3 * p), derivative^[j] (f p)

/-- The derivatives at `c` are read off from the powers of `h` in `f(c + h)`. -/
private lemma value (p : ℕ) (c : ℤ) (l : List ℤ)
    (h : ((X ^ (p - 1) * (X - 1) ^ p * (X - 2) ^ p : ℤ[X])).comp (X + C c)
      = ∑ i ∈ range l.length, C (l.getD i 0) * X ^ i) (j : ℕ) :
    (derivative^[j] (f p)).eval (c : ℚ)
      = (j.factorial : ℚ) * (l.getD j 0 : ℤ) / ((p - 1).factorial : ℚ) := by
  have e : f p = C (1 / ((p - 1).factorial : ℚ)) *
      (X ^ (p - 1) * (X - 1) ^ p * (X - 2) ^ p : ℤ[X]).map (Int.castRingHom ℚ) := by
    simp [f]
  have co : (derivative^[j] (X ^ (p - 1) * (X - 1) ^ p * (X - 2) ^ p : ℤ[X])).eval c
      = j.factorial * l.getD j 0 := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff, taylor_apply,
      h, nsmul_eq_mul]
    congr 1
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with hj
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [e, iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_map,
    show (c : ℚ) = Int.castRingHom ℚ c from rfl, eval_map_apply, co]
  simp; ring

/-- The derivatives of `f` at `0` for `p = 3`. -/
def d30 : List ℤ :=
  [0, 0, 8, -108, 792, -3780, 11880, -22680, 20160]

private lemma at30 (j : ℕ) : (derivative^[j] (f 3)).eval 0 = (d30.getD j 0 : ℤ) := by
  have h := value 3 0 [0, 0, 8, -36, 66, -63, 33, -9, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_zero] at h
  rw [h]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · interval_cases j <;> norm_num [d30, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d30] using hj)]
    simp

/-- The derivatives of `f` at `1` for `p = 3`. -/
def d31 : List ℤ :=
  [0, 0, 0, -3, 12, 120, -720, -2520, 20160]

private lemma at31 (j : ℕ) : (derivative^[j] (f 3)).eval 1 = (d31.getD j 0 : ℤ) := by
  have h := value 3 1 [0, 0, 0, -1, 1, 2, -2, -1, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_one] at h
  rw [h]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · interval_cases j <;> norm_num [d31, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d31] using hj)]
    simp

/-- The derivatives of `f` at `2` for `p = 3`. -/
def d32 : List ℤ :=
  [0, 0, 0, 12, 192, 1500, 6840, 17640, 20160]

private lemma at32 (j : ℕ) : (derivative^[j] (f 3)).eval 2 = (d32.getD j 0 : ℤ) := by
  have h := value 3 2 [0, 0, 0, 4, 16, 25, 19, 7, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_ofNat] at h
  rw [h]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · interval_cases j <;> norm_num [d32, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d32] using hj)]
    simp

/-- The derivatives of `f` at `0` for `p = 5`. -/
def d50 : List ℤ :=
  [0, 0, 0, 0, 32, -1200, 24000, -327600, 3309600,
    -25446960, 148932000, -648648000, 1995840000, -3891888000, 3632428800]

private lemma at50 (j : ℕ) : (derivative^[j] (f 5)).eval 0 = (d50.getD j 0 : ℤ) := by
  have h := value 5 0 [0, 0, 0, 0, 32, -240, 800, -1560, 1970, -1683, 985, -390, 100, -15, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_zero] at h
  rw [h]
  rcases Nat.lt_or_ge j 15 with hj | hj
  · interval_cases j <;> norm_num [d50, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d50] using hj)]
    simp

/-- The derivatives of `f` at `1` for `p = 5`. -/
def d51 : List ℤ :=
  [0, 0, 0, 0, 0, -5, 30, 840, -6720,
    -90720, 907200, 6652800, -79833600, -259459200, 3632428800]

private lemma at51 (j : ℕ) : (derivative^[j] (f 5)).eval 1 = (d51.getD j 0 : ℤ) := by
  have h := value 5 1 [0, 0, 0, 0, 0, -1, 1, 4, -4, -6, 6, 4, -4, -1, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_one] at h
  rw [h]
  rcases Nat.lt_or_ge j 15 with hj | hj
  · interval_cases j <;> norm_num [d51, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d51] using hj)]
    simp

/-- The derivatives of `f` at `2` for `p = 5`. -/
def d52 : List ℤ :=
  [0, 0, 0, 0, 0, 80, 3360, 72240, 1021440,
    10296720, 75751200, 402494400, 1476921600, 3372969600, 3632428800]

private lemma at52 (j : ℕ) : (derivative^[j] (f 5)).eval 2 = (d52.getD j 0 : ℤ) := by
  have h := value 5 2 [0, 0, 0, 0, 0, 16, 112, 344, 608, 681, 501, 242, 74, 13, 1]
    (by simp [sum_range_succ]; ring) j
  simp only [Int.cast_ofNat] at h
  rw [h]
  rcases Nat.lt_or_ge j 15 with hj | hj
  · interval_cases j <;> norm_num [d52, Nat.factorial]
  · rw [List.getD_eq_default _ _ (by simpa using hj),
      List.getD_eq_default _ _ (by simpa [d52] using hj)]
    simp

private lemma row3 : (F 3).eval 0 = 6272 ∧ (F 3).eval 1 = 17049 ∧ (F 3).eval 2 = 46344 := by
  simp only [F, eval_finsetSum, at30, at31, at32]
  norm_num [sum_range_succ, d30, d31, d32]

private lemma row5 : (F 5).eval 0 = 1214222672 ∧ (F 5).eval 1 = 3300599425 ∧
    (F 5).eval 2 = 8971959440 := by
  simp only [F, eval_finsetSum, at50, at51, at52]
  norm_num [sum_range_succ, d50, d51, d52]

/-- All derivatives at `0, 1, 2` are integers that `p` divides, except `f^(p-1)(0) = 2^p`. -/
def OnlyOne (p : ℕ) : Prop :=
  (derivative^[p - 1] (f p)).eval 0 = 2 ^ p ∧
  (∀ j, j ≠ p - 1 → ∃ z : ℤ, (derivative^[j] (f p)).eval 0 = z ∧ (p : ℤ) ∣ z) ∧
  (∀ j, ∃ z : ℤ, (derivative^[j] (f p)).eval 1 = z ∧ (p : ℤ) ∣ z) ∧
  ∀ j, ∃ z : ℤ, (derivative^[j] (f p)).eval 2 = z ∧ (p : ℤ) ∣ z

private lemma dvd_list {p : ℤ} {l : List ℤ} (h : ∀ z ∈ l, p ∣ z) (j : ℕ) : p ∣ l.getD j 0 := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; exact dvd_zero _

private lemma only3 : OnlyOne 3 := by
  refine ⟨by rw [at30]; norm_num [d30], fun j hj => ⟨_, at30 j, ?_⟩,
    fun j => ⟨_, at31 j, dvd_list (by decide) j⟩, fun j => ⟨_, at32 j, dvd_list (by decide) j⟩⟩
  rcases Nat.lt_or_ge j 9 with h | h
  · interval_cases j <;> first | exact absurd rfl hj | (simp only [d30]; decide)
  · rw [List.getD_eq_default _ _ (by simpa [d30] using h)]; exact dvd_zero _

private lemma only5 : OnlyOne 5 := by
  refine ⟨by rw [at50]; norm_num [d50], fun j hj => ⟨_, at50 j, ?_⟩,
    fun j => ⟨_, at51 j, dvd_list (by decide) j⟩, fun j => ⟨_, at52 j, dvd_list (by decide) j⟩⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · interval_cases j <;> first | exact absurd rfl hj | (simp only [d50]; decide)
  · rw [List.getD_eq_default _ _ (by simpa [d50] using h)]; exact dvd_zero _

/-- `e` to fifteen decimals, from its series. -/
private lemma e_bounds : (2.718281828459045 : ℝ) < Real.exp 1 ∧
    Real.exp 1 < (2.718281828459046 : ℝ) := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 20) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  have := abs_le.mp h
  constructor <;> norm_num <;> linarith [this.1, this.2]

private lemma e2_bounds : (7.389056098930648 : ℝ) < Real.exp 1 ^ 2 ∧
    Real.exp 1 ^ 2 < (7.389056098930656 : ℝ) := by
  obtain ⟨h1, h2⟩ := e_bounds
  generalize Real.exp 1 = e at *
  constructor <;> norm_num at * <;> nlinarith

/-- `nt.irrational.eg-hermite`. The polynomials for `p = 3, 5`; the table; the quotients and their
errors; divisibility of the derivatives and of the values of `F`; every combination
`a_0 F(0) + a_1 F(1) + a_2 F(2)` with `p ∤ 2 a_0` is an integer that `p` does not divide; and the
equation that is nearly true. -/
theorem hermite :
    (f 3 = C (1 / 2) * (X ^ 2 * (X - 1) ^ 3 * (X - 2) ^ 3) ∧
      f 5 = C (1 / 24) * (X ^ 4 * (X - 1) ^ 5 * (X - 2) ^ 5) ∧
      F 3 = ∑ j ∈ range 9, derivative^[j] (f 3) ∧ F 5 = ∑ j ∈ range 15, derivative^[j] (f 5)) ∧
    ((F 3).eval 0 = 6272 ∧ (F 3).eval 1 = 17049 ∧ (F 3).eval 2 = 46344) ∧
    ((F 5).eval 0 = 1214222672 ∧ (F 5).eval 1 = 3300599425 ∧ (F 5).eval 2 = 8971959440) ∧
    ((2.71827 : ℝ) ≤ 17049 / 6272 ∧ (17049 / 6272 : ℝ) < 2.71828 ∧
      (7.38903 : ℝ) ≤ 46344 / 6272 ∧ (46344 / 6272 : ℝ) < 7.38904) ∧
    (|(17049 / 6272 : ℝ) - Real.exp 1| < 2 / 10 ^ 5 ∧
      |(46344 / 6272 : ℝ) - Real.exp 1 ^ 2| < 3 / 10 ^ 5) ∧
    (|(3300599425 / 1214222672 : ℝ) - Real.exp 1| < 2 / 10 ^ 12 ∧
      |(8971959440 / 1214222672 : ℝ) - Real.exp 1 ^ 2| < 2 / 10 ^ 12) ∧
    (OnlyOne 3 ∧ OnlyOne 5) ∧
    ((3 : ℤ) ∣ 17049 ∧ (3 : ℤ) ∣ 46344 ∧ ¬ (3 : ℤ) ∣ 6272 ∧
      (5 : ℤ) ∣ 3300599425 ∧ (5 : ℤ) ∣ 8971959440 ∧ ¬ (5 : ℤ) ∣ 1214222672) ∧
    (∀ a₀ a₁ a₂ : ℤ,
      (¬ (3 : ℤ) ∣ 2 * a₀ → ¬ (3 : ℤ) ∣ a₀ * 6272 + a₁ * 17049 + a₂ * 46344) ∧
      (¬ (5 : ℤ) ∣ 2 * a₀ →
        ¬ (5 : ℤ) ∣ a₀ * 1214222672 + a₁ * 3300599425 + a₂ * 8971959440)) ∧
    ((0.000555 : ℝ) < 8 * Real.exp 1 ^ 2 - 28 * Real.exp 1 + 17 ∧
      8 * Real.exp 1 ^ 2 - 28 * Real.exp 1 + 17 < 0.000565) ∧
    17 * (F 3).eval 0 - 28 * (F 3).eval 1 + 8 * (F 3).eval 2 = 4 := by
  obtain ⟨h1, h2⟩ := e_bounds
  obtain ⟨h3, h4⟩ := e2_bounds
  refine ⟨⟨by norm_num [f, Nat.factorial], by norm_num [f, Nat.factorial], rfl, rfl⟩, row3, row5,
    by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨only3, only5⟩, by norm_num,
    fun a₀ a₁ a₂ => ⟨by omega, by omega⟩, ⟨?_, ?_⟩, ?_⟩
  any_goals rw [abs_lt]; constructor <;> norm_num at * <;> linarith
  · norm_num at *; linarith
  · norm_num at *; linarith
  · rw [row3.1, row3.2.1, row3.2.2]; norm_num

end Arche.Lessons.Next.N5Irrational.Hermite
