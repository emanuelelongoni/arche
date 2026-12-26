import Arche.Lessons.Next.N5GoodFractions.ProductOfRests

/-!
Pell's equation for twenty-nine (`x.nt.good-fractions.twenty-nine`). The pair `(p_k, q_k)` of the
prose is `(p √29 (k+1), q √29 (k+1))`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.TwentyNine

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits.PellFraction (Period periodOf)
open Arche.Lessons.Next.N5GoodFractions.Backwards (step least start notSquare)
open Arche.Lessons.Next.N5GoodFractions.ProductOfRests (product_of_rests signOf start' next)

lemma ns : ¬IsSquare 29 := notSquare 5 (by norm_num) (by norm_num)

/-- Step 1. The digits, the complete quotients and the convergents of `√29`. -/
lemma root29 : IsLeast {l | Period 29 l} 5 ∧
    (a √(29:ℕ) 0 = 5 ∧ a √(29:ℕ) 1 = 2 ∧ a √(29:ℕ) 2 = 1 ∧ a √(29:ℕ) 3 = 1 ∧ a √(29:ℕ) 4 = 2 ∧
      a √(29:ℕ) 5 = 10) ∧
    (t √(29:ℕ) 1 = ((5:ℤ) + √(29:ℕ))/(4:ℤ) ∧ t √(29:ℕ) 2 = ((3:ℤ) + √(29:ℕ))/(5:ℤ) ∧
      t √(29:ℕ) 3 = ((2:ℤ) + √(29:ℕ))/(5:ℤ) ∧ t √(29:ℕ) 4 = ((3:ℤ) + √(29:ℕ))/(4:ℤ) ∧
      t √(29:ℕ) 5 = ((5:ℤ) + √(29:ℕ))/(1:ℤ) ∧ t √(29:ℕ) 6 = t √(29:ℕ) 1) ∧
    ((p √(29:ℕ) 1 = 5 ∧ q √(29:ℕ) 1 = 1) ∧ (p √(29:ℕ) 2 = 11 ∧ q √(29:ℕ) 2 = 2) ∧
      (p √(29:ℕ) 3 = 16 ∧ q √(29:ℕ) 3 = 3) ∧ (p √(29:ℕ) 4 = 27 ∧ q √(29:ℕ) 4 = 5) ∧
      (p √(29:ℕ) 5 = 70 ∧ q √(29:ℕ) 5 = 13)) := by
  obtain ⟨a0, t1⟩ := step 5 1 5 5 4 (start 29) (by norm_num)
  obtain ⟨a1, t2⟩ := step 5 2 2 3 5 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 5 3 1 2 5 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 5 4 1 3 4 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 5 5 2 5 1 t4 (by norm_num)
  obtain ⟨a5, t6⟩ := step 5 6 10 5 4 t5 (by norm_num)
  have L := least ((periodOf (notSquare 5 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t6.trans t1.symm)) fun j j0 j5 => by interval_cases j <;> omega
  have c0 := start' a0
  have c1 := next (u := 11) (v := 2) c0 a1 (by norm_num)
  have c2 := next (u := 16) (v := 3) c1 a2 (by norm_num)
  have c3 := next (u := 27) (v := 5) c2 a3 (by norm_num)
  have c4 := next (u := 70) (v := 13) c3 a4 (by norm_num)
  exact ⟨L, ⟨a0, a1, a2, a3, a4, a5⟩, ⟨t1, t2, t3, t4, t5, t6.trans t1.symm⟩,
    c0.2.2, c1.2.2, c2.2.2, c3.2.2, c4.2.2⟩

/-- Step 2, first part: the solutions with `±1` are the powers of `70 + 13√29`, and the sign of
the `j`-th one is `(-1)^j`. -/
lemma powers : (∀ x y : ℤ, (1 ≤ x ∧ 1 ≤ y ∧ (x^2 - 29*y^2 = 1 ∨ x^2 - 29*y^2 = -1)) ↔
      ∃ j ≥ 1, x + y*√29 = (70 + 13*√29)^j) ∧
    ∀ (x y : ℤ) (j : ℕ), x + y*√29 = (70 + 13*√29)^j → x^2 - 29*y^2 = (-1)^j := by
  obtain ⟨L, -, -, -, -, -, -, P, Q⟩ := root29
  obtain ⟨E, S⟩ := ((product_of_rests (by norm_num) ns).2 5 L _ rfl).1
  have E1 := E 1 le_rfl
  rw [pow_one, one_mul, P, Q] at E1
  rw [← E1] at S
  push_cast at S
  refine ⟨S, fun x y j e => ?_⟩
  have G := signOf ns (u := 70) (v := 13) (x := x) (y := y) (j := j) (by push_cast; exact e)
  norm_num at G
  exact G

/-- x.nt.good-fractions.twenty-nine.solution. `√29 = [5; 2, 1, 1, 2, 10, …]` with the least period 5
and the table of the complete quotients; the convergents; `(9801, 1820)` is the least solution of
`x² - 29y² = 1` in integers `x, y ≥ 1`, in both coordinates; and the solutions of
`x² - 29y² = -1` in integers `x, y ≥ 1` are given by the odd powers of `70 + 13√29`. -/
theorem twenty_nine :
    (IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √29 (k+l) = a √29 k} 5 ∧
      (a √29 0 = 5 ∧ a √29 1 = 2 ∧ a √29 2 = 1 ∧ a √29 3 = 1 ∧ a √29 4 = 2 ∧ a √29 5 = 10) ∧
      (t √29 1 = (5 + √29)/4 ∧ t √29 2 = (3 + √29)/5 ∧ t √29 3 = (2 + √29)/5 ∧
        t √29 4 = (3 + √29)/4 ∧ t √29 5 = 5 + √29 ∧ t √29 6 = t √29 1) ∧
      ((p √29 1 = 5 ∧ q √29 1 = 1) ∧ (p √29 2 = 11 ∧ q √29 2 = 2) ∧ (p √29 3 = 16 ∧ q √29 3 = 3) ∧
        (p √29 4 = 27 ∧ q √29 4 = 5) ∧ (p √29 5 = 70 ∧ q √29 5 = 13))) ∧
    ((9801:ℤ)^2 - 29*1820^2 = 1 ∧
      ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → x^2 - 29*y^2 = 1 → 9801 ≤ x ∧ 1820 ≤ y) ∧
    ∀ x y : ℤ, (1 ≤ x ∧ 1 ≤ y ∧ x^2 - 29*y^2 = -1) ↔
      ∃ j, Odd j ∧ x + y*√29 = (70 + 13*√29)^j := by
  have T := root29
  push_cast at T
  rw [div_one] at T
  obtain ⟨S, sign⟩ := powers
  have R0 := Real.sqrt_nonneg 29
  have sq : √29^2 = 29 := Real.sq_sqrt (by norm_num)
  refine ⟨T, ⟨by norm_num, fun x y hx hy e => ?_⟩, fun x y => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj, E⟩ := (S x y).mp ⟨hx, hy, Or.inl e⟩
    have s := sign x y j E
    rw [e] at s
    -- the exponent is even, so at least two
    have j2 : 2 ≤ j := by
      by_contra! c
      obtain rfl : j = 1 := by omega
      norm_num at s
    have big : 9801 + 1820*√29 ≤ x + y*√29 := by
      rw [E, show 9801 + 1820*√29 = (70 + 13*√29)^2 by linear_combination -169*sq]
      exact pow_le_pow_right₀ (by linarith) j2
    have y1 : 1820 ≤ y := by
      by_contra! c
      have x1 : x < 9801 := by nlinarith
      have c' : (y:ℝ) < 1820 := by exact_mod_cast c
      have x1' : (x:ℝ) < 9801 := by exact_mod_cast x1
      nlinarith
    exact ⟨by nlinarith, y1⟩
  · rintro ⟨hx, hy, e⟩
    obtain ⟨j, hj, E⟩ := (S x y).mp ⟨hx, hy, Or.inr e⟩
    have s := sign x y j E
    rw [e] at s
    refine ⟨j, ?_, E⟩
    by_contra ne
    rw [(Nat.not_odd_iff_even.mp ne).neg_one_pow] at s
    norm_num at s
  · rintro ⟨j, o, E⟩
    obtain ⟨hx, hy, -⟩ := (S x y).mpr ⟨j, o.pos, E⟩
    exact ⟨hx, hy, by rw [sign x y j E, o.neg_one_pow]⟩

end Arche.Lessons.Next.N5GoodFractions.TwentyNine
