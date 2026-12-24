import Arche.Lessons.ContinuedFractions.Best
import Arche.Lessons.ContinuedFractions.Error
import Arche.Lessons.Approximation.Pi

namespace Arche.Lessons.ContinuedFractions.Pi
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Comparison
open Arche.Lessons.ContinuedFractions.Best
open Real
noncomputable section

private lemma lo : 3.14159265358979 < π := by linarith [pi_gt_d20]
private lemma hi : π < 3.14159265358980 := by linarith [pi_lt_d20]
private lemma ir : Irrational π := Arche.Lessons.Approximation.Pi.piIrrational

/-- The rule with integral parts, applied five times. -/
lemma digits : a π 0 = 3 ∧ a π 1 = 7 ∧ a π 2 = 15 ∧ a π 3 = 1 ∧ a π 4 = 292 := by
  have l := lo
  have u := hi
  have step (n : ℕ) (d : ℤ) (H : a π n = d) : t π (n+1) = 1 / (t π n - d) := by
    rw [← H]; rfl
  have a0 : a π 0 = 3 := Int.floor_eq_iff.mpr
    (by change ((3:ℤ):ℝ) ≤ π ∧ π < _; push_cast; constructor <;> linarith)
  have t1 : t π 1 = 1 / (π - 3) := by rw [step 0 3 a0]; push_cast; rfl
  have a1 : a π 1 = 7 := by
    rw [a, t1, Int.floor_eq_iff, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    push_cast; constructor <;> linarith
  have t2 : t π 2 = (π - 3) / (22 - 7*π) := by
    have h1 : π - 3 ≠ 0 := by linarith
    have h2 : 22 - 7*π ≠ 0 := by linarith
    rw [step 1 7 a1, t1, show 1/(π-3) - ((7:ℤ):ℝ) = (22 - 7*π)/(π-3) by push_cast; field_simp; ring,
      one_div_div]
  have a2 : a π 2 = 15 := by
    rw [a, t2, Int.floor_eq_iff, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    push_cast; constructor <;> linarith
  have t3 : t π 3 = (22 - 7*π) / (106*π - 333) := by
    have h2 : 22 - 7*π ≠ 0 := by linarith
    rw [step 2 15 a2, t2, show (π - 3) / (22 - 7*π) - ((15:ℤ):ℝ) = (106*π - 333)/(22 - 7*π) by
      rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]; push_cast; ring, one_div_div]
  have a3 : a π 3 = 1 := by
    rw [a, t3, Int.floor_eq_iff, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    push_cast; constructor <;> linarith
  have t4 : t π 4 = (106*π - 333) / (355 - 113*π) := by
    have h3 : 106*π - 333 ≠ 0 := by linarith
    rw [step 3 1 a3, t3, show (22 - 7*π) / (106*π - 333) - ((1:ℤ):ℝ) = (355 - 113*π)/(106*π - 333) by
      rw [eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]; push_cast; ring, one_div_div]
  have a4 : a π 4 = 292 := by
    rw [a, t4, Int.floor_eq_iff, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    push_cast; constructor <;> linarith
  exact ⟨a0, a1, a2, a3, a4⟩

/-- The first five convergents. -/
lemma table : (List.range 5).map (fun n => (p π (n+1), q π (n+1))) =
    [(3,1), (22,7), (333,106), (355,113), (103993,33102)] := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := digits
  rw [show List.range 5 = [0,1,2,3,4] by decide]
  norm_num [p, q, a0, a1, a2, a3, a4]

/-- nt.continued-fractions.error for the convergent before the digit 292. -/
lemma error_355 : |π - 355/113| < 1 / (292 * 113^2) := by
  have E := ((Error.error ir).2.2 3).2
  have T := table
  rw [show List.range 5 = [0,1,2,3,4] by decide] at T
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at T
  obtain ⟨-, -, -, ⟨P, Q⟩, -⟩ := T
  rw [P, Q, digits.2.2.2.2] at E
  push_cast at E
  exact E

/-- No denominator below 33102 gives a smaller value. -/
lemma smallest (u v : ℤ) (h1 : 1 ≤ v) (h2 : v < 33102) : |113 * π - 355| ≤ |v * π - u| := by
  have T := table
  rw [show List.range 5 = [0,1,2,3,4] by decide] at T
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at T
  obtain ⟨-, -, -, ⟨P, Q⟩, ⟨-, Q'⟩, -⟩ := T
  have c := compare ir 3 u v h1 (by rw [Q']; exact h2)
  rw [P, Q] at c
  exact_mod_cast c

/-- `13/4` is best of the first kind: the denominators 1, 2, 3 and 4 are compared one by one. -/
lemma first_13_4 : First π 13 4 := by
  have l := lo
  have u := hi
  refine ⟨by norm_num, by norm_num, fun r s h1 h2 ne => ?_⟩
  have D : |π - ((13:ℤ):ℝ)/((4:ℤ):ℝ)| < 0.11 := by
    rw [abs_lt]; push_cast; constructor <;> linarith
  refine D.trans ?_
  have key (A B : ℤ) (hAB : r ≤ A ∨ B ≤ r) (hs : (0:ℝ) < s) (hA : (A:ℝ) < (π - 0.11) * s)
      (hB : (π + 0.11) * s < B) : 0.11 < |π - (r:ℝ)/s| := by
    rw [lt_abs]
    rcases hAB with H | H
    · left
      have : (r:ℝ) ≤ A := by exact_mod_cast H
      have := (div_lt_iff₀ hs).mpr (this.trans_lt hA)
      linarith
    · right
      have : (B:ℝ) ≤ r := by exact_mod_cast H
      have := (lt_div_iff₀ hs).mpr (hB.trans_le this)
      linarith
  have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact key 3 4 (by omega) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact key 6 7 (by omega) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact key 9 10 (by omega) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · have : r ≠ 13 := fun E => ne (by rw [E])
    exact key 12 14 (by omega) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

/-- nt.continued-fractions.eg-pi. The digits, the convergents, the large digit, and the
intermediate fractions with `k = 0`. -/
theorem pi_example :
    -- the digits
    (3.14159265358979 < π ∧ π < 3.14159265358980) ∧ Irrational π ∧
    (a π 0 = 3 ∧ a π 1 = 7 ∧ a π 2 = 15 ∧ a π 3 = 1 ∧ a π 4 = 292) ∧
    -- the convergents
    (List.range 5).map (fun n => (p π (n+1), q π (n+1))) =
      [(3,1), (22,7), (333,106), (355,113), (103993,33102)] ∧
    -- a large digit
    (|π - 355/113| < 1 / (292 * 113^2) ∧ (1:ℝ) / (292 * 113^2) < 0.00000027) ∧
    ((∀ y : ℝ, ∃ r : ℤ, |y - r/113| ≤ 1/226) ∧ ∃ y : ℝ, ∀ r : ℤ, 1/226 ≤ |y - r/113|) ∧
    (∀ u v : ℤ, 1 ≤ v → v < 33102 → |113 * π - 355| ≤ |v * π - u|) ∧
    -- between three and twenty-two sevenths
    (([1,2,3,4,5,6] : List ℤ).map (fun s => (p π 0 + s * p π 1, q π 0 + s * q π 1)) =
      [(4,1), (7,2), (10,3), (13,4), (16,5), (19,6)]) ∧
    (|π - 3| < |π - 4/1| ∧ |π - 3| < |π - 7/2| ∧ |π - 3| < |π - 10/3|) ∧
    |π - 13/4| < |π - 3| ∧ First π 13 4 ∧ ¬ Second π 13 4 ∧
    0.4 < |4 * π - 13| ∧ |π - 3| < 0.2 := by
  have l := lo
  have u := hi
  have three : |π - 3| = π - 3 := abs_of_pos (by linarith)
  have four : |4 * π - 13| = 13 - 4 * π := by rw [abs_of_neg (by linarith)]; ring
  refine ⟨⟨l, u⟩, ir, digits, table, ⟨error_355, by norm_num⟩, ⟨fun y => ?_, 1/226, fun r => ?_⟩,
    smallest, ?_, ⟨?_, ?_, ?_⟩, ?_, first_13_4, fun S => ?_, ?_, ?_⟩
  · refine ⟨round (113 * y), ?_⟩
    have := abs_le.mp (abs_sub_round (113 * y))
    rw [abs_le]
    constructor <;> linarith
  · rw [le_abs]
    rcases le_or_gt r 0 with H | H
    · left
      have : (r:ℝ) ≤ 0 := by exact_mod_cast H
      linarith
    · right
      have : (1:ℝ) ≤ r := by exact_mod_cast H
      linarith
  · norm_num [p, q, digits.1]
  · rw [three, abs_of_neg (by linarith)]; linarith
  · rw [three, abs_of_neg (by linarith)]; linarith
  · rw [three, abs_of_neg (by linarith)]; linarith
  · rw [three, abs_of_neg (by linarith)]; linarith
  · have c := S.2.2 3 1 le_rfl (by norm_num) (by norm_num)
    push_cast at c
    rw [one_mul, three, four] at c
    linarith
  · rw [four]; linarith
  · rw [three]; linarith

end
end Arche.Lessons.ContinuedFractions.Pi
