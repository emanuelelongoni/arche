import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.Derivatives.Taylor

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.deriv.taylor.wandering-centre`, stated in the opening, in
the pause on the sine of 1 and in the recalled guess.
-/

namespace Arche.Developments.WanderingCentre.Claim1

open Real Finset Nat

/-- Taylor's theorem for the sine at 0, with an even number of steps `2m`: the next derivative is
the cosine, up to its sign. -/
lemma sine (m : ℕ) {x : ℝ} (hx : 0 < x) : ∃ u ∈ Set.Ioo 0 x,
    sin x = taylorPoly sin (2 * m) 0 x + (-1) ^ m * cos u / (2 * m + 1)! * x ^ (2 * m + 1) := by
  obtain ⟨u, hu, e⟩ := Arche.Lessons.Derivatives.Taylor.remainder
    (fun k => iteratedDeriv k sin) (2 * m) hx.ne fun t _ k _ => by
      simpa only [iteratedDeriv_succ] using (differentiable_iteratedDeriv_sin k t).hasDerivAt
  rw [min_eq_left hx.le, max_eq_right hx.le] at hu
  refine ⟨u, hu, ?_⟩
  simpa [iteratedDeriv_odd_sin, Arche.Lessons.Derivatives.Taylor.poly, taylorPoly] using e

/-- The even terms are 0 and the odd ones have changing signs. -/
lemma poly_succ (m : ℕ) (x : ℝ) : taylorPoly sin (2 * (m + 1)) 0 x =
    taylorPoly sin (2 * m) 0 x + (-1) ^ m / (2 * m + 1)! * x ^ (2 * m + 1) := by
  rw [taylorPoly, taylorPoly, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ,
    sum_range_succ _ (2 * m + 1), show 2 * m + 1 + 1 = 2 * (m + 1) by ring, iteratedDeriv_even_sin,
    iteratedDeriv_odd_sin]
  simp

lemma poly_zero (x : ℝ) : taylorPoly sin (2 * 0) 0 x = 0 := by simp [taylorPoly]

lemma poly_six (x : ℝ) : taylorPoly sin 6 0 x = x - x ^ 3 / 6 + x ^ 5 / 120 := by
  rw [show 6 = 2 * (2 + 1) from rfl, poly_succ, poly_succ, show 2 * 1 = 2 * (0 + 1) from rfl,
    poly_succ, poly_zero]
  norm_num [Nat.factorial]
  ring

lemma poly_ten (x : ℝ) : taylorPoly sin 10 0 x =
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  rw [show 10 = 2 * (4 + 1) from rfl, poly_succ, show 2 * 4 = 2 * (3 + 1) from rfl, poly_succ,
    show 2 * 3 = 6 from rfl, poly_six]
  norm_num [Nat.factorial]
  ring

lemma poly_five (x : ℝ) : taylorPoly sin 5 0 x = taylorPoly sin 6 0 x := by
  rw [taylorPoly, taylorPoly, sum_range_succ _ 6, show iteratedDeriv 6 sin = _ from
    iteratedDeriv_even_sin 3]
  simp

/-- The guess with three terms is too large, by less than `x⁷/5040`. -/
lemma three_terms {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    0 < x - x ^ 3 / 6 + x ^ 5 / 120 - sin x ∧
      x - x ^ 3 / 6 + x ^ 5 / 120 - sin x < x ^ 7 / 5040 := by
  obtain ⟨u, hu, e⟩ := sine 3 hx
  rw [show 2 * 3 = 6 from rfl, poly_six] at e
  norm_num [Nat.factorial] at e
  have c0 : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos],
    by linarith [hu.2, pi_gt_three]⟩
  have c1 : cos u < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hu.2, pi_gt_three]) hu.1
  have p : 0 < x ^ 7 := by positivity
  constructor <;> nlinarith

/-- The claim `m1`. -/
theorem certificate :
    -- the three terms and the sine of 0.1 have the same first ten digits after the point,
    -- 0.0998334166
    (⌊(10 : ℝ) ^ 10 * (0.1 - 0.001 / 6 + 0.00001 / 120)⌋ = 998334166 ∧
      ⌊(10 : ℝ) ^ 10 * sin 0.1⌋ = 998334166) ∧
    -- the three terms for the angle 1 are the Taylor polynomial of the degree 5, and also of 6
    (taylorPoly sin 5 0 1 = 1 - 1 / 6 + 1 / 120 ∧ taylorPoly sin 6 0 1 = 1 - 1 / 6 + 1 / 120) ∧
    -- they are too large for the sine of 1, by less than 1/5040
    (sin 1 < 1 - 1 / 6 + 1 / 120 ∧ (1 - 1 / 6 + 1 / 120) - sin 1 < 1 / 5040) ∧
    -- the bounds of the pause
    (0.84146 < sin 1 ∧ sin 1 < 0.84167) ∧
    -- and the true value 0.841470...
    (0.84147 < sin 1 ∧ sin 1 < 0.841471) := by
  obtain ⟨a, b⟩ := three_terms (x := 0.1) (by norm_num) (by norm_num)
  obtain ⟨c, d⟩ := three_terms (x := 1) (by norm_num) le_rfl
  norm_num at a b c d
  obtain ⟨u, hu, e⟩ := sine 5 one_pos
  rw [show 2 * 5 = 10 from rfl, poly_ten] at e
  norm_num [Nat.factorial] at e
  -- the cosine of a number below 1 is more than 1/2
  have c0 : 1 / 2 < cos u := by
    have := one_sub_sq_div_two_le_cos (x := u)
    nlinarith [hu.1, hu.2]
  have c1 := cos_le_one u
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Int.floor_eq_iff]; norm_num
  · rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
  · rw [poly_five, poly_six]; norm_num
  · rw [poly_six]; norm_num
  all_goals norm_num; linarith

end Arche.Developments.WanderingCentre.Claim1
