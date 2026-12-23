import Arche.Lessons.GammaFunction.Ball

namespace Arche.Lessons.ConvexBodies.FalseBall
open MeasureTheory Real

/-- The volume of the closed unit ball. -/
noncomputable def V (n : ℕ) : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The formula of ana.gamma.ball, for the closed ball. -/
lemma formula (n : ℕ) (hn : 1 ≤ n) : V n = π ^ ((n:ℝ)/2) / Gamma ((n:ℝ)/2+1) := by
  have : NeZero n := ⟨by omega⟩
  rw [← GammaFunction.Ball.bell n hn, V, GammaFunction.Ball.V, measureReal_def, measureReal_def,
    Measure.addHaar_closedBall_eq_addHaar_ball]

lemma gamma_seven_halves : Gamma (7/2) = 15/8 * √π := by
  rw [show (7:ℝ)/2 = 5/2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (5:ℝ)/2 = 3/2 + 1 by norm_num, Gamma_add_one (by norm_num),
    show (3:ℝ)/2 = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

lemma five : V 5 = 8 * π ^ 2 / 15 := by
  rw [formula 5 (by norm_num), show ((5:ℕ):ℝ)/2 + 1 = 7/2 by norm_num, gamma_seven_halves,
    show ((5:ℕ):ℝ)/2 = 2 + 1/2 by norm_num, rpow_add pi_pos, ← sqrt_eq_rpow, rpow_two]
  have := sqrt_pos.mpr pi_pos
  field_simp

lemma six : V 6 = π ^ 3 / 6 := by
  rw [formula 6 (by norm_num), show ((6:ℕ):ℝ)/2 + 1 = (3:ℕ) + 1 by norm_num,
    Gamma_nat_eq_factorial, show ((6:ℕ):ℝ)/2 = (3:ℕ) by norm_num, rpow_natCast]
  norm_num [Nat.factorial]

lemma ratio : V 6 / V 5 = 5 * π / 16 := by
  rw [five, six]
  have := pi_pos
  field_simp
  norm_num

/-- As `π < 16/5`, dimension six has the smaller ball. -/
lemma smaller : V 6 < V 5 := by
  have p : 0 < V 5 := by rw [five]; positivity
  rw [← div_lt_one p, ratio]
  linarith [pi_lt_d2]

/-- geo.convex-bodies.false-ball.witness. The volumes of the unit balls do not increase. -/
theorem refuted : ¬ ∀ n : ℕ, 1 ≤ n → V n < V (n + 1) :=
  fun h => lt_asymm (h 5 (by norm_num)) smaller

/-- The values and the quotient given in the witness. -/
theorem values : V 5 = 8 * π ^ 2 / 15 ∧ V 6 = π ^ 3 / 6 ∧ V 6 / V 5 = 5 * π / 16 :=
  ⟨five, six, ratio⟩

end Arche.Lessons.ConvexBodies.FalseBall
