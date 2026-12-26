import Arche.Lessons.Repairs.FalseNear

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim2

open Real Arche.Lessons.Repairs

/-!
Certificate for the claim `m2` of `dev.grp.sections.cocycle.square-roots`, stated in the section
"Moving the mistake": the jump is moved from -1 to 1.

`Circle` is the group of the complex numbers of absolute value 1, and `Circle.exp θ` is the number
with the angle `θ`, in radians.
-/

/-- `r` halves the angle, for the angle in `[0, 2π)`. -/
def HalvesFromZero (r : Circle → Circle) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 2 * π → r (Circle.exp θ) = Circle.exp (θ / 2)

/-- The number with the angle of `d` degrees. -/
noncomputable def deg (d : ℝ) : Circle := Circle.exp (d * (π / 180))

/-- Degrees add up when numbers are multiplied. -/
theorem deg_mul (a b : ℝ) : deg a * deg b = deg (a + b) := by
  rw [deg, deg, deg, ← Circle.exp_add, add_mul]

/-- A full turn changes nothing. -/
theorem deg_add_turn (a : ℝ) : deg (a + 360) = deg a := by
  rw [deg, deg, show (a + 360) * (π / 180) = a * (π / 180) + 2 * π by ring, Circle.exp_add_two_pi]

/-- Half a turn changes the sign. -/
theorem deg_add_half (a : ℝ) : deg (a + 180) = -deg a := by
  rw [deg, deg, show (a + 180) * (π / 180) = a * (π / 180) + π by ring, Circle.exp_add,
    FalseNear.exp_pi, mul_neg_one]

/-- The function halves degrees from 0 up to 360, without 360. -/
theorem HalvesFromZero.deg {r : Circle → Circle} (hr : HalvesFromZero r) {d : ℝ} (h0 : 0 ≤ d)
    (h1 : d < 360) : r (deg d) = deg (d / 2) := by
  have hp := pi_pos
  rw [Claim2.deg, hr _ (by positivity) (by nlinarith), Claim2.deg]
  congr 1
  ring

/-- Every number has an angle in `[0, 2π)`. -/
theorem exists_angle (z : Circle) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ Circle.exp θ = z := by
  obtain ⟨θ, ⟨⟨h1, h2⟩, rfl⟩, -⟩ := FalseNear.angle z
  have hp := pi_pos
  rcases le_or_gt 0 θ with h | h
  · exact ⟨θ, h, by linarith, rfl⟩
  · exact ⟨θ + 2 * π, by linarith, by linarith, Circle.exp_add_two_pi θ⟩

/-- Two angles in `[0, 2π)` of the same number are equal. -/
theorem angle_unique {θ φ : ℝ} (h1 : 0 ≤ θ) (h2 : θ < 2 * π) (h3 : 0 ≤ φ) (h4 : φ < 2 * π)
    (h : Circle.exp θ = Circle.exp φ) : θ = φ := by
  have key : Circle.exp (θ - π) = Circle.exp (φ - π) := by
    rw [Circle.exp_sub, Circle.exp_sub, h]
  rcases h1.eq_or_lt with rfl | h1'
  · rcases h3.eq_or_lt with rfl | h3'
    · rfl
    · have e : Circle.exp π = Circle.exp (φ - π) := by
        rw [← key, zero_sub, Circle.exp_neg, FalseNear.exp_pi, inv_neg, inv_one]
      have := (FalseNear.angle (Circle.exp π)).unique
        ⟨⟨by linarith [pi_pos], le_rfl⟩, rfl⟩ ⟨⟨by linarith, by linarith⟩, e.symm⟩
      linarith
  · rcases h3.eq_or_lt with rfl | h3'
    · have e : Circle.exp (θ - π) = Circle.exp π := by
        rw [key, zero_sub, Circle.exp_neg, FalseNear.exp_pi, inv_neg, inv_one]
      have := (FalseNear.angle (Circle.exp π)).unique
        ⟨⟨by linarith [pi_pos], le_rfl⟩, rfl⟩ ⟨⟨by linarith, by linarith⟩, e⟩
      linarith
    · have := (FalseNear.angle (Circle.exp (φ - π))).unique
        ⟨⟨by linarith, by linarith⟩, key⟩ ⟨⟨by linarith, by linarith⟩, rfl⟩
      linarith

/-- The claim `m2`. -/
theorem certificate :
    -- there is exactly one function that halves the angle, for the angle in `[0, 2π)`
    (∃! r : Circle → Circle, HalvesFromZero r) ∧
    ∀ r : Circle → Circle, HalvesFromZero r →
      -- it chooses a square root of each number
      (∀ x, r x ^ 2 = x) ∧
      -- the root of -1 is still `i`, and its product with itself is still wrong
      ((r (-1) : ℂ) = Complex.I ∧ r (-1) * r (-1) = -1 ∧ r ((-1) * (-1)) = 1 ∧ r 1 = 1) ∧
      -- the angle 350: the root has the angle 175, the square has the angle 340 with the root 170,
      -- and 175 + 175 = 350 is the opposite point of 170
      (r (deg 350) = deg 175 ∧ deg 350 ^ 2 = deg 340 ∧ r (deg 340) = deg 170 ∧
        deg 175 * deg 175 = deg 350 ∧ deg 350 = -deg 170) ∧
      (r (deg 350) * r (deg 350) = -r (deg 350 ^ 2) ∧
        r (deg 350) * r (deg 350) ≠ r (deg 350 ^ 2)) := by
  have hp := pi_pos
  constructor
  · choose a ha0 ha1 ha using exists_angle
    refine ⟨fun z => Circle.exp (a z / 2), fun θ h0 h1 => ?_, fun r hr => ?_⟩
    · have := angle_unique (ha0 _) (ha1 _) h0 h1 (ha (Circle.exp θ))
      simp only [this]
    · funext z
      conv_lhs => rw [← ha z]
      exact hr _ (ha0 z) (ha1 z)
  intro r hr
  have hsq : ∀ x, r x ^ 2 = x := by
    intro x
    obtain ⟨θ, h0, h1, rfl⟩ := exists_angle x
    rw [hr θ h0 h1, sq, ← Circle.exp_add, add_halves]
  have hone : r 1 = 1 := by
    have := hr 0 le_rfl (by linarith)
    simpa using this
  have h350 : r (deg 350) = deg 175 := by
    rw [hr.deg (by norm_num) (by norm_num)]; norm_num
  have h340 : r (deg 340) = deg 170 := by
    rw [hr.deg (by norm_num) (by norm_num)]; norm_num
  have hs : deg 350 ^ 2 = deg 340 := by
    rw [sq, deg_mul, ← deg_add_turn 340]; norm_num
  have h175 : deg 175 * deg 175 = deg 350 := by rw [deg_mul]; norm_num
  have hopp : deg 350 = -deg 170 := by rw [← deg_add_half]; norm_num
  have hbad : r (deg 350) * r (deg 350) = -r (deg 350 ^ 2) := by
    rw [h350, h175, hs, h340, hopp]
  refine ⟨hsq, ⟨?_, by rw [← sq, hsq], by rw [neg_mul_neg, one_mul, hone], hone⟩,
    ⟨h350, hs, h340, h175, hopp⟩, hbad, fun h => Circle.neg_ne_self _ (hbad.symm.trans h)⟩
  rw [← FalseNear.exp_pi, hr π hp.le (by linarith), Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

end Arche.Developments.SquareRoots.Claim2
