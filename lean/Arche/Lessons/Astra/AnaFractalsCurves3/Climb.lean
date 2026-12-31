import Arche.Lessons.Astra.AnaFractalsCurves2.Roof

namespace Arche.Lessons.Astra.AnaFractalsCurves3.Climb
noncomputable section

open Finset
open Arche.Lessons.Derivatives.Nowhere (T)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Walk
  (H D to_mean travel even odd strides)
open Arche.Lessons.Astra.AnaFractalsCurves2.Roof (travel_formula travel_lower)

/-- Vertical travel on the mesh with 2^(2q) equal edges. T is the series
∑ s(2^k x)/2^k with s(x) = |x − round x|. -/
def climb (q : ℕ) :=
  ∑ i ∈ range (2^(2*q)), |T (((i:ℝ)+1)/2^(2*q)) - T ((i:ℝ)/2^(2*q))|

lemma mesh (q : ℕ) : climb q = H q := by
  simp only [climb, H, pow_mul, show (2:ℕ)^2 = 4 by norm_num,
    show (2:ℝ)^2 = 4 by norm_num]

/-- Divide the two one-step recurrences for the sum over all sign choices
by their respective sample sizes. The odd step gives no further increase. -/
lemma two_steps (q : ℕ) : H (q+1) = H q + D q := by
  rw [to_mean, to_mean]
  change travel (2*(q+1)) / (2:ℝ)^(2*(q+1)) = travel (2*q) / (2:ℝ)^(2*q) + D q
  rw [show 2*(q+1) = 2*q+1+1 by omega, odd, even, pow_succ, pow_succ,
    pow_mul, show (2:ℝ)^2 = 4 by norm_num, D]
  ring

lemma returns (q : ℕ) :
    H q = ∑ j ∈ range q, ((2*j).choose j:ℝ) * (1 / 4^j) := by
  induction q with
  | zero => simp [travel_formula]
  | succ q ih =>
    rw [two_steps, ih, sum_range_succ, D, Nat.centralBinom, mul_one_div]

/-- Both identities and the bound hold also at the empty sum q = 0. -/
theorem certificate :
    (∀ q : ℕ, climb q = (∑ j ∈ range q, ((2*j).choose j:ℝ) * (1 / 4^j)) ∧
      climb q = 2*(q:ℝ) / 4^q * ((2*q).choose q:ℝ) ∧ Real.sqrt q ≤ climb q) ∧
    climb 1 = 1 ∧ climb 2 = 3/2 ∧ climb 3 = 15/8 := by
  simp only [mesh]
  exact ⟨fun q => ⟨returns q, travel_formula q, travel_lower q⟩,
    strides.1, strides.2.1, strides.2.2.1⟩

end
end Arche.Lessons.Astra.AnaFractalsCurves3.Climb
