import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Rotation
open MeasureTheory Set Real
noncomputable section

def rotate (t : ℝ) (z : ℂ) := Complex.exp (2*π*Complex.I*t) * z

theorem certificate : rotate (23/24) = rotate (-1/24) := by
  funext z
  unfold rotate
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*(23/24) =
      2*π*Complex.I*(-1/24) + 2*π*Complex.I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Rotation
