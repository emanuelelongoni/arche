import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Table

/- Rational endpoint comparisons only. These do not identify the distribution
of a Gaussian quotient or establish the underlying analytic inequalities. -/

def poly (n : ℕ) (u : ℕ → ℚ) (z : ℚ) : ℚ :=
  (List.range (n+1)).foldr (fun j acc => u j + z * acc) 0

def evenMassSq (k : ℕ) (c : ℚ) : ℚ :=
  let m := k / 2 - 1
  let z := c^2 / (k + c^2)
  let p := poly m (fun j => (Nat.choose m j : ℚ) / (2*j+1 : ℚ))
  z * (p (-z) / p (-1))^2

def piLo : ℚ := 31415926/10000000
def piHi : ℚ := 31415927/10000000

def oddMass (k : ℕ) (c : ℚ) (lower : Bool) : ℚ :=
  let lo : ℚ := if k = 1 then 1 else 17320508/10000000
  let hi : ℚ := if k = 1 then 1 else 17320509/10000000
  let r := (if lower then hi else lo) / c
  let correction := if k = 1 then 0 else c * (if lower then lo else hi) / (k+c^2)
  let angle := r * poly (if lower then 10 else 11) (fun j => 1/(2*j+1 : ℚ)) (-r^2)
  1 - 2 * (angle - correction) / (if lower then piLo else piHi)

def normalMass (c : ℚ) (lower : Bool) : ℚ :=
  let factor : ℚ := if lower then 797884/1000000 else 797885/1000000
  factor * c * poly (if lower then 15 else 14)
    (fun j => 1 / ((j.factorial : ℚ) * (2*j+1 : ℚ))) (-c^2/2)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem even_endpoints :
    evenMassSq 2 4.295 < (19/20)^2 ∧ (19/20)^2 < evenMassSq 2 4.305 ∧
    evenMassSq 4 2.775 < (19/20)^2 ∧ (19/20)^2 < evenMassSq 4 2.785 ∧
    evenMassSq 10 2.225 < (19/20)^2 ∧ (19/20)^2 < evenMassSq 10 2.235 ∧
    evenMassSq 30 2.035 < (19/20)^2 ∧ (19/20)^2 < evenMassSq 30 2.045 := by
  decide +kernel

theorem odd_endpoints :
    oddMass 1 12.705 false < 19/20 ∧ 19/20 < oddMass 1 12.715 true ∧
    oddMass 3 3.175 false < 19/20 ∧ 19/20 < oddMass 3 3.185 true := by
  decide +kernel

theorem normal_endpoints :
    normalMass 1.955 false < 19/20 ∧ 19/20 < normalMass 1.965 true := by
  decide +kernel


open Real

theorem constants :
    (piLo : ℝ) < π ∧ π < (piHi : ℝ) ∧
    1.7320508 < √3 ∧ √3 < 1.7320509 ∧
    0.797884 < √(2/π) ∧ √(2/π) < 0.797885 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [piLo]
    linarith [pi_gt_d20]
  · norm_num [piHi]
    linarith [pi_lt_d20]
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ pi_pos]
    linarith [pi_lt_d20]
  · rw [Real.sqrt_lt (by positivity) (by norm_num), div_lt_iff₀ pi_pos]
    linarith [pi_gt_d20]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Table
