import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Tickets

theorem tickets :
    ((Nat.choose 30 4 : ℝ) / Nat.choose 100 4 = 27405 / 3921225 ∧
      (Nat.choose 30 4 : ℝ) / Nat.choose 100 4 < 0.007) ∧
    ((Nat.choose 100 4 : ℝ) / Nat.choose 40 4 = 3921225 / 91390 ∧
      42.9 < (Nat.choose 100 4 : ℝ) / Nat.choose 40 4 ∧
      (Nat.choose 100 4 : ℝ) / Nat.choose 40 4 < 43) := by
  have a : Nat.choose 30 4 = 27405 := by rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  have b : Nat.choose 100 4 = 3921225 := by rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  have c : Nat.choose 40 4 = 91390 := by rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num [Nat.factorial]
  norm_num [a,b,c]

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Tickets
