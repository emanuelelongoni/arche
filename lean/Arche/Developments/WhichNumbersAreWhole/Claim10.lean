import Mathlib

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim10

/-!
Certificate for the claim `m10` of `dev.nt.whole.powers.which-numbers-are-whole`, the calculator
values in the opening. `√` is the real square root.
-/

/-- `φ = (1 + √5)/2`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- `β = (1 + √3)/2`. -/
noncomputable def beta : ℝ := (1 + √3) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [phi]; linear_combination h / 4

theorem beta_sq : beta ^ 2 = beta + 1 / 2 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [beta]; linear_combination h / 4

/-- The claim `m10`. -/
theorem certificate :
    -- the powers of φ
    (122.9918 < phi ^ 10 ∧ phi ^ 10 < 122.9919) ∧
    (15126.99993 < phi ^ 20 ∧ phi ^ 20 < 15126.99994) ∧
    (1860497.9999994 < phi ^ 30 ∧ phi ^ 30 < 1860497.9999995) ∧
    -- the powers of β
    (22.624 < beta ^ 10 ∧ beta ^ 10 < 22.625) ∧
    (511.888 < beta ^ 20 ∧ beta ^ 20 < 511.889) ∧
    (11581.459 < beta ^ 30 ∧ beta ^ 30 < 11581.460) := by
  have lo5 : 2.2360679774997896 < √(5 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi5 : √(5 : ℝ) < 2.2360679774997897 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have lo3 : 1.7320508075 < √(3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi3 : √(3 : ℝ) < 1.7320508076 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  -- each power as x + yφ
  have p4 : phi ^ 4 = 3 * phi + 2 := by linear_combination (phi ^ 2 + phi + 2) * phi_sq
  have p5 : phi ^ 5 = 5 * phi + 3 := by linear_combination phi * p4 + 3 * phi_sq
  have p10 : phi ^ 10 = 55 * phi + 34 := by
    linear_combination (phi ^ 5 + 5 * phi + 3) * p5 + 25 * phi_sq
  have p20 : phi ^ 20 = 6765 * phi + 4181 := by
    linear_combination (phi ^ 10 + 55 * phi + 34) * p10 + 3025 * phi_sq
  have p30 : phi ^ 30 = 832040 * phi + 514229 := by
    linear_combination phi ^ 10 * p20 + (6765 * phi + 4181) * p10 + 372075 * phi_sq
  -- each power as x + yβ
  have b4 : beta ^ 4 = 2 * beta + 3 / 4 := by
    linear_combination (beta ^ 2 + beta + 3 / 2) * beta_sq
  have b5 : beta ^ 5 = 11 / 4 * beta + 1 := by linear_combination beta * b4 + 2 * beta_sq
  have b10 : beta ^ 10 = 209 / 16 * beta + 153 / 32 := by
    linear_combination (beta ^ 5 + 11 / 4 * beta + 1) * b5 + 121 / 16 * beta_sq
  have b20 : beta ^ 20 = 37829 / 128 * beta + 110771 / 1024 := by
    linear_combination (beta ^ 10 + 209 / 16 * beta + 153 / 32) * b10 + 43681 / 256 * beta_sq
  have b30 : beta ^ 30 = 109552575 / 16384 * beta + 80198051 / 32768 := by
    linear_combination beta ^ 10 * b20 + (37829 / 128 * beta + 110771 / 1024) * b10
      + 7906261 / 2048 * beta_sq
  rw [p10, p20, p30, b10, b20, b30, phi, beta]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end Arche.Developments.WhichNumbersAreWhole.Claim10
