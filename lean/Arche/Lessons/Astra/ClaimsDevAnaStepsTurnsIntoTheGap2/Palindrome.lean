import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Palindrome

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n : ℕ}

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def X : M 2 := !![0,1;0,0]
def Y : M 2 := !![0,0;-1,0]

noncomputable section

def firstStep (A B : M n) (h : ℝ) := exp (h • A) * exp (h • B)
def secondStep (A B : M n) (h : ℝ) :=
  exp ((h/2) • B) * exp (h • A) * exp ((h/2) • B)
def thirdStep (A B : M n) (h : ℝ) :=
  exp ((h/3) • A) * exp (h • B) * exp ((2*h/3) • A)
def fourthStep (A B : M n) (h : ℝ) :=
  exp ((h/4) • A) * exp ((h/2) • B) * exp ((h/2) • A) *
    exp ((h/2) • B) * exp ((h/4) • A)

lemma cancel (A : M n) : exp (-A) * exp A = 1 := by
  exact (exp_add_of_commute (Commute.refl A).neg_left).symm.trans (by rw [neg_add_cancel,exp_zero]) 

lemma cancelLeft (A C : M n) : exp (-A) * (exp A * C) = C := by
  rw [← mul_assoc,cancel,one_mul]

lemma shear (N : M 2) (hn : N^2 = 0) (h : ℝ) : exp (h • N) = 1 + h • N := by
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn'
    rw [Finset.mem_range,not_lt] at hn'
    rw [smul_pow,pow_eq_zero_of_le hn' hn,smul_zero,smul_zero]

theorem which_palindromes (A B : M n) (h : ℝ) :
    firstStep X Y (-1) * firstStep X Y 1 ≠ 1 ∧
    secondStep A B (-h) * secondStep A B h = 1 ∧
    thirdStep X Y (-1) * thirdStep X Y 1 ≠ 1 ∧
    fourthStep A B (-h) * fourthStep A B h = 1 ∧
    (firstStep A B (-h) * firstStep A B h = 1 ↔ Commute (exp (h • A)) (exp (h • B))) := by
  have hx : X^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hy : Y^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    simp only [firstStep,shear X hx,shear Y hy] at e
    have := congrArg (fun C : M 2 => C 0 1) e
    norm_num [X,Y,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] at this
  · simp only [secondStep,neg_div,neg_smul,mul_assoc,cancelLeft,cancel]
  · intro e
    simp only [thirdStep,shear X hx,shear Y hy] at e
    have := congrArg (fun C : M 2 => C 0 0) e
    norm_num [X,Y,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] at this
  · simp only [fourthStep,neg_div,neg_smul,mul_assoc,cancelLeft,cancel]
  · simp only [firstStep,neg_smul]
    constructor
    · intro he
      have right (C : M n) : exp C * exp (-C) = 1 := by simpa using cancel (-C)
      have := congrArg (fun C => exp (h • B) * (exp (h • A) * C)) he
      change exp (h • A) * exp (h • B) = exp (h • B) * exp (h • A)
      simpa only [← mul_assoc,mul_one,show exp (h • B) * exp (h • A) * exp (-(h • A)) =
          exp (h • B) by rw [mul_assoc,right,mul_one],right,one_mul] using this
    · intro hc
      rw [hc.eq]
      simp only [mul_assoc,cancelLeft,cancel]

end

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Palindrome
