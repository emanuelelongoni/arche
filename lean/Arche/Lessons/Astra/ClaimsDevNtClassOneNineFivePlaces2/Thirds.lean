import Mathlib

open Complex Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Thirds

noncomputable section

def δ : ℂ := I * (Real.sqrt 19 : ℝ)

def integers19 : Set ℂ :=
  {z | ∃ a b : ℤ, (a : ℂ) + (b : ℂ)*((1+δ)/2) = z}

def z (k : Fin 4) : ℂ := ![1/3, δ/3, (1+δ)/3, (1-δ)/3] k

def target : Fin 4 → Fin 4 := ![1,0,3,2]

def sign : Fin 4 → ℂ := ![1,-1,-1,1]

def shift : Fin 4 → ℤ := ![0,-6,-6,6]

private theorem sq_delta : δ^2 = (-19 : ℂ) := by
  unfold δ
  rw [mul_pow, pow_two I, I_mul_I, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem couples_of_nineteen :
    (∀ k : Fin 4, δ * z k = sign k * z (target k) + (shift k : ℂ)) ∧
    (∀ k : Fin 4, (shift k : ℂ) ∈ integers19) := by
  constructor
  · intro k
    fin_cases k <;> norm_num [z, target, sign, shift]
    · ring
    · linear_combination sq_delta / 3
    · linear_combination sq_delta / 3
    · linear_combination -sq_delta / 3
  · intro k
    exact ⟨shift k, 0, by simp⟩

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Thirds
