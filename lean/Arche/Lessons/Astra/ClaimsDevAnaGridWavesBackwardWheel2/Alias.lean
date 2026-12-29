import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Alias
open Complex Real
noncomputable section

def wave (j : ℤ) (x : ℝ) := Complex.exp ((j : ℂ) * ↑x * I)

def same (a b : ℤ) := ∀ l : ℕ, l < 11 → wave a (2*π*l/11) = wave b (2*π*l/11)

lemma criterion (a b : ℤ) : same a b ↔ ∃ z : ℤ, a = b + 11*z := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 1 (by decide))
    push_cast at hz
    have e : (a:ℂ) = b + 11*z := by
      apply mul_right_cancel₀ (show (2:ℂ)*π*I ≠ 0 by exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
      linear_combination 11 * hz
    exact ⟨z, by exact_mod_cast e⟩
  · rintro ⟨z,rfl⟩ l _
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨z*l, ?_⟩
    push_cast
    ring

def slow (a b : ℤ) := -5 ≤ b ∧ b ≤ 5 ∧ same a b

theorem slow_ones :
    (∀ b, slow 8 b ↔ b = -3) ∧ (∀ b, slow 12 b ↔ b = 1) ∧
    (∀ b, slow (-6) b ↔ b = 5) ∧ (∀ b, slow 22 b ↔ b = 0) := by
  simp only [slow, criterion]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro b
    constructor
    · rintro ⟨_,_,z,h⟩
      omega
    · rintro rfl
      refine ⟨by decide,by decide,?_⟩
      first | exact ⟨1,rfl⟩ | exact ⟨-1,rfl⟩ | exact ⟨2,rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel2.Alias
