import Mathlib
open Real

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Aliases

def same (t : ℝ) := ∀ n : ℤ, cos (2 * π * t * n) = cos (2 * π * 0.3 * n)

lemma classify (t : ℝ) : same t ↔ ∃ m : ℤ, t = m + 0.3 ∨ t = m - 0.3 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.mp (h 1).symm
    rw [Int.cast_one, mul_one, mul_one] at hm
    refine ⟨m, ?_⟩
    rcases hm with hm|hm
    · left
      apply mul_left_cancel₀ pi_ne_zero
      linear_combination hm / 2
    · right
      apply mul_left_cancel₀ pi_ne_zero
      linear_combination hm / 2
  · rintro ⟨m,hm⟩ n
    symm
    apply Real.cos_eq_cos_iff.mpr
    refine ⟨m*n, ?_⟩
    rcases hm with rfl|rfl
    · left; push_cast; ring
    · right; push_cast; ring

lemma values :
    -0.815 < cos (2*π*0.6) ∧ cos (2*π*0.6) < -0.805 ∧
    -0.315 < cos (2*π*0.3) ∧ cos (2*π*0.3) < -0.305 := by
  have a : cos (2*π*0.6) = -(1+√5)/4 := by
    rw [show 2*π*0.6 = π/5 + π by ring, cos_add_pi, cos_pi_div_five]
    ring
  have b : cos (2*π*0.3) = (1-√5)/4 := by
    rw [show 2*π*0.3 = π - 2*(π/5) by ring, cos_pi_sub, cos_two_mul, cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have l : 2.22 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : √5 < 2.26 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  rw [a,b]
  constructor
  · linarith
  refine ⟨by linarith, by linarith,by linarith⟩

theorem same_values :
    same 0.7 ∧ same 1.3 ∧ ¬ same 0.6 ∧
    ¬ (∀ n : ℤ, sin (2*π*0.3*n) = cos (2*π*0.3*n)) ∧ same 2.7 := by
  refine ⟨(classify _).mpr ⟨1,Or.inr (by norm_num)⟩,
    (classify _).mpr ⟨1,Or.inl (by norm_num)⟩, ?_, ?_,
    (classify _).mpr ⟨3,Or.inr (by norm_num)⟩⟩
  · intro h
    have e := h 1
    rw [Int.cast_one,mul_one,mul_one] at e
    linarith [values.2.1,values.2.2.1]
  · intro h
    simpa using h 0

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Aliases
