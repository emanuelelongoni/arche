import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Rate

def rates (c : ℝ) : Set ℝ :=
  (fun z : ℂ => -z.re) '' {z : ℂ | z^2 + 2*c*z + 1 = 0}

lemma least (c : ℝ) (w : ℂ) (sq : w^2 = (c:ℂ)^2 - 1) (pos : 0 ≤ w.re) :
    IsLeast (rates c) (c - w.re) := by
  constructor
  · refine ⟨w-c,?_,by simp⟩
    change (w-(c:ℂ))^2 + 2*c*(w-c) + 1 = 0
    linear_combination sq
  · rintro _ ⟨z,h,rfl⟩
    change z^2 + 2*c*z + 1 = 0 at h
    have e : (z+c)^2 = w^2 := by rw [sq]; linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with d|d <;>
      have t := congrArg Complex.re d <;> simp only [Complex.add_re,Complex.ofReal_re,Complex.neg_re] at t <;>
      linarith

theorem certificate (c : ℝ) (hc : 0 < c) :
    ∃ r : ℝ, IsLeast (rates c) r ∧ (c ≤ 1 → r = c) ∧
      (1 ≤ c → r = 1/(c + Real.sqrt (c^2-1))) ∧ r ≤ 1 ∧ (r = 1 ↔ c = 1) := by
  have above (h : 1 ≤ c) :
      c - Real.sqrt (c^2-1) = 1/(c + Real.sqrt (c^2-1)) := by
    apply (eq_div_iff (by positivity : c + Real.sqrt (c^2-1) ≠ 0)).mpr
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2-1 by nlinarith)]
  rcases le_or_gt c 1 with h|h
  · have sq : ((Real.sqrt (1-c^2) : ℂ) * Complex.I)^2 = (c:ℂ)^2-1 := by
      rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith)]
      push_cast
      ring
    have l := least c _ sq (by simp)
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero] at l
    exact ⟨c,l,fun _ => rfl,fun ge => by simp [le_antisymm h ge],h,Iff.rfl⟩
  · have sq : (Real.sqrt (c^2-1) : ℂ)^2 = (c:ℂ)^2-1 := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith)]
      push_cast
      rfl
    have l := least c _ sq (by simp)
    rw [Complex.ofReal_re,above h.le] at l
    have small : 1/(c + Real.sqrt (c^2-1)) < 1 := by
      apply (div_lt_iff₀ (by positivity : 0 < c + Real.sqrt (c^2-1))).mpr
      linarith [Real.sqrt_nonneg (c^2-1)]
    exact ⟨_,l,fun le => (h.not_ge le).elim,fun _ => rfl,small.le,
      iff_of_false small.ne h.ne'⟩

end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Rate
