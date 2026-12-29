import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Errors

theorem which_operations :
    (∀ a b d e : ℝ, a > b → b > 0 → |d| ≤ 1/1000 → |e| ≤ 1/1000 →
      let x := a*(1+d)
      let y := b*(1+e)
      |x*y-a*b| ≤ a*b/100 ∧ |x+y-(a+b)| ≤ (a+b)/1000 ∧
        |x/y-a/b| ≤ (a/b)/100) ∧
    (∃ a b d e : ℝ, a > b ∧ b > 0 ∧ |d| ≤ 1/1000 ∧ |e| ≤ 1/1000 ∧
      |(a*(1+d)-b*(1+e))-(a-b)| = a-b ∧ (a-b)/100 < a-b) := by
  constructor
  · intro a b d e hab hb hd he
    dsimp
    have ha := hb.trans hab
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    obtain ⟨kl,ku⟩ := abs_le.mp he
    have ha' : 0 < 1+d := by linarith
    have hb' : 0 < 1+e := by linarith
    refine ⟨?_,?_,?_⟩
    · rw [show a*(1+d)*(b*(1+e))-a*b = a*b*((1+d)*(1+e)-1) by ring,
        abs_mul, abs_of_pos (mul_pos ha hb),div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (mul_pos ha hb).le
      have lo := mul_le_mul (show (0.999:ℝ) ≤ 1+d by linarith)
        (show (0.999:ℝ) ≤ 1+e by linarith) (by norm_num) ha'.le
      have hi := mul_le_mul (show 1+d ≤ (1.001:ℝ) by linarith)
        (show 1+e ≤ (1.001:ℝ) by linarith) hb'.le (by norm_num)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [show a*(1+d)+b*(1+e)-(a+b) = a*d+b*e by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
      linarith [mul_le_mul_of_nonneg_left hd ha.le,mul_le_mul_of_nonneg_left he hb.le]
    · rw [show a*(1+d)/(b*(1+e))-a/b = a/b*((d-e)/(1+e)) by field_simp; ring,
        abs_mul, abs_of_pos (div_pos ha hb), abs_div, abs_of_pos hb']
      apply (mul_le_mul_of_nonneg_left _ (div_pos ha hb).le).trans (le_of_eq
        (show a/b*(1/100) = a/b/100 by ring))
      apply (div_le_iff₀ hb').mpr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨1.001,1,0,0.001,by norm_num⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Errors
