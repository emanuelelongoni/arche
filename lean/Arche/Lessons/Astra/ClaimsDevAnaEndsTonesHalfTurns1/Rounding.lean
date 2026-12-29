import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Rounding
open Real

/-- Reduce the two strict inequalities for a frequency ratio to comparisons
of squared rational endpoints against the numerator and denominator. -/
private lemma ratio {x a q : ℝ} (ha : 0 < a) (hq : 0 < q + 0.0005)
    (lo : (q - 0.0005)^2 * a < x) (hi : x < (q + 0.0005)^2 * a) :
    |√(x/a) - q| < 0.0005 := by
  have l : q - 0.0005 < √(x/a) := lt_sqrt_of_sq_lt ((lt_div_iff₀ ha).mpr lo)
  have u : √(x/a) < q + 0.0005 := (sqrt_lt' hq).mpr ((div_lt_iff₀ ha).mpr hi)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem rounding {a b c d : ℝ}
    (ha : 5.034617 < a ∧ a < 5.034619)
    (hb : 20.518650 < b ∧ b < 20.518652)
    (hc : 46.346248 < c ∧ c < 46.346250)
    (hd : 82.508964 < d ∧ d < 82.508966) :
    |a - 5.035| < 0.0005 ∧ |b - 20.519| < 0.0005 ∧
    |c - 46.346| < 0.0005 ∧ |d - 82.509| < 0.0005 ∧
    |√(a/a) - 1| < 0.0005 ∧ |√(b/a) - 2.019| < 0.0005 ∧
    |√(c/a) - 3.034| < 0.0005 ∧ |√(d/a) - 4.048| < 0.0005 := by
  have p : 0 < a := by linarith [ha.1]
  obtain ⟨a₁,a₂⟩ := ha
  obtain ⟨b₁,b₂⟩ := hb
  obtain ⟨c₁,c₂⟩ := hc
  obtain ⟨d₁,d₂⟩ := hd
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · norm_num [div_self p.ne']
  all_goals exact ratio p (by norm_num) (by linarith) (by linarith)

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Rounding
