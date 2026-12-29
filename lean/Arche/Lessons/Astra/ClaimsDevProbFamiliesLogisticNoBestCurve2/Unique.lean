import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Shared

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Unique

open Real Shared

/-- At the midpoint the strict gain comes from the square of the difference
of the two half-exponentials. -/
private lemma strict_gain {a b : ℝ} (hab : a ≠ b) :
    -log (1 + exp (-a)) + -log (1 + exp (-b)) <
      2 * -log (1 + exp (-(1 / 2 * (a + b)))) := by
  let x := exp (-a / 2)
  let y := exp (-b / 2)
  have diff : x ≠ y := by
    intro h
    have := Real.exp_injective h
    exact hab (by linarith)
  have gap : (1 + x * y) * (1 + x * y) < (1 + x * x) * (1 + y * y) := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
  have ha : exp (-a) = x * x := by unfold x; rw [← exp_add]; congr 1; ring
  have hb : exp (-b) = y * y := by unfold y; rw [← exp_add]; congr 1; ring
  have hm : exp (-(1 / 2 * (a + b))) = x * y := by unfold x y; rw [← exp_add]; congr 1; ring
  have px : 0 < x := Real.exp_pos _
  have py : 0 < y := Real.exp_pos _
  have lt := log_lt_log (by positivity) gap
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at lt
  rw [ha, hb, hm]
  linarith

theorem unique {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ)) {v w : ι → ℝ}
    (hv : v ∈ S) (hw : w ∈ S) (h : ∀ u ∈ S, score u ≤ score v)
    (k : ∀ u ∈ S, score u ≤ score w) : v = w := by
  let m := (1 / 2 : ℝ) • (v + w)
  have hm : m ∈ S := S.smul_mem _ (S.add_mem hv hw)
  funext j
  by_contra hj
  have gain : score v + score w < 2 * score m := by
    unfold score
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [m, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, strict_gain hj⟩
    by_cases hi : v i = w i
    · rw [hi, show (1 / 2 : ℝ) * (w i + w i) = w i by ring, two_mul]
    · exact (strict_gain hi).le
  linarith [h m hm, k m hm]

end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Unique
