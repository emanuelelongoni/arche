import Mathlib
namespace Arche.Lessons.Astra.ClaimsEntropy1.Union
open MeasureTheory Set Real Filter Topology
noncomputable section

def h (x : ℝ) := binEntropy x / log 2

lemma threshold (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    h (1-(1-p)^2) > h p ↔ p < (3 - √5)/2 := by
  let q := 1-(1-p)^2
  have hq : p < q := by unfold q; nlinarith
  have hq' : q < 1 := by unfold q; nlinarith [sq_pos_of_pos (sub_pos.mpr hp')]
  have d : p < (3 - √5)/2 ↔ q < 1-p := by
    have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have b := Real.sqrt_nonneg 5
    unfold q
    constructor
    · intro e
      nlinarith [mul_pos (show 0 < 3-2*p-√5 by linarith) (show 0 < 3-2*p+√5 by linarith)]
    · intro e
      by_contra! f
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 3-2*p-√5 ≤ 0 by linarith)
        (show 0 ≤ 3-2*p+√5 by linarith)]
  change h p < h q ↔ _
  rw [d,h,h,div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))]
  by_cases a : q ≤ 2⁻¹
  · exact iff_of_true (binEntropy_strictMonoOn ⟨hp.le,hq.le.trans a⟩ ⟨hp.le.trans hq.le,a⟩ hq)
      (by linarith)
  by_cases b : p ≤ 2⁻¹
  · rw [← binEntropy_one_sub q, binEntropy_strictMonoOn.lt_iff_lt
      ⟨hp.le,b⟩ ⟨by linarith, by linarith⟩]
    constructor <;> intro <;> linarith
  · exact iff_of_false (not_lt.mpr (binEntropy_strictAntiOn
      ⟨by linarith,hp'.le⟩ ⟨by linarith,hq'.le⟩ hq).le) (by linarith)

theorem certificate (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (h (1-(1-p)^2) > h p ↔ p < (3 - √5)/2) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : Set Ω), MeasurableSet B → ProbabilityTheory.IndepSet A B μ →
      μ.real A = p → μ.real B = p →
      μ.real (A ∪ B) = 1-(1-p)^2 ∧
      (h (μ.real (A ∪ B)) > h p ↔ p < (3 - √5)/2) := by
  refine ⟨threshold p hp hp', ?_⟩
  intro Ω _ μ _ A B hb ind ha he
  have inter : μ.real (A ∩ B) = μ.real A * μ.real B := by
    simp only [measureReal_def, ind.measure_inter_eq_mul, ENNReal.toReal_mul]
  have e : μ.real (A ∪ B) = 1-(1-p)^2 := by
    have r := measureReal_union_add_inter (μ := μ) (s := A) hb
    rw [inter,ha,he] at r
    linarith
  exact ⟨e, by rw [e]; exact threshold p hp hp'⟩

end
end Arche.Lessons.Astra.ClaimsEntropy1.Union
