import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Support

lemma reflected : (gaussianReal 11 1).real (Icc 4 10) ≤ 1 / 2 := by
  let P := gaussianReal 11 1
  have inv : P.map (fun x => 22 - x) = P := by
    unfold P
    rw [gaussianReal_map_const_sub]
    norm_num
  have same : P.real (Icc 4 10) = P.real (Icc 12 18) := by
    have eq : (fun x : ℝ => 22 - x) ⁻¹' Icc 4 10 = Icc 12 18 := by
      ext x
      simp only [mem_preimage,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    unfold Measure.real
    conv_lhs => rw [← inv, Measure.map_apply (by fun_prop) measurableSet_Icc,eq]
  have hd : Disjoint (Icc (4:ℝ) 10) (Icc 12 18) :=
    Set.disjoint_left.mpr fun x hx hy => by linarith [hx.2,hy.1]
  have le := measureReal_mono (μ := P) (subset_univ (Icc 4 10 ∪ Icc 12 18))
  rw [measureReal_union hd measurableSet_Icc, probReal_univ, ← same] at le
  change P.real (Icc 4 10) ≤ 1/2
  linarith

theorem witness (c : ℝ) (hc : 0 < c) :
    ∃ (y : Fin 6 → ℝ) (s : ℝ), 0 < s ∧ (∑ i, y i) / 6 = 7 ∧
      s^2 = (∑ i, (y i - 7)^2) / 5 ∧
      7 - c*s / Real.sqrt 6 = 4 ∧ 7 + c*s / Real.sqrt 6 = 10 ∧
      0 < ∏ i, gaussianPDFReal 11 1 (y i) ∧
      ∀ U : Set (Fin 6 → ℝ), IsOpen U → y ∈ U →
        0 < Measure.pi (fun _ : Fin 6 => gaussianReal 11 1) U := by
  let s := 3 * Real.sqrt 6 / c
  let d := s * Real.sqrt (5/2)
  let y : Fin 6 → ℝ := ![7+d,7-d,7,7,7,7]
  have hw : c*s / Real.sqrt 6 = 3 := by unfold s; field_simp
  refine ⟨y,s,by unfold s; positivity,?_,?_,by rw [hw]; norm_num,by rw [hw]; norm_num,?_,?_⟩
  · simp [y,Fin.sum_univ_succ]
    ring
  · have hd : d^2 = s^2 * (5/2) := by
      unfold d
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    simp [y,Fin.sum_univ_succ]
    nlinarith
  · exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ one_ne_zero
  · intro U hU hy
    have : Measure.IsOpenPosMeasure (gaussianReal 11 1) := by
      constructor
      intro A hA hn hz
      exact hA.measure_ne_zero volume hn (gaussianReal_absolutelyContinuous' 11 one_ne_zero hz)
    exact hU.measure_pos _ ⟨y,hy⟩

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Support
