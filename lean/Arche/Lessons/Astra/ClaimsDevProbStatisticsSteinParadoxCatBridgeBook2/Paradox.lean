import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Bound
import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Tilt
import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Coordinate

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Paradox
open Shared MeasureTheory ProbabilityTheory Arche.Lessons.Statistics.SteinParadox

lemma identity (t : ℝ) : t * H t = 1 - U t := by
  have miss : ∀ᵐ x ∂μ t, x ≠ 0 := by
    simpa using (measure_eq_zero_iff_ae_notMem.mp (zero_null one_pos (by decide : 1 ≤ 3) (axis t)))
  have eq : (∫ x, ∑ i, (x i - axis t i) * h x i ∂μ t) =
      ∫ x, 1 - t * h x 0 ∂μ t := by
    refine integral_congr_ae (miss.mono fun x hx => ?_)
    have hn := mt nsq_eq_zero.mp hx
    simp only [sub_mul,Finset.sum_sub_distrib]
    have e : ∑ i, x i * h x i = 1 := by
      simp only [h, ← mul_div_assoc, ← sq, ← Finset.sum_div]
      exact div_self hn
    rw [e]
    simp [Fin.sum_univ_succ,axis]
  have hi := (h_memLp one_pos (by decide : 3 ≤ 3) (axis t) 0).integrable (by norm_num)
  rw [integral_sub (integrable_const _) (hi.const_mul t), integral_const_mul, integral_const,
    probReal_univ, one_smul] at eq
  have e : (∫ x, ∑ i, (x i - axis t i) * h x i ∂μ t) = U t := by
    have m := (mixedSum one_pos (by decide : 3 ≤ 3) (axis t)).2
    norm_num at m
    simpa [U,μ] using m
  rw [e] at eq
  unfold H
  linarith

lemma small : U 3 < 0.18 := by
  apply Bound.bound U
  · have z := identity 0
    linarith
  · exact fun t => positive one_pos (by decide) (axis t)
  · intro t s ht
    rw [← identity t]
    convert mul_le_mul_of_nonneg_left (Tilt.tilt t s) ht.le using 1
    ring

lemma translated (θ p : V) :
    (∫ x, ∑ i, (p i + delta 1 (x - p) i - θ i)^2 ∂law θ 1) < 3 := by
  have mp : MeasurePreserving (fun x : V => x - p) (law θ 1) (law (θ-p) 1) :=
    measurePreserving_pi (fun i => normal (θ i) 1) (fun i => normal ((θ-p) i) 1)
      (f := fun i x => x - p i) (fun i => ⟨by fun_prop, gaussianReal_map_sub_const _⟩)
  have me : MeasurableEmbedding (fun x : V => x - p) :=
    (Homeomorph.subRight p).isClosedEmbedding.measurableEmbedding
  have eq := mp.integral_comp me (fun y => ∑ i, (delta 1 y i - (θ-p) i)^2)
  obtain ⟨_,_,_,_,e,hlt,_⟩ := steinParadox (by decide) one_pos (θ-p)
  have h1 := eq.trans_lt (e.trans_lt hlt)
  norm_num at h1
  convert h1 using 1
  apply integral_congr_ae
  filter_upwards with x
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem certificate :
    ((∫ x, (x 0 - 3)^2 ∂μ 3) < ∫ x, (delta 1 x 0 - 3)^2 ∂μ 3) ∧
    (∀ θ : V, (∫ x, ∑ i, (delta 1 x i - θ i)^2 ∂law θ 1) < 3) ∧
    (∃ x θ : V, nsq (x-θ) < nsq (delta 1 x-θ)) ∧
    (∀ θ p : V, (∫ x, ∑ i, (p i + delta 1 (x - p) i - θ i)^2 ∂law θ 1) < 3) := by
  refine ⟨Coordinate.worse small (identity 3), fun θ => ?_, ?_, translated⟩
  · obtain ⟨_,_,_,_,e,hlt,_⟩ := steinParadox (by decide) one_pos θ
    simpa using e.trans_lt hlt
  · refine ⟨axis 1, axis 1, ?_⟩
    have hne : axis 1 ≠ 0 := fun h => by have := congrFun h 0; simp [axis] at this
    rw [sub_self]
    norm_num [delta,hne,nsq,Fin.sum_univ_succ,axis]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Paradox
