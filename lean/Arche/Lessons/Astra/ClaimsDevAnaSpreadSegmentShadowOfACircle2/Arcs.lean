import Mathlib
open Real MeasureTheory Set
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Arcs

noncomputable def share (x y : ℝ) : ℝ :=
  volume.real {t : ℝ | |t| ≤ π ∧ x ≤ cos t ∧ cos t ≤ y} / (2 * π)

lemma arcs (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    share (cos b) (cos a) = (b-a)/π := by
  have e : {t : ℝ | |t| ≤ π ∧ cos b ≤ cos t ∧ cos t ≤ cos a} =
      Icc (-b) (-a) ∪ Icc a b := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Icc]
    have A : a ∈ Icc 0 π := ⟨ha,hab.trans hb⟩
    have B : b ∈ Icc 0 π := ⟨ha.trans hab,hb⟩
    by_cases ht : |t| ≤ π
    · have T : |t| ∈ Icc 0 π := ⟨abs_nonneg _, ht⟩
      rw [← Real.cos_abs t, strictAntiOn_cos.le_iff_ge B T, strictAntiOn_cos.le_iff_ge T A]
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        grind
      · rw [abs_of_nonpos h]
        grind
    · rw [abs_le] at ht ⊢
      grind
  have z : volume (Icc (-b) (-a) ∩ Icc a b) = 0 := by
    apply measure_mono_null _ (measure_singleton (0 : ℝ))
    rintro t ⟨⟨_,h₁⟩,h₂,_⟩
    exact mem_singleton_iff.mpr (by linarith)
  have m := measureReal_union_add_inter (μ := volume) (s := Icc (-b) (-a))
    (t := Icc a b) measurableSet_Icc
  rw [show volume.real (Icc (-b) (-a) ∩ Icc a b) = 0 by simp [Measure.real,z],
    add_zero, volume_real_Icc_of_le (neg_le_neg hab), volume_real_Icc_of_le hab] at m
  unfold share
  rw [e,m]
  ring

theorem shares :
    share (1/2) 1 = 1/3 ∧ share 0 (√2/2) = 1/4 ∧ share (-(√2/2)) (√2/2) = 1/2 := by
  have hp := pi_pos
  have u := arcs 0 (π/3) le_rfl (by positivity) (by linarith)
  have v := arcs (π/4) (π/2) (by positivity) (by linarith) (by linarith)
  have w := arcs (π/4) (π-π/4) (by positivity) (by linarith) (by linarith)
  rw [cos_pi_div_three, cos_zero] at u
  rw [cos_pi_div_two, cos_pi_div_four] at v
  rw [cos_pi_sub, cos_pi_div_four] at w
  rw [u,v,w]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Arcs
