import Arche.Lessons.Astra.AnaLengthAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaLengthAnalysis1.Vitali
open MeasureTheory Set Metric Shared
open scoped ENNReal Pointwise
noncomputable section

private def rel : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨q,h⟩
      exact ⟨-q, by push_cast; linarith⟩
    · rintro x y z ⟨q,h⟩ ⟨r,k⟩
      exact ⟨q+r, by push_cast; linarith⟩

private def pick (x : ℝ) := (Quotient.mk rel x).out

private lemma translate (x : ℝ) : ∃ q : ℚ, x - pick x = q :=
  Quotient.exact (Quotient.out_eq (Quotient.mk rel x)).symm

private lemma inner {A : Set ℝ} (h : volume.toOuterMeasure.IsCaratheodory A) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ volume (A \ B) = 0 := by
  let μ := (volume : Measure ℝ).toOuterMeasure
  have reg := regularity μ (fun s hs => fun T => (measure_inter_add_sdiff T hs).symm)
    (fun n => closedBall 0 (n : ℝ)) (fun _ => measurableSet_closedBall)
    (fun _ => (isCompact_closedBall _ _).measure_lt_top.ne)
    (iUnion_closedBall_nat _)
    (fun S hf _ he => S.exists_isOpen_lt_add (μ := volume) hf he.ne') A
  exact innerHull μ (reg.2.1.mp h)

/-- A rational translate cannot contain a positive measurable subset. -/
private lemma null {B : Set ℝ} (mb : MeasurableSet B) (q : ℚ)
    (sub : ∀ x ∈ B, x - pick x = q) : volume B = 0 := by
  by_contra hn
  obtain ⟨ε,he,near⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume B mb (pos_iff_ne_zero.mpr hn))
  obtain ⟨r,hr,lt⟩ := exists_rat_btwn he
  have h : (r : ℝ) ∈ ball (0 : ℝ) ε := by
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
  obtain ⟨x,hx,y,hy,eq⟩ := near h
  have same : Quotient.mk rel x = Quotient.mk rel y := Quotient.sound ⟨r,eq⟩
  have e : pick x = pick y := congrArg Quotient.out same
  linarith [sub x hx,sub y hy]

theorem inside {A : Set ℝ} (h : 0 < volume A) :
    ∃ W ⊆ A, ¬ volume.toOuterMeasure.IsCaratheodory W := by
  let D (q : ℚ) := {x ∈ A | x - pick x = q}
  by_contra! all
  have zero (q : ℚ) : volume (D q) = 0 := by
    obtain ⟨B,mb,sub,z⟩ := inner (all (D q) fun _ hx => hx.1)
    have b := null mb q (fun _ hx => (sub hx).2)
    rw [← measure_inter_add_sdiff (D q) mb,inter_eq_self_of_subset_right sub,b,z,add_zero]
  have cover : A ⊆ ⋃ q, D q := by
    intro x hx
    obtain ⟨q,eq⟩ := translate x
    exact mem_iUnion.mpr ⟨q,hx,eq⟩
  exact h.ne' (measure_mono_null cover (measure_iUnion_null zero))
end
end Arche.Lessons.Astra.AnaLengthAnalysis1.Vitali
