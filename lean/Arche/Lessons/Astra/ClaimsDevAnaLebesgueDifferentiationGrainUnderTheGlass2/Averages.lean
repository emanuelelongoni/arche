import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Averages
open MeasureTheory Set Metric Complex Filter Topology

lemma split_half {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Set X) (hu : MeasurableSet U) (hf : volume U ≠ ⊤)
    (l : X → ℝ) (hl : Continuous l) (hn : volume {x | l x = 0} = 0)
    (e : X ≃ₗᵢ[ℝ] X) (he : ∀ x, e x ∈ U ↔ x ∈ U) (ho : ∀ x, l (e x) = -l x) :
    volume.real (U ∩ {x | 0 ≤ l x}) = volume.real U / 2 := by
  let A := U ∩ {x | 0 ≤ l x}
  let B := U ∩ {x | l x ≤ 0}
  have eq : e ⁻¹' A = B := by ext x; simp [A,B,he,ho]
  have hA : MeasurableSet A := hu.inter (isClosed_le continuous_const hl).measurableSet
  have hB : MeasurableSet B := hu.inter (isClosed_le hl continuous_const).measurableSet
  have same : volume.real B = volume.real A := by
    rw [← eq, Measure.real, e.measurePreserving.measure_preimage hA.nullMeasurableSet]; rfl
  have union : A ∪ B = U := by ext x; simp [A,B]; grind
  have inter : volume (A ∩ B) = 0 :=
    measure_mono_null (fun x h => le_antisymm h.2.2 h.1.2) hn
  have sum := measureReal_union_add_inter (μ := volume) (s := A) hB
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf)
  rw [union, same, show volume.real (A ∩ B) = 0 by simp [Measure.real,inter]] at sum
  change volume.real A = _
  linarith

lemma quarter (r : ℝ) :
    volume.real (ball (0:ℂ) r ∩ {z | 0 ≤ z.re ∧ 0 ≤ z.im}) =
      volume.real (ball (0:ℂ) r) / 4 := by
  have re0 : volume {z : ℂ | z.re = 0} = 0 := by
    apply measure_mono_null (t := measurableEquivRealProd ⁻¹' ({0} ×ˢ (univ : Set ℝ))) (fun z hz => ⟨hz,mem_univ _⟩)
    rw [volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod]; simp
  have im0 : volume {z : ℂ | z.im = 0} = 0 := by
    apply measure_mono_null (t := measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {0})) (fun z hz => ⟨mem_univ _,hz⟩)
    rw [volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod]; simp
  have h := split_half (ball (0:ℂ) r) measurableSet_ball measure_ball_ne_top re continuous_re
    re0 (LinearIsometryEquiv.neg ℝ) (by simp [mem_ball]) (by simp)
  have g := split_half (ball (0:ℂ) r ∩ {z | 0 ≤ z.re})
    (measurableSet_ball.inter (isClosed_le continuous_const continuous_re).measurableSet)
    (measure_ne_top_of_subset inter_subset_left measure_ball_ne_top)
    im continuous_im im0 conjLIE (by simp [mem_ball]) (by simp)
  rw [h,inter_assoc] at g
  exact g.trans (by ring)

theorem limits_of_averages :
    Tendsto (fun r : ℝ => ⨍ x in ball (0:ℝ) r, if x < 0 then (0:ℝ) else 4)
      (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun r : ℝ => ⨍ x in ball (0:ℝ) r, if x = 0 then (10:ℝ) else 3)
      (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun r : ℝ => ⨍ z in ball (0:ℂ) r,
      if 0 ≤ z.re ∧ 0 ≤ z.im then (8:ℝ) else 0) (𝓝[>] 0) (𝓝 2) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    symm
  · have h := split_half (ball (0:ℝ) r) measurableSet_ball measure_ball_ne_top id continuous_id
      (by simp) (LinearIsometryEquiv.neg ℝ) (by simp [mem_ball]) (by simp)
    have hv : volume.real (ball (0:ℝ) r) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos _ _ hp).ne',measure_ball_ne_top⟩
    have e : (fun x : ℝ => if x < 0 then (0:ℝ) else 4) =
        {x : ℝ | 0 ≤ id x}.indicator (fun _ => (4:ℝ)) := by
      ext x; simp [indicator,← not_lt]
    rw [e,setAverage_eq,integral_indicator (isClosed_le continuous_const continuous_id).measurableSet,
      setIntegral_const,Measure.real,Measure.real,Measure.restrict_apply
        (isClosed_le continuous_const continuous_id).measurableSet,inter_comm,← Measure.real,← Measure.real,h,
      smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  · refine (setAverage_congr_fun (g := fun _ => (3:ℝ)) measurableSet_ball ?_).trans
      (setAverage_const (measure_ball_pos _ _ hp).ne' measure_ball_ne_top _)
    filter_upwards [MeasureTheory.Measure.ae_ne volume (0:ℝ)] with x hx
    simp [hx]
  · have hv : volume.real (ball (0:ℂ) r) ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos _ _ hp).ne',measure_ball_ne_top⟩
    have hm : MeasurableSet {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} :=
      (isClosed_le continuous_const continuous_re).measurableSet.inter
        (isClosed_le continuous_const continuous_im).measurableSet
    have e : (fun z : ℂ => if 0 ≤ z.re ∧ 0 ≤ z.im then (8:ℝ) else 0) =
        {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}.indicator (fun _ => (8:ℝ)) := by
      ext z; simp [indicator]
    rw [e,setAverage_eq,integral_indicator hm,setIntegral_const,Measure.real,Measure.real,
      Measure.restrict_apply hm,inter_comm,← Measure.real,← Measure.real,quarter,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Averages
