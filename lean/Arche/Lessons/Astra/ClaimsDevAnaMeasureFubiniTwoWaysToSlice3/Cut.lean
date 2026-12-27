import Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Region
import Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Range
import Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Outer

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Cut
open Set MeasureTheory Real Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Region

lemma compute (a b : ℝ) (ha : 0 < a) (hu : a ≤ 1) (hb : 0 < b) (hv : b ≤ 1) :
    IntegrableOn f (region a b) ∧ (∫ z in region a b, f z) = π/4 - arctan (a/b) := by
  have left := Region.integrable 0 a b (Or.inr hb)
  have right := Region.integrable a 1 0 (Or.inl ha)
  have e := decompose a b ha hu hb
  refine ⟨(integrableOn_congr_set_ae e).mpr (left.union right), ?_⟩
  have dis : Disjoint (Ioc (0:ℝ) a ×ˢ Ioc b 1) (Ioc a 1 ×ˢ Ioc (0:ℝ) 1) := by
    exact disjoint_left.mpr fun _ h h' => h'.1.1.not_ge h.1.2
  rw [setIntegral_congr_set e, setIntegral_union dis (measurableSet_Ioc.prod measurableSet_Ioc) left right]
  have L : (∫ z in Ioc 0 a ×ˢ Ioc b 1, f z) =
      (∫ x in Ioc 0 a, 1/(x^2+1^2)) - arctan (a/b) := by
    refine (setIntegral_prod f (μ := volume) (ν := volume) left).trans ?_
    rw [← Outer.outer b a hb ha.le,
      ← integral_sub ((Outer.cont 1 one_pos).integrableOn_Ioc)
        ((Outer.cont b hb).integrableOn_Ioc)]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => sectionValue hx.1 hv
  have R : (∫ z in Ioc a 1 ×ˢ Ioc 0 1, f z) =
      ∫ x in Ioc a 1, 1/(x^2+1^2) := by
    refine (setIntegral_prod f (μ := volume) (ν := volume) right).trans ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simpa using sectionValue (ha.trans hx.1) (show (0:ℝ) ≤ 1 by norm_num)
  have add := intervalIntegral.integral_add_adjacent_intervals
    ((Outer.cont 1 one_pos).intervalIntegrable 0 a (μ := volume))
    ((Outer.cont 1 one_pos).intervalIntegrable a 1)
  rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le zero_le_one, Outer.outer 1 1 one_pos zero_le_one,
    div_one, arctan_one] at add
  rw [L, R]
  linarith

theorem certificate :
    (∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      IntegrableOn f (region a b) ∧ (∫ z in region a b, f z) = π/4 - arctan (a/b)) ∧
    ∀ ε : ℝ, 0 < ε →
      {v : ℝ | ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ a < ε ∧ 0 < b ∧ b ≤ 1 ∧ b < ε ∧
        v = ∫ z in region a b, f z} = Ioo (-(π/4)) (π/4) := by
  refine ⟨compute, fun ε he => ?_⟩
  rw [← Range.values ε he]
  ext v
  constructor <;> rintro ⟨a,b,ha,hu,ea,hb,hv,eb,h⟩ <;>
    exact ⟨a,b,ha,hu,ea,hb,hv,eb,by simpa only [(compute a b ha hu hb hv).2] using h⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Cut
