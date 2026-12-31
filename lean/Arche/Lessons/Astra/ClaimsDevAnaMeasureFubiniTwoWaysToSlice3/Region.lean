import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Region
open MeasureTheory Set Real
noncomputable section

def region (a b : ℝ) :=
  (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) \ (Ioo 0 a ×ˢ Ioo 0 b)

def f (z : ℝ × ℝ) := (z.1^2-z.2^2)/(z.1^2+z.2^2)^2

lemma decompose (a b : ℝ) (ha0 : 0 < a) (ha : a ≤ 1) (hb : 0 < b) :
    region a b =ᵐ[volume] (Ioc 0 a ×ˢ Ioc b 1) ∪ (Ioc a 1 ×ˢ Ioc 0 1) := by
  have ne (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c := by simp [ae_iff]
  have fst : QuasiMeasurePreserving Prod.fst (volume : Measure (ℝ × ℝ)) volume :=
    Measure.quasiMeasurePreserving_fst
  have snd : QuasiMeasurePreserving Prod.snd (volume : Measure (ℝ × ℝ)) volume :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [fst.ae (ne 0), snd.ae (ne 0), fst.ae (ne a), snd.ae (ne b)] with z x y u v
  simp only [region, mem_sdiff, Set.mem_prod, Set.mem_union, mem_Ioc, mem_Ioo]
  grind

lemma integrable (l r b : ℝ) (h : 0 < l ∨ 0 < b) :
    IntegrableOn f (Ioc l r ×ˢ Ioc b 1) := by
  have hc : ContinuousOn f (Icc l r ×ˢ Icc b 1) := by
    unfold f
    have A : Continuous (fun z : ℝ × ℝ => z.1^2-z.2^2) := by fun_prop
    have B : Continuous (fun z : ℝ × ℝ => (z.1^2+z.2^2)^2) := by fun_prop
    refine A.continuousOn.div B.continuousOn ?_
    intro z hz
    change (z.1^2+z.2^2)^2 ≠ 0
    rcases h with hl|hb
    · have hp := hl.trans_le hz.1.1
      positivity
    · have hp := hb.trans_le hz.2.1
      positivity
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma sectionValue {x b : ℝ} (hx : 0 < x) (hb : b ≤ 1) :
    (∫ y in Ioc b 1, f (x,y)) = 1/(x^2+1^2) - b/(x^2+b^2) := by
  have hc : Continuous (fun y : ℝ => f (x,y)) := by
    have A : Continuous (fun y : ℝ => x^2-y^2) := by fun_prop
    have B : Continuous (fun y : ℝ => (x^2+y^2)^2) := by fun_prop
    exact A.div B (fun y => by change (x^2+y^2)^2 ≠ 0; positivity)
  rw [← intervalIntegral.integral_of_le hb]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => y / (x^2+y^2)) _
    (hc.intervalIntegrable b 1)
  intro y _
  convert (hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_add (x^2))
    (by change x^2 + y^2 ≠ 0; positivity) using 1
  simp only [f, Pi.pow_apply]
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Region
