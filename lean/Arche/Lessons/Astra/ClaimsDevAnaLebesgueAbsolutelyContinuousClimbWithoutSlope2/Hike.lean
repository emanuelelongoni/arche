import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Hike

open Set
lemma rise {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (m : MonotoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f b - f a) := by
  simpa only [inter_self] using m.eVariationOn_eq (left_mem_Icc.2 h) (right_mem_Icc.2 h)

lemma fall {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (m : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f a - f b) := by
  have e := rise (f := fun x => -f x) h m.neg
  simpa only [eVariationOn,edist_neg_neg,neg_sub_neg] using e

theorem certificate (f : ℝ → ℝ) {a b c d e : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (de : d ≤ e)
    (u : MonotoneOn f (Icc a b)) (v : AntitoneOn f (Icc b c))
    (w : MonotoneOn f (Icc c d)) (z : AntitoneOn f (Icc d e))
    (ha : f a = 0) (hb : f b = 3) (hc : f c = 1) (hd : f d = 4) (he : f e = 2) :
    eVariationOn f (Icc a e) = 10 ∧
    eVariationOn f (Icc a b) + eVariationOn f (Icc c d) = 6 ∧
    eVariationOn f (Icc b c) + eVariationOn f (Icc d e) = 4 := by
  have j := eVariationOn.Icc_add_Icc f (s := univ) ab bc (mem_univ b)
  have k := eVariationOn.Icc_add_Icc f (s := univ) cd de (mem_univ d)
  have l := eVariationOn.Icc_add_Icc f (s := univ) (ab.trans bc) (cd.trans de) (mem_univ c)
  simp only [univ_inter] at j k l
  rw [← l,← j,← k,rise ab u,fall bc v,rise cd w,fall de z,ha,hb,hc,hd,he]
  norm_num
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Hike
