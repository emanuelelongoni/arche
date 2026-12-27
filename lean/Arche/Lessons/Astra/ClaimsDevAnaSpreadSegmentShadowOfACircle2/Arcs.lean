import Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Capacity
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

open Arche.Lessons.Potential.Disc

def strip (x y : ℝ) : Set ℂ := Complex.re ⁻¹' Icc x y

lemma mass (f : ℂ → ℂ) (hf : Measurable f) (h : ∀ z, (f z).re = -z.re) (x y : ℝ) :
    ((unif 1).map f).real (strip x y) = share x y := by
  have hs : MeasurableSet (strip x y) := measurableSet_Icc.preimage Complex.continuous_re.measurable
  have he : ((fun t : ℝ => ((1:ℝ):ℂ) * ex t) ⁻¹' (f ⁻¹' strip x y)) ∩ Icc 0 (2*π) =
      (fun t : ℝ => t + (-π)) ⁻¹' {s : ℝ | |s| ≤ π ∧ x ≤ cos s ∧ cos s ≤ y} := by
    ext t
    have ht : (ex t).re = cos t := by simp [ex,mul_comm,Complex.exp_re]
    simp only [mem_inter_iff,mem_preimage,strip,Complex.ofReal_one,one_mul,h,ht,mem_Icc,
      mem_ofPred_eq,← sub_eq_add_neg, cos_sub_pi,abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> grind
  rw [Measure.real, Measure.map_apply hf hs,unif,smul_apply, smul_eq_mul,
    Measure.map_apply (pMeas _) (hs.preimage hf), Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_apply ((hs.preimage hf).preimage (pMeas _)),he,
    measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  simp [share,Measure.real,div_eq_mul_inv,mul_comm]


open Arche.Lessons.Potential.Energy Arche.Lessons.Potential.Capacity
open scoped ComplexConjugate

lemma from_projection (f : ℂ → ℂ) (hf : Measurable f)
    (h : ∀ z, f z = 1 + ((-1:ℂ)-1)/4 * (2+z+conj z))
    (he : Equilibrium (segment ℝ 1 (-1)) ((unif 1).map f))
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : OnSet (segment ℝ (-1) 1) μ) (hm : I μ μ = V (segment ℝ (-1) 1)) :
    μ.real (strip (1/2) 1) = 1/3 ∧ μ.real (strip 0 (√2/2)) = 1/4 ∧
      μ.real (strip (-(√2/2)) (√2/2)) = 1/2 := by
  rw [segment_symm] at he
  have hr (z : ℂ) : (f z).re = -z.re := by
    rw [h]
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.normSq_apply]
    ring
  rw [he.2 μ inferInstance hs hm, mass f hf hr, mass f hf hr, mass f hf hr]
  exact shares

theorem equilibriumShares (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hs : OnSet (segment ℝ (-1) 1) μ) (hm : I μ μ = V (segment ℝ (-1) 1)) :
    μ.real (strip (1/2) 1) = 1/3 ∧ μ.real (strip 0 (√2/2)) = 1/4 ∧
      μ.real (strip (-(√2/2)) (√2/2)) = 1/2 :=
  from_projection _ (Capacity.sm 1 (-1)) (fun _ => rfl)
    (Capacity.equilibrium 1 (-1) (by norm_num)) μ hs hm

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Arcs
