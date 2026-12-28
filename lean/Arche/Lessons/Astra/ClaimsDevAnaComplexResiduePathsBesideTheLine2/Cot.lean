import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Cot
open Complex Filter
open scoped Real Topology
noncomputable section

/-- The entire principal part is r/(z-a), with a removable singularity for r=0. -/
def HasResidue (F : ℂ → ℂ) (a r : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝[≠] a, F z = r / (z-a) + g z

lemma quotient {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) :
    HasResidue (fun z => f z / (z-a)) a (f a) := by
  refine ⟨dslope f a,hf.dslope a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  have h := sub_smul_dslope f a z
  rw [smul_eq_mul] at h
  field_simp
  linear_combination -h

lemma integer (n : ℤ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f n) :
    HasResidue (fun z => f z * (π * cot (π * z))) n (f n) := by
  let s : ℂ → ℂ := fun z => sin (π * z)
  have hs : AnalyticAt ℂ s n := by unfold s; fun_prop
  have zero : sin (π * (n : ℂ)) = 0 := by rw [mul_comm,sin_int_mul_pi]
  have co : cos (π * (n : ℂ)) ≠ 0 := by
    intro h
    have := sin_sq_add_cos_sq (π * (n : ℂ))
    simp [zero,h] at this
  have dv : dslope s n n = cos (π * (n : ℂ)) * π := by
    rw [dslope_same]
    simpa [s] using ((hasDerivAt_id' (n:ℂ)).const_mul (π:ℂ)).csin.deriv
  have pn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let h : ℂ → ℂ := fun z => f z * (π * cos (π * z)) / dslope s n z
  have ha : AnalyticAt ℂ h n := by
    exact (show AnalyticAt ℂ (fun z => f z * (π * cos (π * z))) n by fun_prop).div
      (hs.dslope n) (by rw [dv]; exact mul_ne_zero co pn)
  have hn : h n = f n := by
    unfold h
    rw [dv]
    field_simp
  have he : (fun z => f z * (π * cot (π * z))) = fun z => h z / (z-n) := by
    funext z
    have fac := sub_smul_dslope s (n:ℂ) z
    rw [smul_eq_mul,show s n = 0 from zero,sub_zero] at fac
    unfold h
    rw [cot_eq_cos_div_sin]
    simp only [div_eq_mul_inv]
    rw [show sin (π * z) = (z - n) * dslope s n z from fac.symm,mul_inv_rev]
    ring
  rw [he,← hn]
  exact quotient ha

lemma half : HasResidue (fun z => π * cot (π * z) / (z-1/2)) (1/2) 0 := by
  let f : ℂ → ℂ := fun z => π * cot (π * z)
  have ha : AnalyticAt ℂ f (1/2) := by
    simp only [f,cot_eq_cos_div_sin]
    fun_prop (disch := norm_num [← mul_div_assoc,sin_pi_div_two])
  have hz : f (1/2) = 0 := by
    unfold f
    rw [cot_eq_cos_div_sin, show (π:ℂ) * (1/2) = π/2 by ring, cos_pi_div_two, zero_div, mul_zero]
  rw [← hz]
  exact quotient ha

theorem residues_of_the_cotangent :
    HasResidue (fun z => (z^2 + 1) * (π * cot (π * z))) 3 10 ∧
    HasResidue (fun z => cos z * (π * cot (π * z))) 0 1 ∧
    HasResidue (fun z => π * cot (π * z) / (z-1/2)) (1/2) 0 := by
  refine ⟨?_,?_,half⟩
  · convert integer 3 (f := fun z => z^2 + 1) (by fun_prop) using 1; norm_num
  · simpa using integer 0 (f := cos) (by fun_prop)

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Cot
