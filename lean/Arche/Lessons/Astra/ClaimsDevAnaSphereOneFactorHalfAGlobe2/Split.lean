import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quartics
import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quadratics

/-! The dimensions on the sphere and the splitting into the lower harmonic orders. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Split

open MvPolynomial Module
open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared (E S)

set_option maxHeartbeats 600000

open Spaces Quartics


def traceTwo : H 2 →ₗ[ℂ] H 0 :=
  (lap.comp (H 2).subtype).codRestrict (H 0) fun p =>
    homogeneous (show p.val.IsHomogeneous 2 from p.property)

lemma preimage0 {p : Poly} (hp : p.IsHomogeneous 0) :
    ∃ r : Poly, r.IsHomogeneous 0 ∧ lap (rr * r) = p := by
  refine ⟨(6:ℂ)⁻¹ • p, (H 0).smul_mem _ hp, ?_⟩
  have he : lap (rr * p) = (6:ℂ) • p := by
    rw [lift_zero hp, MvPolynomial.smul_eq_C_mul, map_ofNat]
  rw [mul_smul_comm, map_smul, he, inv_smul_smul₀ (by norm_num : (6:ℂ) ≠ 0)]

lemma surj0 : Function.Surjective traceTwo := by
  intro p
  obtain ⟨r, hr, he⟩ := preimage0 (show p.val.IsHomogeneous 0 from p.property)
  exact ⟨⟨rr*r, rr_h.mul hr⟩,Subtype.ext he⟩

def orderTwo : Submodule ℂ (S → ℂ) := (LinearMap.ker traceTwo).map (restrictH 2)

lemma count_two : finrank ℂ orderTwo = 5 := by
  have h := traceTwo.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj0, finrank_top, count, count] at h
  have hf : finrank ℂ (LinearMap.ker traceTwo) = 5 := by norm_num [Nat.choose] at h; omega
  let g := (restrictH 2).comp (LinearMap.ker traceTwo).subtype
  have hg : Function.Injective g := (injective 2).comp Subtype.val_injective
  have eq : LinearMap.range g = orderTwo := by
    unfold g
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← eq, LinearMap.finrank_range_of_inj hg, hf]

lemma restrict_mul (p : Poly) : view (rr * p) = view p := by
  funext x
  change eval (coords x.val) (rr * p) = eval (coords x.val) p
  rw [map_mul, rr_one, one_mul]

lemma split_two {p : Poly} (hp : p.IsHomogeneous 2) :
    ∃ (g h : S → ℂ), g ∈ orderTwo ∧ h ∈ LinearMap.range (restrictH 0) ∧ view p = g + h := by
  obtain ⟨r, hr, he⟩ := preimage0 (show (lap p).IsHomogeneous 0 from homogeneous hp)
  refine ⟨view (p - rr*r),view r,⟨⟨p - rr*r,hp.sub (rr_h.mul hr)⟩,?_,rfl⟩,
    ⟨⟨r,hr⟩,rfl⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change lap (p-rr*r) = 0
    rw [map_sub, he, sub_self]
  rw [map_sub, restrict_mul, sub_add_cancel]

lemma split_four {f : S → ℂ} (hf : f ∈ LinearMap.range (restrictH 4)) :
    ∃ u v w, u ∈ Quartics.harmonic ∧ v ∈ orderTwo ∧ w ∈ LinearMap.range (restrictH 0) ∧ f = u + (v+w) := by
  obtain ⟨p,rfl⟩ := hf
  have hp : p.val.IsHomogeneous 4 := p.property
  obtain ⟨r,hr,he⟩ := preimage (show (lap p.val).IsHomogeneous 2 from homogeneous hp)
  obtain ⟨v,w,hv,hw,eq⟩ := split_two hr
  refine ⟨view (p.val - rr*r),v,w,(mem_harmonic _).mpr
    ⟨_,hp.sub (rr_h.mul hr),by rw [map_sub, he, sub_self],rfl⟩,hv,hw,?_⟩
  rw [← eq, map_sub, restrict_mul, sub_add_cancel]
  rfl

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Split
