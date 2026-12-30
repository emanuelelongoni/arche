import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Spaces

/-! The ambient Laplacian maps homogeneous quartics onto homogeneous quadratics. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quartics

open MvPolynomial Module
open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared (E S)

set_option maxHeartbeats 600000

open Spaces


def lap : Poly →ₗ[ℂ] Poly where
  toFun p := ∑ i, pderiv i (pderiv i p)
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' z p := by simp [Finset.smul_sum]

lemma formula (p : Poly) : lap p = ∑ i, pderiv i (pderiv i p) := rfl

lemma homogeneous {p : Poly} {n : ℕ} (h : p.IsHomogeneous n) :
    (lap p).IsHomogeneous (n-1-1) := by
  rw [formula]
  exact (H (n-1-1)).sum_mem (fun _ _ => h.pderiv.pderiv)

def traceMap : H 4 →ₗ[ℂ] H 2 :=
  (lap.comp (H 4).subtype).codRestrict (H 2) fun p =>
    homogeneous (show p.val.IsHomogeneous 4 from p.property)

lemma product (p : Poly) :
    lap (rr * p) = rr * lap p + 4 * (∑ i, X i * pderiv i p) + 6 * p := by
  simp only [formula, rr, Fin.sum_univ_three, pderiv_mul, map_add, sq,
    pderiv_X, Pi.single_apply]
  norm_num
  ring

lemma lift {p : Poly} (hp : p.IsHomogeneous 2) :
    lap (rr * p) = rr * lap p + 14 * p := by
  rw [product, hp.sum_X_mul_pderiv, nsmul_eq_mul]
  norm_num
  ring

lemma lift_zero {q : Poly} (hq : q.IsHomogeneous 0) : lap (rr * q) = 6 * q := by
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq.totalDegree_le)
  rw [product, hq.sum_X_mul_pderiv, show lap q = 0 by rw [he]; simp [formula]]
  simp

lemma lift_again {p : Poly} (hp : p.IsHomogeneous 2) :
    lap (rr * (rr * lap p)) = 20 * (rr * lap p) := by
  have h : (lap p).IsHomogeneous 0 := homogeneous hp
  rw [lift (rr_h.mul h), lift_zero h]
  ring

lemma preimage {p : Poly} (hp : p.IsHomogeneous 2) :
    ∃ r : Poly, r.IsHomogeneous 2 ∧ lap (rr * r) = p := by
  have h : (lap p).IsHomogeneous 0 := homogeneous hp
  let q := (20:ℂ) • p - rr * lap p
  have hq : q.IsHomogeneous 2 := (H 2).sub_mem ((H 2).smul_mem _ hp) (rr_h.mul h)
  have he : lap (rr * q) = (280:ℂ) • p := by
    unfold q
    rw [mul_sub, mul_smul_comm, map_sub, map_smul, lift hp, lift_again hp]
    simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  refine ⟨(280:ℂ)⁻¹ • q, (H 2).smul_mem _ hq, ?_⟩
  rw [mul_smul_comm, map_smul, he, inv_smul_smul₀ (by norm_num : (280:ℂ) ≠ 0)]

lemma surj : Function.Surjective traceMap := by
  intro p
  obtain ⟨r, hr, he⟩ := preimage (show p.val.IsHomogeneous 2 from p.property)
  exact ⟨⟨rr*r, rr_h.mul hr⟩,Subtype.ext he⟩

def harmonic : Submodule ℂ (S → ℂ) := (LinearMap.ker traceMap).map (restrictH 4)

lemma mem_harmonic (f : S → ℂ) :
    f ∈ harmonic ↔ ∃ p : Poly, p.IsHomogeneous 4 ∧ lap p = 0 ∧ view p = f := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p.val,p.property,congrArg Subtype.val (show traceMap p = 0 from hp),rfl⟩
  · rintro ⟨p,hp,hz,rfl⟩
    exact ⟨⟨p,hp⟩,LinearMap.mem_ker.mpr (Subtype.ext hz),rfl⟩

theorem dimension : finrank ℂ harmonic = 9 := by
  have h := traceMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, count, count] at h
  have hf : finrank ℂ (LinearMap.ker traceMap) = 9 := by norm_num [Nat.choose] at h; omega
  let g := (restrictH 4).comp (LinearMap.ker traceMap).subtype
  have hg : Function.Injective g := (injective 4).comp Subtype.val_injective
  have eq : LinearMap.range g = harmonic := by
    unfold g
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← eq, LinearMap.finrank_range_of_inj hg, hf]

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quartics
