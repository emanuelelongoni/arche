import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Integration
open Polynomial
noncomputable section
abbrev P := ℝ[X]
abbrev D : P →ₗ[ℝ] P := derivative

lemma onto : Function.Surjective D := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u+v,map_add D u v⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/(n+1:ℝ)),?_⟩
    rw [D,derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

lemma constant {p : P} (hp : D p = 0) : p = C (p.eval 0) := by
  rw [← coeff_zero_eq_eval_zero]
  exact eq_C_of_derivative_eq_zero hp

def atZero : P →ₗ[ℝ] P where
  toFun p := C (p.eval 0)
  map_add' p q := by simp
  map_smul' r p := by simp [smul_eq_C_mul]

def H1 : LinearMap.ker D ≃ₗ[ℝ] ℝ where
  toFun p := p.val.eval 0
  invFun r := ⟨C r,by simp [D]⟩
  left_inv p := Subtype.ext (constant p.property).symm
  right_inv r := by simp
  map_add' p q := by simp
  map_smul' r p := by simp [eval_smul]

theorem certificate :
    (∀ f : P, atZero f = C (f.eval 0) ∧ D (atZero f) = 0) ∧
    (∃ h : P →ₗ[ℝ] P, (∀ (g : P) (x : ℝ), (h g).eval x = ∫ t in (0:ℝ)..x, g.eval t) ∧
      (∀ g, D (h g) = g) ∧ ∀ f, h (D f) = f - atZero f) ∧
    Subsingleton (P ⧸ LinearMap.range D) ∧ Nonempty (LinearMap.ker D ≃ₗ[ℝ] ℝ) := by
  obtain ⟨s,hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let h := s - atZero.comp s
  have ds (p : P) : D (s p) = p := DFunLike.congr_fun hs p
  have dh (p : P) : D (h p) = p := by
    simp [h,atZero,ds,show ∀ r : ℝ, D (C r) = 0 from fun _ => derivative_C]
  have zh (p : P) : (h p).eval 0 = 0 := by simp [h,atZero]
  refine ⟨fun f => ⟨rfl,derivative_C⟩,⟨h,?_,dh,?_⟩,?_,⟨H1⟩⟩
  · intro g x
    have e (t : ℝ) (_ : t ∈ Set.uIcc 0 x) : HasDerivAt (fun u => (h g).eval u) (g.eval t) t := by
      have hd := (h g).hasDerivAt t
      rwa [show derivative (h g) = g from dh g] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e (g.continuous.intervalIntegrable _ _),zh,sub_zero]
  · intro f
    have e := constant (p := f - h (D f)) (by rw [map_sub,dh,sub_self])
    rw [eval_sub,zh,sub_zero] at e
    exact (eq_sub_iff_add_eq.mpr (by change h (D f) + C (f.eval 0) = f; rw [← e]; abel))
  · rw [LinearMap.range_eq_top.mpr onto]
    infer_instance
end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Integration
