import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Ramps
import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Skew
import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Zonal

/-! Legendre moments determine closed cap integrals, including the boundary. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Moments

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre


lemma combinations {f : S → ℂ} (hf : Continuous f) (a : S) (k : ℕ) (u : ℕ → ℝ)
    (h : ∀ j, (∫ x, f x * zonal j a x ∂σ) = 0) :
    (∫ x, f x * (((∑ j ∈ Finset.range k, u j • P j).eval (height a x) : ℝ) : ℂ) ∂σ) = 0 := by
  let g (j : ℕ) (x : S) := (u j : ℂ) * (f x * zonal j a x)
  have hi (j : ℕ) : Integrable (g j) σ :=
    (Surface.finite (hf.mul (Zonal.eigen j a).cont)).const_mul _
  calc
    _ = ∫ x, ∑ j ∈ Finset.range k, g j x ∂σ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [eval_finsetSum, eval_smul, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold g zonal; ring
    _ = 0 := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      exact Finset.sum_eq_zero fun j _ => by unfold g; rw [integral_const_mul, h, mul_zero]

lemma caps {f : S → ℂ} (hf : Continuous f) (a : S)
    (h : ∀ j, (∫ x, f x * zonal j a x ∂σ) = 0) (c : ℝ) :
    (∫ x in cap a c, f x ∂σ) = 0 := by
  refine Ramps.closed hf a c fun q => ?_
  have hd : q.degree < (↑(q.natDegree + 1) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  conv_lhs => arg 2; ext x; rw [expand _ q hd]
  exact combinations hf a _ _ h

lemma norm_zonal (l : ℕ) (a : S) :
    (∫ x, zonal l a x * zonal l a x ∂σ) ≠ 0 := by
  have ha : cap a (-1) = univ := eq_univ_of_forall fun x => (height_mem a x).1
  have he := Surface.slice a (le_refl (-1)) (by norm_num)
    (fun s => (P l).eval s * (P l).eval s) ((P l).continuous.mul (P l).continuous)
  rw [ha, setIntegral_univ, normSq] at he
  simp only [zonal, ← Complex.ofReal_mul, integral_complex_ofReal, he]
  exact_mod_cast (show 2 * Real.pi * (2 / (2 * l + 1 : ℝ)) ≠ 0 by positivity)

theorem project {f : S → ℂ} {l : ℕ} (hf : Eigen l f) (a : S) (c : ℝ) :
    (∫ x in cap a c, f x ∂σ) = f a * ∫ x in cap a c, zonal l a x ∂σ := by
  let b := (∫ x, f x * zonal l a x ∂σ) / (∫ x, zonal l a x * zonal l a x ∂σ)
  let r (x : S) := f x - b * zonal l a x
  have hc : Continuous r := hf.cont.sub (continuous_const.mul (Zonal.eigen l a).cont)
  have hz (j : ℕ) : (∫ x, r x * zonal j a x ∂σ) = 0 := by
    have hj := (Zonal.eigen j a).cont
    simp only [r, sub_mul, mul_assoc]
    have hi : Integrable (fun x => f x * zonal j a x) σ := Surface.finite (hf.cont.mul hj)
    have hk : Integrable (fun x => zonal l a x * zonal j a x) σ :=
      Surface.finite ((Zonal.eigen l a).cont.mul hj)
    rw [integral_sub hi (hk.const_mul b), integral_const_mul]
    by_cases he : l = j
    · subst j
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (norm_zonal l a)).symm
    rw [Skew.orthogonal hf (Zonal.eigen j a) he,
      Skew.orthogonal (Zonal.eigen l a) (Zonal.eigen j a) he, mul_zero, sub_zero]
  have h := caps hc a hz
  have hb : f a = b := by
    have he := Surface.recover hc a (fun d _ _ => h d)
    simpa [r, zonal, Surface.self, endpoint, sub_eq_zero] using he
  have he := h c
  unfold r at he
  rw [integral_sub (Surface.finite hf.cont).restrict
    ((Surface.finite (Zonal.eigen l a).cont).restrict.const_mul b), integral_const_mul, ← hb] at he
  exact sub_eq_zero.mp he

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Moments
