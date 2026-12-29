import Arche.Lessons.FourierSeries.Unique
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Kernel
open Arche.Lessons.FourierSeries Arche.Lessons.FourierSeries.Bessel
open Arche.Lessons.FourierSeries.Fejer MeasureTheory
open scoped Real ComplexConjugate
noncomputable section

def kernel (N : ℕ) (t : T) := ∑ n ∈ band N, e n t
def partialSum (f : F) (N : ℕ) (x : T) := ∑ n ∈ band N, a f n * e n x

lemma periodIntegral (g : T → ℂ) (u : ℝ) :
    (∫ t in u..u+1, g (t:T)) = ∫ t, g t ∂μ := by
  simpa [AddCircle.fourierCoeff] using
    (AddCircle.fourierCoeff_eq_intervalIntegral g 0 u).symm

lemma convolution (f : F) (N : ℕ) (x : T) :
    (∫ t, kernel N t * f (x-t) ∂μ) = partialSum f N x := by
  rw [← integral_sub_left_eq_self _ μ x]
  simp only [kernel,partialSum,sub_sub_cancel,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [charSub,a,AddCircle.fourierCoeff,smul_eq_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  unfold e
  ring

lemma coeff (i : ℤ) (hi : i ∈ band 1) : a (K 3) i = w 3 i := by
  rw [← coord,K,poly,map_sum,inner_sum]
  simp_rw [map_smul,inner_smul_right,orth]
  have h : i ∈ band 3 := by simp [band] at *; omega
  simp [h]

theorem certificate :
    (∀ (f : F) (N : ℕ) (x : T), partialSum f N x =
      ∫ t in (-(1/2):ℝ)..1/2, f (x-(t:T)) * kernel N t) ∧
    (∀ N (u : ℝ), (∫ t in u..u+1, kernel N t) = 1) ∧
    kernel 1 ((1/2 : ℝ) : T) = -1 ∧
    ∃ (f : F) (x : T), (∀ t, (f t).im = 0 ∧ 0 ≤ (f t).re) ∧
      (partialSum f 1 x).im = 0 ∧ (partialSum f 1 x).re < 0 := by
  have b : band 1 = {-1,0,1} := by decide
  let x : T := ((1/2 : ℝ) : T)
  have one : e 1 x = -1 := by
    unfold x
    rw [e,AddCircle.fourier_coe_apply]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  have neg : e (-1) x = -1 := by rw [e,AddCircle.fourier_neg,← one]; simp [e,one]
  have z : e 0 x = 1 := by simp [e]
  refine ⟨?_,?_,?_,?_⟩
  · intro f N y
    have h := periodIntegral (fun t => kernel N t * f (y-t)) (-(1/2))
    rw [show -(1/2:ℝ)+1=1/2 by norm_num,convolution] at h
    simpa only [mul_comm] using h.symm
  · intro N u
    rw [periodIntegral]
    have aux (i : ℤ) : (∫ t, e i t ∂μ) = if (0 : ℤ) = i then 1 else 0 := by
      simpa [MeasureTheory.ContinuousMap.inner_toLp, L, e] using orth 0 i
    unfold kernel
    rw [integral_finsetSum _ (fun i _ => Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _))]
    simp only [aux]
    simp [band]
  · change kernel 1 x = _
    simp only [kernel,b,Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1}:Finset ℤ)),Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,one,neg,z]
    norm_num
  · refine ⟨K 3,x,fun t => ?_,?_⟩
    · rw [square]
      rw [Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl,by unfold W; positivity⟩
    · have eq : partialSum (K 3) 1 x = -1/3 := by
        unfold partialSum
        rw [Finset.sum_congr rfl (fun i hi => congrArg (fun c => c * e i x) (coeff i hi))]
        simp only [b,Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1}:Finset ℤ)),Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,one,neg,z]
        norm_num [w]
      rw [eq]
      norm_num
end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Kernel
