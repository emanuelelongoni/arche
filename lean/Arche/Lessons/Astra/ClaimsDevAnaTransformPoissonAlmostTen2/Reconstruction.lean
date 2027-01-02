import Arche.Lessons.Transform.Sampling
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Reconstruction
open Real Set MeasureTheory
open Arche.Lessons.Transform.Sampling

def signal (g : ℝ → ℂ) (x : ℝ) :=
  ∫ y in (-1/2:ℝ)..1/2, Complex.exp (↑(2 * π * y * x) * Complex.I) * g y

def nodes : Finset ℤ := {-1,0,1}

variable {g : ℝ → ℂ} (hg : Continuous g) (hs : ∀ y, y ∉ Icc (-1/2:ℝ) (1/2) → g y = 0)
  (z : signal g 0 = 2) (p : signal g 1 = 1) (m : signal g (-1) = 1)
  (zero : ∀ n : ℤ, n ∉ nodes → signal g n = 0)

include hg hs z p m zero

lemma recover {x : ℝ} (hx : x ∈ Ico (-1/2:ℝ) (1/2)) :
    g x = 2 + Complex.exp (2 * π * Complex.I * x) + Complex.exp (-(2 * π * Complex.I * x)) := by
  have left : EqOn g (fun _ => 0) (Iio (-1/2:ℝ)) :=
    fun y hy => hs y (fun h => (not_lt.mpr h.1) hy)
  have right : EqOn g (fun _ => 0) (Ioi (1/2:ℝ)) :=
    fun y hy => hs y (fun h => (not_lt.mpr h.2) hy)
  have ends : g (-1/2) = g (-1/2+1) := by
    have l := left.closure hg continuous_const
    have r := right.closure hg continuous_const
    rw [closure_Iio] at l
    rw [closure_Ioi] at r
    rw [show (-1/2:ℝ)+1=1/2 by norm_num]
    exact (l self_mem_Iic).trans (r self_mem_Ici).symm
  let G : C(AddCircle (1:ℝ),ℂ) := ⟨AddCircle.liftIco 1 (-1/2) g,
    AddCircle.liftIco_continuous ends hg.continuousOn⟩
  have cf (n : ℤ) : AddCircle.fourierCoeff G n = signal g (-n) := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-1/2), signal,one_div, inv_one,
      one_smul,show (-1/2:ℝ)+1 = 1/2 by norm_num]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro y hy
    have u : G y = g y := AddCircle.liftIco_coe_apply
      (show y ∈ Ico (-1/2:ℝ) (-1/2+1) by
        rw [show (-1/2:ℝ)+1 = 1/2 by norm_num]
        exact Ioo_subset_Ico_self hy)
    dsimp only
    rw [u, AddCircle.fourier_coe_apply,smul_eq_mul]
    push_cast
    ring_nf
  have off (n : ℤ) (hn : n ∉ nodes) : AddCircle.fourierCoeff G n = 0 := by
    rw [cf,← Int.cast_neg]
    apply zero
    simp [nodes] at hn ⊢
    omega
  have sum := (AddCircle.hasSum_fourier_series_apply_of_summable (f := G)
    (summable_of_ne_finset_zero off) (x : AddCircle (1:ℝ))).tsum_eq
  rw [tsum_eq_sum (s := nodes) (fun i hi => by rw [off i hi,zero_smul])] at sum
  have c : G x = g x := AddCircle.liftIco_coe_apply
    (show x ∈ Ico (-1/2:ℝ) (-1/2+1) by rwa [show (-1/2:ℝ)+1 = 1/2 by norm_num])
  rw [← c,← sum]
  norm_num [nodes,cf,z,p,m, AddCircle.fourier_coe_apply]
  ring

lemma halfway : signal g (1/2) = 16 / (3 * (π:ℂ)) := by
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => by_contra fun h => hx (hs x h))
  have sam : HasSumUniformly
      (fun (n : ℤ) (x : ℝ) => signal g n * sinc (π*(x-n))) (signal g) :=
    (sampling (hg.memLp_of_hasCompactSupport hc) (Filter.Eventually.of_forall hs)).2
  have eq := (sam.hasSum (x := 1/2)).tsum_eq
  rw [tsum_eq_sum (s := nodes) (fun i hi => by rw [zero i hi,zero_mul])] at eq
  rw [← eq]
  have pos : π / 2 ≠ 0 := by positivity
  have a : sinc (π*(1/2-(-1))) = -2 / (3*π) := by
    rw [show π*(1/2-(-1)) = π/2 + π by ring, sinc_of_ne_zero (by positivity),
      sin_add_pi,sin_pi_div_two]
    ring
  have b : sinc (π*(1/2-1)) = 2/π := by
    rw [show π*(1/2-1) = -(π/2) by ring,sinc_neg,sinc_of_ne_zero pos,sin_pi_div_two]
    ring
  have c : sinc (π*(1/2-0)) = 2/π := by
    rw [show π*(1/2-0) = π/2 by ring,sinc_of_ne_zero pos,sin_pi_div_two]
    ring
  simp only [nodes,Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1}:Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,
    Int.cast_neg,Int.cast_one,Int.cast_zero,a,b,c,z,p,m]
  push_cast
  ring

theorem rebuild : g 0 = 4 ∧ g (1/4) = 2 ∧ signal g (1/2) = 16 / (3 * (π:ℂ)) ∧
    ∀ a : ℂ, signal g (1/2) = a / (3 * (π:ℂ)) → a = 16 := by
  refine ⟨?_,?_,halfway hg hs z p m zero,?_⟩
  · rw [recover hg hs z p m zero (by norm_num : (0:ℝ) ∈ Ico (-1/2:ℝ) (1/2))]
    norm_num
  · rw [recover hg hs z p m zero (by norm_num : (1/4:ℝ) ∈ Ico (-1/2:ℝ) (1/2)),
      show (2 * π * Complex.I * ((1/4:ℝ):ℂ)) = ↑π / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I, Complex.exp_neg]
    simp
  · intro a ha
    rw [halfway hg hs z p m zero] at ha
    exact (div_left_inj₀ (show (3 * (π:ℂ)) ≠ 0 by simp [Real.pi_ne_zero])).mp ha.symm

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Reconstruction
