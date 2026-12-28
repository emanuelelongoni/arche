import Arche.Lessons.Astra.AnaWavesCurves1.Reflection

namespace Arche.Lessons.Astra.AnaWavesCurves1.Coefficients
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared

variable {f : ℝ → ℂ}

lemma center (f : ℝ → ℂ) (n : ℤ) :
    coeff (g f) n = ∫ y in (-(1/2):ℝ)..(1/2), g f y * wave (-n) y := by
  have p := ((g_period f).mul (wave_per (-n))).intervalIntegral_add_eq 0 (-(1/2))
  norm_num [coeff,Pi.mul_def] at p ⊢
  exact p

lemma as_interval (f : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn (show -(1/2:ℝ) < 1/2 by norm_num) (g f) n = coeff (g f) n := by
  rw [AddCircle.fourierCoeffOn_eq_integral,center]
  norm_num
  apply intervalIntegral.integral_congr
  intro x _
  simp only [wave]
  rw [mul_comm,← Complex.exp_conj]
  congr 2
  simp [map_ofNat]

lemma oscillation (n : ℤ) (x : ℝ) :
    wave (-n) (x/2) - wave n (x/2) = -2 * Complex.I * ↑(Real.sin (n*π*x)) := by
  rw [wave_trig,wave_trig]
  rw [show 2*π*((-n:ℤ):ℝ)*(x/2) = -(n*π*x) by push_cast;ring,
    show 2*π*n*(x/2) = n*π*x by ring,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

/-- Step 1. The substitution x = 2y and reflection cancel the cosine. -/
theorem signed (h : shape f) (n : ℤ) :
    coeff (g f) n = -Complex.I * ∫ x in (0:ℝ)..1, f x * ↑(Real.sin (n*π*x)) := by
  let v (x : ℝ) := F f x * wave (-n) (x/2)
  have i : IntervalIntegrable v volume (-1) 1 :=
    (Reflection.full h).1.mul_continuousOn (by fun_prop)
  have e : coeff (g f) n = (1/2:ℝ) • ∫ x in (-1:ℝ)..1, v x := by
    rw [center,← Reflection.scale v]
    simp only [v,g,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have l : (∫ x in (0:ℝ)..1, v x + v (-x)) =
      ∫ x in (0:ℝ)..1, (-2*Complex.I) * (f x * ↑(Real.sin (n*π*x))) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt zero_lt_one]
    intro x hx
    simp only [v,odd,inside hx,neg_div,wave_neg,neg_neg]
    rw [← mul_assoc, mul_comm (-2*Complex.I) (f x),mul_assoc,← oscillation]
    ring
  rw [e, Reflection.double i,l,intervalIntegral.integral_const_mul,Complex.real_smul]
  push_cast
  ring

theorem pair_coeff (h : shape f) (n : ℕ) :
    coeff (g f) n = -Complex.I / 2 * c f n ∧
    coeff (g f) (-n) = Complex.I / 2 * c f n := by
  rw [signed h,signed h,c]
  unfold sine
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul,Real.sin_neg,Complex.ofReal_neg,mul_neg,
    intervalIntegral.integral_neg]
  constructor <;> ring

lemma zero (h : shape f) : coeff (g f) 0 = 0 := by
  simpa using (pair_coeff h 0).1

lemma term (h : shape f) (n : ℕ) (x : ℝ) :
    coeff (g f) n * wave n (x/2) + coeff (g f) (-n) * wave (-n) (x/2) =
      c f n * sine n x := by
  have e := oscillation n x
  rw [Int.cast_natCast] at e
  rw [(pair_coeff h n).1,(pair_coeff h n).2,sub_eq_iff_eq_add.mp e,sine]
  ring_nf
  simp [Complex.I_sq]

lemma sums (h : shape f) (k : ℕ) (x : ℝ) : S (g f) k (x/2) = s f k x := by
  rw [S,pair,zero h,zero_mul,zero_add,s]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Nat.cast_add,Nat.cast_one] using term h (j+1) x

lemma average (h : shape f) (N : ℕ) (x : ℝ) : sigma (g f) N (x/2) = means f N x := by
  simp only [sigma,means,sums h]
end
end Arche.Lessons.Astra.AnaWavesCurves1.Coefficients

