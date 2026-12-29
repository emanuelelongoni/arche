import Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.FourierPointwise.Shared
open MeasureTheory ComplexConjugate
open scoped Real
open Complex (I)

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Motions
noncomputable section

def pair (n m : ℤ) (a b : ℂ) (x : ℝ) := a * wave n x + b * wave m x
def energy (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2
def area (f : ℝ → ℂ) := (1/2 : ℝ) * ∫ x in (0:ℝ)..1, (conj (f x) * deriv f x).im
def freq (n : ℤ) : ℂ := 2 * π * I * n

private lemma dp (n m : ℤ) (a b : ℂ) :
    deriv (pair n m a b) = pair n m (a * freq n) (b * freq m) := by
  have hd (k : ℤ) (x : ℝ) : HasDerivAt (wave k) (freq k * wave k x) x := by
    simpa only [wave_fourier, Complex.ofReal_one, div_one, freq] using!
      AddCircle.hasDerivAt_fourier 1 k x
  funext x
  simpa only [pair, mul_assoc] using! (((hd n x).const_mul a).add ((hd m x).const_mul b)).deriv

private lemma cross {n m : ℤ} (h : n ≠ m) (a b c d : ℂ) :
    (∫ x in (0:ℝ)..1, conj (pair n m a b x) * pair n m c d x) =
    conj a * c + conj b * d := by
  have cw (k : ℤ) (x : ℝ) : conj (wave k x) = wave (-k) x := by
    rw [← Complex.inv_eq_conj (wave_norm k x), wave, wave, ← Complex.exp_neg]
    push_cast
    ring_nf
  have e (x : ℝ) : conj (pair n m a b x) * pair n m c d x =
      (conj a*c + conj b*d) + (conj a*d) * wave (-n+m) x + (conj b*c) * wave (-m+n) x := by
    simp only [pair, map_add, map_mul, cw, ← wave_mul]
    have hn : wave (-n) x * wave n x = 1 := by rw [wave_mul, neg_add_cancel, wave_zero]
    have hm : wave (-m) x * wave m x = 1 := by rw [wave_mul, neg_add_cancel, wave_zero]
    linear_combination conj a*c * hn + conj b*d * hm
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    wave_mean, wave_mean]
  · simp [show -n+m ≠ 0 by omega, show -m+n ≠ 0 by omega]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma powerPair {n m : ℤ} (h : n ≠ m) (a b : ℂ) :
    energy (pair n m a b) = ‖a‖^2 + ‖b‖^2 := by
  have hc := cross h a b a b
  rw [intervalIntegral.integral_of_le zero_le_one] at hc
  have hi : IntegrableOn (fun x => conj (pair n m a b x) * pair n m a b x)
      (Set.Ioc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Icc (by unfold pair; fun_prop) |>.mono_set Set.Ioc_subset_Icc_self
  have hr := integral_re hi
  rw [hc] at hr
  rw [energy, intervalIntegral.integral_of_le zero_le_one]
  simpa only [RCLike.re_to_complex, Complex.conj_mul', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] using hr

private lemma areaPair {n m : ℤ} (h : n ≠ m) (a b : ℂ) :
    area (pair n m a b) = (1/2 : ℝ) *
      (conj a * (a * freq n) + conj b * (b * freq m)).im := by
  unfold area
  rw [dp, intervalIntegral.integral_of_le zero_le_one, ← cross h,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine integral_im (f := fun x => conj (pair n m a b x) * pair n m (a * freq n) (b * freq m) x) ?_
  exact (Continuous.integrableOn_Icc (by unfold pair; fun_prop)).mono_set Set.Ioc_subset_Icc_self

theorem ellipse_by_motions :
    area (fun x => 3 * wave 1 x + wave (-1) x) = 8 * π ∧
    energy (deriv (fun x => 3 * wave 1 x + wave (-1) x)) = 40 * π^2 := by
  rw [show (fun x => 3 * wave 1 x + wave (-1) x) = pair 1 (-1) 3 1 by ext; simp [pair],
    areaPair (by decide), dp, powerPair (by decide)]
  simp [freq, Complex.mul_im, Complex.mul_re, abs_of_pos Real.pi_pos]
  constructor <;> ring

def Equality (f : ℝ → ℂ) : Prop :=
  energy (deriv f) = 4 * π^2 * energy f

private lemma first (a b : ℂ) : Equality (pair 1 (-1) a b) := by
  rw [Equality, dp, powerPair (by decide), powerPair (by decide)]
  simp [freq, abs_of_pos Real.pi_pos]
  ring

private lemma cosine (n : ℤ) :
    (fun x : ℝ => (Real.cos (2*π*n*x) : ℂ)) = pair n (-n) (1/2) (1/2) := by
  funext x
  simp only [pair, wave_trig, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

theorem equality_in_wirtinger :
    Equality (fun x => (Real.cos (2*π*x) : ℂ)) ∧
    ¬ Equality (fun x => (Real.cos (4*π*x) : ℂ)) ∧
    Equality (fun x => (↑(3 * Real.sin (2*π*x) - Real.cos (2*π*x)) : ℂ)) ∧
    ¬ Equality (fun x => wave 1 x + wave 2 x) ∧
    Equality (fun x => I * wave (-1) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := cosine 1
    simp only [Int.cast_one, mul_one] at h
    rw [h]
    exact first _ _
  · have h := cosine 2
    norm_num only [Int.cast_ofNat] at h
    rw [show 4*π = 2*π*2 by ring, h, Equality, dp, powerPair (by decide), powerPair (by decide)]
    norm_num [freq, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  · have e : (fun x : ℝ => (↑(3 * Real.sin (2*π*x) - Real.cos (2*π*x)) : ℂ)) =
        pair 1 (-1) ((-1 - 3*I)/2) ((-1 + 3*I)/2) := by
      funext x
      simp only [pair, wave_trig, Int.cast_neg, Int.cast_one, mul_one, mul_neg, neg_mul,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e]
    exact first _ _
  · rw [show (fun x => wave 1 x + wave 2 x) = pair 1 2 1 1 by funext x; simp [pair],
      Equality, dp, powerPair (by decide), powerPair (by decide)]
    norm_num [freq, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  · rw [show (fun x => I * wave (-1) x) = pair 1 (-1) 0 I by funext x; simp [pair]]
    exact first _ _

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Motions
