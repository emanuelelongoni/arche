import Arche.Lessons.Astra.AnaWavesCurves1.Coefficients
import Arche.Developments.Treatises.Waves

namespace Arche.Lessons.Astra.AnaWavesCurves1.Kernel
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared
open Arche.Lessons.FourierSeries Arche.Developments.Treatises
variable {f : ℝ → ℂ}

/-- The arithmetic mean starts with the empty sum, so the frequency
at k occurs exactly N - |k| times (with truncated subtraction). -/
lemma identify (h : shape f) (p : Bessel.F)
    (e : ∀ y : ℝ, p (y : UnitAddCircle) = g f y) (N : ℕ) (x : ℝ) :
    Fejer.sigma p N ((x/2:ℝ) : UnitAddCircle) = means f N x := by
  rw [← Coefficients.average h, sigma]
  unfold S
  rw [Waves.twice,Finset.sum_div]
  have z (n : ℤ) : Bessel.a p n = coeff (g f) n := by
    rw [Bessel.a,← bridge]
    simp only [e]
  simp only [Fejer.sigma,Bessel.poly,sum_apply,smul_apply,smul_eq_mul,Fejer.band,
    Fejer.w,wave_fourier,z]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The geometric sum and the size of its end-to-end chord. -/
lemma geom (N : ℕ) (y : UnitAddCircle) :
    Fejer.D N y * (Bessel.e 1 y - 1) = Bessel.e N y - 1 := by
  induction N with
  | zero => simp [Fejer.D,Bessel.e]
  | succ k ih =>
    rw [Fejer.D,Finset.sum_range_succ,add_mul,← Fejer.D,ih,Nat.cast_succ]
    unfold Bessel.e
    rw [AddCircle.fourier_add]
    ring

lemma chord (n : ℕ) (t : ℝ) :
    ‖Bessel.e n ((t/2:ℝ) : UnitAddCircle) - 1‖ = 2 * |Real.sin (n*π*t/2)| := by
  rw [Bessel.e,wave_fourier,wave,show (2 * ↑π * Complex.I * (↑(n:ℤ):ℂ) * ↑(t/2:ℝ)) =
    Complex.I * ↑(n*π*t:ℝ) by push_cast; ring,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma nonzero {t : ℝ} (h : t ∈ Icc (-1:ℝ) 1) (u : t ≠ 0) :
    Real.sin (π*t/2) ≠ 0 := by
  rcases lt_or_gt_of_ne u with a|a
  · have b : 0 < Real.sin (-(π*t/2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [h.1,Real.pi_pos])
    rw [Real.sin_neg] at b
    exact (neg_pos.mp b).ne
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [h.2,Real.pi_pos])).ne'

lemma kernel_weight {N : ℕ} (p : 0 < N) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    Fejer.W N ((t/2:ℝ) : UnitAddCircle) / 2 = weight N t := by
  unfold weight Fejer.W
  split_ifs with u
  · subst t
    have e : Fejer.D N ((0/2:ℝ) : UnitAddCircle) = N := by
      simp [Fejer.D,Bessel.e]
    rw [e,Complex.norm_natCast,sq,mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)]
  have l := congrArg (‖·‖) (geom N ((t/2:ℝ) : UnitAddCircle))
  have a := chord 1 t
  rw [Nat.cast_one, Nat.cast_one,one_mul] at a
  rw [norm_mul,a,chord] at l
  have ne := nonzero ht u
  have b : ‖Fejer.D N ((t/2:ℝ) : UnitAddCircle)‖ =
      |Real.sin (N*π*t/2) / Real.sin (π*t/2)| := by
    rw [abs_div,eq_div_iff (abs_ne_zero.mpr ne)]
    linarith
  rw [b,sq_abs]
  ring
lemma convolve (h : shape f) (p : Bessel.F)
    (e : ∀ y : ℝ, p (y : UnitAddCircle) = g f y) {N : ℕ} (hn : 0 < N) (x : ℝ) :
    means f N x = ∫ t in (-1:ℝ)..1, F f (x-t) * ↑(weight N t) := by
  let v (t : ℝ) := Fejer.K N ((t/2 : ℝ) : UnitAddCircle) * g f (x/2-t/2)
  have a : means f N x = ∫ y in (-(1/2):ℝ)..(1/2), v (2*y) := by
    rw [← identify h p e,← Fejer.conv,AddCircle.integral_haarAddCircle,inv_one,one_smul,
      ← AddCircle.intervalIntegral_preimage _ (-(1/2)) _,show -(1/2:ℝ)+1 = 1/2 by norm_num]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [v,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← AddCircle.coe_sub,e]
  rw [a,Reflection.scale v,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro t ht
  simp only [v,g,show 2*(x/2-t/2) = x-t by ring,Fejer.square,← kernel_weight hn ht,
    Complex.real_smul]
  push_cast
  ring

lemma lift (c0 : ContinuousOn f (Icc 0 1)) (l : f 0 = 0) (r : f 1 = 0) :
    ∃ p : Bessel.F, ∀ y : ℝ, p (y : UnitAddCircle) = g f y := by
  have t : Continuous (g f) :=
    (Reflection.continuous c0 l r).comp (continuous_const.mul continuous_id)
  exact ⟨⟨(g_period f).lift,continuous_quot_lift _ t⟩,fun _ => rfl⟩

/-- Step 4. Fejér on the unit circle at x/2, followed by u = t/2. -/
theorem averages (cf : ContinuousOn f (Icc 0 1)) (l : f 0 = 0) (r : f 1 = 0) :
    TendstoUniformlyOn (means f) f atTop (Icc 0 1) ∧
    ∀ N : ℕ, 0 < N → ∀ x : ℝ,
      means f N x = ∫ t in (-1:ℝ)..1, F f (x-t) * ↑(weight N t) := by
  obtain ⟨p,e⟩ := lift cf l r
  have h := cont_shape cf
  refine ⟨?_,fun _ hn => convolve h p e hn⟩
  have t := ContinuousMap.tendsto_iff_tendstoUniformly.mp (Fejer.fejer p)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε u => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp t ε u] with N hN x hx
  have b := hN ((x/2:ℝ) : UnitAddCircle)
  rw [e,g,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),pinned l r hx,identify h p e] at b
  exact b

end
end Arche.Lessons.Astra.AnaWavesCurves1.Kernel

