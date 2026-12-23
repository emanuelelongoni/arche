import Mathlib
import Arche.Lessons.FourierSeries.Bessel

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierSeries.Fejer
open Bessel

def band (N : ℕ) := Finset.Icc (-(N : ℤ)) N
def w (N : ℕ) (n : ℤ) : ℂ := ↑(N - n.natAbs) / (N : ℂ)
def sigma (f : F) (N : ℕ) := poly (band N) (fun n => w N n * a f n)
def K (N : ℕ) := poly (band N) (w N)
def D (N : ℕ) (t : T) := ∑ k ∈ Finset.range N, e k t
def W (N : ℕ) (t : T) := ‖D N t‖ ^ 2 / (N : ℝ)

lemma charSub (n : ℤ) (x y : T) : e n (x-y) = e n x * e (-n) y := by
  simp only [e, AddCircle.fourier_apply, sub_eq_add_neg, smul_add, smul_neg,
    neg_smul, AddCircle.toCircle_add, Circle.coe_mul]

lemma waveNorm (n : ℤ) (x : T) : ‖e n x‖ = 1 := by
  simp [e, AddCircle.fourier_apply]

lemma conv (f : F) (N : ℕ) (x : T) :
    (∫ t, K N t * f (x-t) ∂μ) = sigma f N x := by
  rw [← integral_sub_left_eq_self _ μ x]
  simp only [K, sigma, poly, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, sub_sub_cancel, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [charSub, a, AddCircle.fourierCoeff, smul_eq_mul, ← integral_const_mul]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  unfold e
  ring

lemma square (N : ℕ) (t : T) : K N t = (W N t : ℂ) := by
  let s := Finset.range N ×ˢ Finset.range N
  let d := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2
  have maps : ∀ p ∈ s, d p ∈ band N := by
    simp only [s, d, band, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    intro p hp
    omega
  have count (n : ℤ) : (s.filter fun p => d p = n).card = N - n.natAbs := by
    rw [← Finset.card_range (N - n.natAbs)]
    refine Finset.card_bij' (fun p _ => min p.1 p.2)
      (fun i _ => (i + n.toNat, i + (-n).toNat)) ?_ ?_ ?_ ?_
    all_goals
      simp only [s, d, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Prod.ext_iff]
      intros
      omega
  have expand : D N t * conj (D N t) =
      ∑ n ∈ band N, (↑(N - n.natAbs) : ℂ) * e n t := by
    calc
      _ = ∑ p ∈ s, e (d p) t := by
        simp only [s, d, D, Finset.sum_product, map_sum, Finset.sum_mul, Finset.mul_sum,
          e, AddCircle.fourier_sub]
        exact Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to maps]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← count, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  simp only [K, poly, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    W, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj', expand, Finset.sum_div, w]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma mass {N : ℕ} (h : 0 < N) : (∫ t, W N t ∂μ) = 1 := by
  have aux (i : ℤ) : (∫ t, e i t ∂μ) = if (0 : ℤ) = i then 1 else 0 := by
    simpa [MeasureTheory.ContinuousMap.inner_toLp, L, e] using orth 0 i
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← integral_complex_ofReal]
  simp_rw [← square]
  simp only [K, poly, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  simp only [integral_const_mul, aux]
  simp [band, w, h.ne']

lemma reprT (t : T) : ∃ r : ℝ, (r : T) = t ∧ |r| = ‖t‖ ∧ |r| ≤ 1/2 := by
  let r := AddCircle.equivIco 1 (-(1/2)) t
  have hr : (r.val : T) = t := AddCircle.coe_equivIco
  have h : |r.val| ≤ 1/2 := abs_le.mpr ⟨r.property.1, by linarith [r.property.2]⟩
  refine ⟨r.val, hr, ?_, h⟩
  conv_rhs => rw [← hr]
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using h)).symm

lemma tail {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (N : ℕ) (t : T) (ht : δ ≤ ‖t‖) :
    W N t ≤ (1 / Real.sin (π*δ)) ^ 2 / (N : ℝ) := by
  have hs : 0 < Real.sin (π*δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have lower : 2 * Real.sin (π*δ) ≤ ‖e 1 t - 1‖ := by
    obtain ⟨r, rfl, hr, hr'⟩ := reprT t
    rw [← hr] at ht
    rw [e, AddCircle.fourier_coe_apply,
      show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * r / ↑(1:ℝ) =
        Complex.I * ↑(2*π*r) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, show 2*π*r/2 = π*r by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ π*δ by nlinarith [Real.pi_pos])
      (show π*|r| ≤ π/2 by nlinarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
    cases le_total 0 r with
    | inl hp => rw [abs_of_nonneg hp] at h; exact h.trans (le_abs_self _)
    | inr hp =>
      rw [abs_of_nonpos hp, mul_neg, Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  have geom : D N t * (e 1 t - 1) = e N t - 1 := by
    unfold D
    induction N with
    | zero => simp [e]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ]
      unfold e
      rw [AddCircle.fourier_add]
      ring
  have upper := norm_sub_le (e N t) 1
  rw [waveNorm, norm_one, ← geom, norm_mul] at upper
  have bound : ‖D N t‖ ≤ 1 / Real.sin (π*δ) := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left lower (norm_nonneg (D N t))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound _) (by positivity)

lemma contW (N : ℕ) : Continuous (W N) := by
  unfold W D
  fun_prop

lemma integ {E : Type*} [NormedAddCommGroup E] {g : T → E} (h : Continuous g) :
    Integrable g μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- ana.fourier.fejer.proof. Weighted Fourier polynomials converge in the uniform norm. -/
theorem fejer (f : F) : Tendsto (sigma f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨d, hd, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  let δ := min d (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  let C := (1 / Real.sin (π*δ)) ^ 2
  have small : Tendsto (fun N : ℕ => C / (N : ℝ) * (2*‖f‖)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop).mul_const (2*‖f‖)
  filter_upwards [eventually_gt_atTop 0, small.eventually (gt_mem_nhds (half_pos he))] with N hn hn' x
  let R := C / (N : ℝ) * (2*‖f‖)
  have hW := contW N
  have pos (t : T) : 0 ≤ W N t := by unfold W; positivity
  have estimate (t : T) : ‖(W N t : ℂ) * (f (x-t) - f x)‖ ≤ W N t * (ε/2) + R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos t)]
    by_cases h : ‖t‖ < δ
    · have h' : dist (x-t) x < d := by
        simpa [dist_eq_norm] using h.trans_le (min_le_left d (1/2))
      have ht := hc h'
      rw [dist_eq_norm] at ht
      exact (mul_le_mul_of_nonneg_left ht.le (pos t)).trans
        (le_add_of_nonneg_right (by unfold R C; positivity))
    · apply le_add_of_nonneg_of_le (mul_nonneg (pos t) (half_pos he).le)
      exact mul_le_mul (tail hp (min_le_right _ _) N t (le_of_not_gt h))
        ((norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (x-t), f.norm_coe_le_norm x]))
        (norm_nonneg _) (by positivity)
  rw [dist_comm, dist_eq_norm, ← conv]
  simp_rw [square]
  have id : (∫ t, (W N t : ℂ) * f x ∂μ) = f x := by
    rw [integral_mul_const, integral_complex_ofReal, mass hn, Complex.ofReal_one, one_mul]
  conv_lhs => arg 1; rhs; rw [← id]
  rw [← integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
    (integ (by fun_prop)) (integ (by fun_prop)) estimate).trans_lt ?_)
  rw [integral_add (integ (by fun_prop)) (integrable_const _), integral_mul_const, mass hn,
    integral_const, probReal_univ, one_smul, one_mul]
  change R < ε/2 at hn'
  linarith

end Arche.Lessons.FourierSeries.Fejer
