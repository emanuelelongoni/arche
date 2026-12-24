import Mathlib
import Arche.Lessons.FourierSeries.Fejer

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierSeries.Unique
open Bessel Fejer

/-- ana.fourier.unique.proof-by-averages. Equal coefficients give identical means. -/
theorem averages (f g : F) (h : a f = a g) : f = g := by
  have he : sigma f = sigma g := by unfold sigma; rw [h]
  exact tendsto_nhds_unique (fejer f) (he.symm ▸ fejer g : Tendsto (sigma f) atTop (𝓝 g))

def ZeroModes (u : T → ℂ) := ∀ n : ℤ, (∫ x, e n x * u x ∂μ) = 0

lemma shift (u : T → ℂ) (h : ZeroModes u) (b : T) (z : ℂ) :
    ZeroModes (fun x => z * u (x+b)) := by
  intro n
  rw [← integral_add_right_eq_self _ (-b)]
  simp only [← sub_eq_add_neg, sub_add_cancel, charSub]
  convert congrArg (fun y : ℂ => (e (-n) b * z) * y) (h n) using 1
  · simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · simp

lemma realPart (u : T → ℂ) (hu : Continuous u) (h : ZeroModes u) :
    ZeroModes (fun x => ((u x).re : ℂ)) := by
  intro n
  have hc : (∫ x, e n x * conj (u x) ∂μ) = 0 := by
    have hh := congrArg (starRingEnd ℂ) (h (-n))
    rw [← integral_conj, map_zero] at hh
    simpa only [map_mul, e, AddCircle.fourier_neg, starRingEnd_self_apply] using hh
  simp_rw [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add (integ (by fun_prop)) (integ (by fun_prop)), h n, hc]
  simp

def p (δ : ℝ) (x : T) := 1 + (e 1 x).re - Real.cos (2*π*δ)

lemma cosP (δ : ℝ) (x : T) : p δ x = 1 + Real.cos (2*π*‖x‖) - Real.cos (2*π*δ) := by
  obtain ⟨r, rfl, hr, _⟩ := reprT x
  rw [p, e, AddCircle.fourier_coe_apply, ← hr,
    show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * r / ↑(1:ℝ) =
      ↑(2*π*r) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  cases le_total 0 r with
  | inl h => rw [abs_of_nonneg h]
  | inr h => rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

lemma powers (u : T → ℝ) (hu : Continuous u) (h : ZeroModes (fun x => (u x : ℂ)))
    (δ : ℝ) (k : ℕ) : ZeroModes (fun x => ↑(u x * p δ x ^ k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro n
    let v := fun x => (↑(u x * p δ x ^ k) : ℂ)
    have hv : Continuous v := by unfold v p; fun_prop
    have id (x : T) : e n x * ↑(u x * p δ x ^ (k+1)) =
        (1 - ↑(Real.cos (2*π*δ))) * (e n x * v x) +
        ((e (n+1) x * v x) + (e (n + -1) x * v x))/2 := by
      unfold v p e
      rw [pow_succ, AddCircle.fourier_add, AddCircle.fourier_add, AddCircle.fourier_neg]
      push_cast
      rw [Complex.re_eq_add_conj]
      ring
    simp_rw [id]
    rw [integral_add (integ (by fun_prop)) (integ (by fun_prop)), integral_const_mul,
      integral_div, integral_add (integ (by fun_prop)) (integ (by fun_prop))]
    change _ * (∫ x, e n x * v x ∂μ) + _ = _
    have hz (i : ℤ) : (∫ x, e i x * v x ∂μ) = 0 := ih i
    rw [hz, hz, hz]
    ring

lemma impossible (u : C(T, ℝ)) (hu : 0 < u 0) (h : ZeroModes (fun x => (u x : ℂ))) :
    False := by
  obtain ⟨d, hd, hc⟩ := Metric.continuousAt_iff.mp (u.continuous.continuousAt (x := 0))
    (u 0/2) (by positivity)
  let δ := min (d/2) (1/4)
  have hp : 0 < δ := by unfold δ; positivity
  have h4 : δ ≤ 1/4 := min_le_right _ _
  have near (x : T) (hx : ‖x‖ ≤ δ) : u 0/2 ≤ u x := by
    have hh := hc (x := x) (by rw [dist_zero_right]; linarith [show δ ≤ d/2 from min_le_left _ _])
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  have angle (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1/2) : 2*π*r ∈ Set.Icc (0:ℝ) π :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hδ := angle δ hp.le (by linarith)
  have hhalf := angle (δ/2) (by positivity) (by linarith)
  let q := 1 + Real.cos (2*π*(δ/2)) - Real.cos (2*π*δ)
  have hq : 1 < q := by
    unfold q
    linarith [Real.strictAntiOn_cos hhalf hδ (by nlinarith [Real.pi_pos])]
  let s := Metric.ball (0:T) (δ/2)
  have ms : MeasurableSet s := measurableSet_ball
  have hs : 0 < μ.real s := by
    exact ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 (half_pos hp)).ne' (measure_ne_top _ _)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop
    (mul_pos hs (half_pos hu))).eventually (eventually_gt_atTop ‖u‖) |>.exists
  let A := u 0/2 * q^k
  have lower (x : T) : s.indicator (fun _ => A) x ≤ u x * p δ x ^ k + ‖u‖ := by
    have hx := angle ‖x‖ (norm_nonneg _) (by simpa using
      (AddCircle.norm_le_half_period (p := 1) (x := x) one_ne_zero))
    rw [cosP]
    by_cases hn : ‖x‖ ≤ δ
    · have h1 := Real.strictAntiOn_cos.antitoneOn hx hδ (by gcongr)
      by_cases hi : x ∈ s
      · rw [Set.indicator_of_mem hi]
        have hh : ‖x‖ < δ/2 := by simpa [s] using hi
        apply le_add_of_le_of_nonneg _ (norm_nonneg _)
        exact mul_le_mul (near x hn)
          (pow_le_pow_left₀ (by linarith : 0 ≤ q)
            (by unfold q; linarith [Real.strictAntiOn_cos.antitoneOn hx hhalf (by gcongr)]) k)
          (pow_nonneg (by linarith) _) (by linarith [near x hn])
      · rw [Set.indicator_of_notMem hi]
        exact add_nonneg (mul_nonneg (by linarith [near x hn])
          (pow_nonneg (by linarith) _)) (norm_nonneg _)
    · have hi : x ∉ s := by simp [s]; linarith
      rw [Set.indicator_of_notMem hi]
      have h1 := Real.strictAntiOn_cos.antitoneOn hδ hx (by gcongr; linarith)
      have hb : |1 + Real.cos (2*π*‖x‖) - Real.cos (2*π*δ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (2*π*‖x‖), Real.cos_le_one (2*π*δ)],
          by linarith⟩
      have hh := mul_le_mul (show |u x| ≤ ‖u‖ from u.norm_coe_le_norm x)
        (pow_le_one₀ (abs_nonneg _) hb (n := k)) (by positivity) (norm_nonneg _)
      rw [← abs_pow, ← abs_mul, mul_one] at hh
      linarith [(abs_le.mp hh).1]
  have hz := powers u u.continuous h δ k 0
  simp only [e, AddCircle.fourier_zero, one_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  have pc : Continuous (p δ) := by unfold p; fun_prop
  have bound := integral_mono ((integrable_const A).indicator ms)
    (integ (by fun_prop)) lower
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul,
    integral_add (integ (by fun_prop)) (integrable_const _), hz, integral_const,
    probReal_univ, one_smul, zero_add] at bound
  unfold A at bound
  rw [← mul_assoc] at bound
  exact (not_lt_of_ge bound) hk

/-- ana.fourier.unique.proof-by-peaks. Translate a signed component and test by cosine powers. -/
theorem peaks (f g : F) (h : a f = a g) : f = g := by
  let v := f - g
  have zero : ZeroModes v := by
    intro n
    have he := congrFun h (-n)
    simp only [a, AddCircle.fourierCoeff, neg_neg, smul_eq_mul] at he
    simp only [v, ContinuousMap.sub_apply, mul_sub]
    rw [integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
    exact sub_eq_zero.mpr he
  ext1 b
  by_contra hb
  have nz : v b ≠ 0 := sub_ne_zero.mpr hb
  obtain ⟨z, hz⟩ : ∃ z : ℂ, 0 < (z * v b).re := by
    by_cases hr : (v b).re = 0
    · have hi : (v b).im ≠ 0 := fun h' => nz (Complex.ext hr h')
      rcases lt_or_gt_of_ne hi with h'|h'
      · exact ⟨Complex.I, by simp [h']⟩
      · exact ⟨-Complex.I, by simp [h']⟩
    · rcases lt_or_gt_of_ne hr with h'|h'
      · exact ⟨-1, by simp [h']⟩
      · exact ⟨1, by simp [h']⟩
  exact impossible ⟨fun x => (z * v (x+b)).re, by fun_prop⟩ (by simpa using hz)
    (realPart _ (by fun_prop) (shift _ zero b z))

end Arche.Lessons.FourierSeries.Unique
