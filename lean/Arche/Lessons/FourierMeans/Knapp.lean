import Arche.Lessons.FourierMeans.Shared
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Six fifths is the largest exponent in the restriction theorem for the circle

The circle with its arc length is parametrised by the angle: the integral over `S` is the integral over
`t` in an interval of length `2π` of the values at `(sin t, cos t)`, so that `t = 0` is the highest point.
-/

open MeasureTheory Filter Topology Complex
open scoped SchwartzMap FourierTransform Real

namespace Arche.Lessons.FourierMeans.Knapp
noncomputable section

/-- The point of the circle with the angle `t` from the highest point. -/
def pt (t : ℝ) : Plane := !₂[Real.sin t, Real.cos t]

/-- `e^π e^(-π x²)`, so that `φ(x) = φ₁(x₁) φ₁(x₂)` is `e^(2π) e^(-π |x|²)`. -/
def φ₁ (x : ℝ) : ℂ := (Real.exp π : ℂ) * bell x

/-- `f_δ(x₁, x₂) = δ³ e^(2πi x₂) φ(δ x₁, δ² x₂)`. -/
def test (δ : ℝ) : Plane → ℂ :=
  tensor (fun x => (δ : ℂ) * φ₁ (δ * x))
    fun x => cexp ((2 * π * 1 * x : ℝ) * I) * (((δ ^ 2 : ℝ) : ℂ) * φ₁ (δ ^ 2 * x))

lemma test_eq (δ : ℝ) (x : Plane) : test δ x =
    δ ^ 3 * cexp (2 * π * I * x 1) *
      (cexp (2 * π) * cexp (-π * ((δ * x 0 : ℝ) ^ 2 + (δ ^ 2 * x 1 : ℝ) ^ 2))) := by
  have e : cexp (2 * π) = (Real.exp π : ℂ) * (Real.exp π : ℂ) := by
    rw [ofReal_exp, ← Complex.exp_add]; ring_nf
  rw [e, mul_add, Complex.exp_add]
  simp only [test, tensor, φ₁, bell]
  push_cast
  ring_nf

lemma test_schwartz {δ : ℝ} (hδ : 0 < δ) : ∃ f : 𝓢(Plane, ℂ), ⇑f = test δ := by
  obtain ⟨u, hu⟩ := exists_bell (z := ((δ ^ 2 : ℝ) : ℂ)) (by rw [ofReal_re]; positivity) 0
    (δ * Real.exp π)
  obtain ⟨v, hv⟩ := exists_bell (z := (((δ ^ 2) ^ 2 : ℝ) : ℂ)) (by rw [ofReal_re]; positivity)
    (2 * π * 1) (((δ ^ 2 : ℝ) : ℂ) * Real.exp π)
  obtain ⟨f, hf⟩ := exists_tensor u v
  refine ⟨f, hf.trans ?_⟩
  rw [test]
  congr 1
  · funext x
    have : -(π : ℂ) * ((δ * x : ℝ) : ℂ) ^ 2 = -π * ((δ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 := by
      push_cast; ring
    rw [hu, φ₁, bell, this]; simp; ring
  · funext x
    have : -(π : ℂ) * ((δ ^ 2 * x : ℝ) : ℂ) ^ 2 = -π * (((δ ^ 2) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 := by
      push_cast; ring
    rw [hv, φ₁, bell, this]; ring

/-! ### Step 1 -/

lemma fourier_φ₁ : 𝓕 φ₁ = φ₁ := by
  funext ξ
  have : 𝓕 φ₁ ξ = (Real.exp π : ℂ) * 𝓕 bell ξ := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
    congr 1
    funext x
    simp only [φ₁, Circle.smul_def, smul_eq_mul]
    ring
  rw [this, fourier_bell, φ₁]

/-- `φ̂ ≥ 1` on the square `|η₁|, |η₂| ≤ 1`, one factor at a time. -/
lemma one_le_φ₁ {η : ℝ} (h : |η| ≤ 1) : 1 ≤ ‖φ₁ η‖ := by
  rw [φ₁, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, norm_bell, ← Real.exp_add]
  apply Real.one_le_exp
  have : η ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h
  nlinarith [Real.pi_pos]

/-- `f̂_δ(ξ) = φ̂(ξ₁ / δ, (ξ₂ - 1) / δ²)`. -/
lemma transform {δ : ℝ} (hδ : 0 < δ) (ξ : Plane) :
    𝓕 (test δ) ξ = φ₁ (ξ 0 / δ) * φ₁ ((ξ 1 - 1) / δ ^ 2) := by
  rw [test, fourier_tensor, fourier_stretch _ hδ,
    fourier_shift (fun x => ((δ ^ 2 : ℝ) : ℂ) * φ₁ (δ ^ 2 * x)), fourier_stretch _ (by positivity),
    fourier_φ₁]

/-- On the arc `|s| ≤ δ`, `ξ = (s, √(1 - s²))`, we have `|f̂_δ| ≥ 1`. -/
lemma on_arc {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (hs : |Real.sin t| ≤ δ) (hc : 0 ≤ Real.cos t) :
    1 ≤ ‖𝓕 (test δ) (pt t)‖ := by
  rw [transform hδ, norm_mul]
  refine one_le_mul_of_one_le_of_one_le (one_le_φ₁ ?_) (one_le_φ₁ ?_)
  · rw [abs_div, abs_of_pos hδ, div_le_one hδ]; simpa [pt] using hs
  · have h1 : 1 - Real.cos t ≤ Real.sin t ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t]
    have h2 : Real.sin t ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    rw [abs_div, abs_of_pos (by positivity : 0 < δ ^ 2), div_le_one (by positivity)]
    simp only [pt, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one t, sq_nonneg δ]

/-- The integral over the circle is at least `2δ`: the arc has at least this length. -/
lemma lower {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    2 * δ ≤ ∫ t in (-π)..π, ‖𝓕 (test δ) (pt t)‖ ^ 2 := by
  obtain ⟨f, hf⟩ := test_schwartz h0
  have cont : Continuous fun t => ‖𝓕 (test δ) (pt t)‖ ^ 2 := by
    rw [← hf, ← SchwartzMap.fourier_coe]
    have : Continuous pt := by unfold pt; fun_prop
    exact ((𝓕 f).continuous.comp this).norm.pow 2
  have pi1 : δ ≤ π := h1.le.trans (by linarith [Real.pi_gt_three])
  have h : ∫ _t in (-δ)..δ, (1 : ℝ) ≤ ∫ t in (-δ)..δ, ‖𝓕 (test δ) (pt t)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp) (cont.intervalIntegrable _ _)
      fun t ht => ?_
    have ta : |t| ≤ δ := abs_le.mpr ht
    refine one_le_pow₀ (on_arc h0 (Real.abs_sin_le_abs.trans ta) (Real.cos_nonneg_of_mem_Icc ?_))
    constructor <;> linarith [ht.1, ht.2, Real.pi_gt_three]
  have ext := intervalIntegral.integral_mono_interval (neg_le_neg pi1) (by linarith : -δ ≤ δ) pi1
    (Eventually.of_forall fun t => show 0 ≤ ‖𝓕 (test δ) (pt t)‖ ^ 2 by positivity)
    (cont.intervalIntegrable (-π) π (μ := volume))
  refine le_trans ?_ (h.trans ext)
  simp; linarith

/-! ### Step 2 -/

/-- `‖f_δ‖_p = δ^(3 - 3/p) ‖φ‖_p`. -/
lemma norm_eq {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p) :
    (∫ x, ‖test δ x‖ ^ p) ^ (1 / p) =
      δ ^ (3 - 3 / p) * (∫ x, ‖tensor φ₁ φ₁ x‖ ^ p) ^ (1 / p) := by
  have h0 : 0 ≤ ∫ s, ‖φ₁ s‖ ^ p := by positivity
  have e (x : ℝ) : ‖cexp ((2 * π * 1 * x : ℝ) * I) * (((δ ^ 2 : ℝ) : ℂ) * φ₁ (δ ^ 2 * x))‖ =
      ‖((δ ^ 2 : ℝ) : ℂ) * φ₁ (δ ^ 2 * x)‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [test, integral_norm_tensor, integral_norm_tensor, integral_stretch _ hδ]
  simp_rw [e]
  rw [integral_stretch _ (by positivity : 0 < δ ^ 2), mul_mul_mul_comm,
    Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_mul hδ.le]
  congr 1
  push_cast
  field_simp
  ring

/-- ana.restriction.knapp.proof. If the restriction bound for the circle holds with the exponent `p`
for all Schwartz functions, then `p ≤ 6/5`. -/
theorem knapp {p : ℝ} (hp : 1 ≤ p) (h : ∃ C : ℝ, ∀ f : 𝓢(Plane, ℂ),
    (∫ t in (-π)..π, ‖𝓕 (f : Plane → ℂ) (pt t)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      C * (∫ x, ‖f x‖ ^ p) ^ (1 / p)) : p ≤ 6 / 5 := by
  obtain ⟨C, hC⟩ := h
  set N := (∫ x, ‖tensor φ₁ φ₁ x‖ ^ p) ^ (1 / p)
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → (2 * δ) ^ (1 / 2 : ℝ) ≤ C * N * δ ^ (3 - 3 / p) := by
    intro δ h0 h1
    obtain ⟨f, hf⟩ := test_schwartz h0
    have b := hC f
    rw [hf, norm_eq h0 hp] at b
    calc _ ≤ _ := Real.rpow_le_rpow (by positivity) (lower h0 h1) (by norm_num)
      _ ≤ _ := b
      _ = _ := by ring
  by_contra! hc
  have hpos : 0 < 3 - 3 / p - 1 / 2 := by
    have : 3 / p < 5 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have lim : Tendsto (fun δ : ℝ => C * N * δ ^ (3 - 3 / p - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (C * N)
    rwa [Real.zero_rpow hpos.ne', mul_zero] at this
  have low : ∀ᶠ δ : ℝ in 𝓝[>] 0, (2 : ℝ) ^ (1 / 2 : ℝ) ≤ C * N * δ ^ (3 - 3 / p - 1 / 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have := key δ hδ.1 hδ.2
    rw [Real.mul_rpow zero_le_two hδ.1.le] at this
    rw [Real.rpow_sub hδ.1, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hδ.1 _)]
    exact this
  exact (ge_of_tendsto lim low).not_gt (by positivity)

end
end Arche.Lessons.FourierMeans.Knapp
