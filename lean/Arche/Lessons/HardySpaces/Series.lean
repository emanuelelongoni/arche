import Mathlib
import Arche.Lessons.HardySpaces.Shared

/-! # Coefficients on the circle and power series on the disc -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal Real

namespace Arche.Lessons.HardySpaces.Series
noncomputable section

abbrev A := AddCircle (2 * π)
abbrev e : A ≃ₜ Circle := AddCircle.homeomorphCircle'
abbrev μ : Measure A := AddCircle.haarAddCircle

lemma e_eq (t : A) : e t = AddCircle.toCircle t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    change _ = AddCircle.toCircle (x : AddCircle (2 * π))
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
    rfl

lemma fourier_e (n : ℤ) (t : A) : AddCircle.fourier n t = (e t : ℂ) ^ n := by
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, e_eq, Circle.coe_zpow]

lemma coeff_eq (g : Circle → ℂ) (n : ℤ) : coeff g n = AddCircle.fourierCoeff (g ∘ e) n := by
  rw [coeff, integral_m_add, AddCircle.fourierCoeff]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [fourier_e, smul_eq_mul, Function.comp]
  ring

/-- The monomials are orthogonal. -/
lemma mono (k : ℤ) : ∫ ζ : Circle, (ζ : ℂ) ^ k ∂m = if k = 0 then 1 else 0 := by
  have h := AddCircle.fourierCoeff_fourier (T := 2 * π) k
  have := congrFun h 0
  rw [AddCircle.fourierCoeff] at this
  rw [integral_m_add]
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, fourier_e] at this
  rw [this]
  simp [Pi.single_apply, eq_comm]

/-- Parseval's formula. -/
lemma parseval {g : Circle → ℂ} (hg : MemLp g 2 m) :
    HasSum (fun n => ‖coeff g n‖ ^ 2) (∫ ζ, ‖g ζ‖ ^ 2 ∂m) := by
  have h : MemLp (g ∘ e) 2 μ := hg.comp_measurePreserving mpCircle
  have H := AddCircle.hasSum_sq_fourierCoeff h.toLp
  rw [integral_m_add]
  convert H using 1
  · ext n; rw [coeff_eq, AddCircle.fourierCoeff_congr_ae h.coeFn_toLp]
  · refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with t ht
    rw [ht]; rfl

lemma cont_zpow (n : ℤ) : Continuous fun ζ : Circle => (ζ : ℂ) ^ n := by
  have : (fun ζ : Circle => (ζ : ℂ) ^ n) = fun ζ => ((ζ ^ n : Circle) : ℂ) := by
    ext ζ; exact (Circle.coe_zpow ζ n).symm
  rw [this]; fun_prop

lemma norm_zpow (ζ : Circle) (n : ℤ) : ‖(ζ : ℂ) ^ n‖ = 1 := by simp

/-- A series that converges absolutely on the circle is integrated term by term. -/
lemma coeff_series {b : ℤ → ℂ} {g : Circle → ℂ} (hb : Summable fun n => ‖b n‖)
    (hg : ∀ ζ : Circle, HasSum (fun n => b n * (ζ : ℂ) ^ n) (g ζ)) (n : ℤ) : coeff g n = b n := by
  have h := hasSum_integral_of_summable_integral_norm (μ := m)
    (F := fun k (ζ : Circle) => b k * (ζ : ℂ) ^ k * (ζ : ℂ) ^ (-n))
    (fun k => cont_int ((continuous_const.mul (cont_zpow k)).mul (cont_zpow (-n))))
    (by simpa using hb)
  have H : ∀ k, ∫ ζ : Circle, b k * (ζ : ℂ) ^ k * (ζ : ℂ) ^ (-n) ∂m = if k = n then b n else 0 := by
    intro k
    have : ∀ ζ : Circle, b k * (ζ : ℂ) ^ k * (ζ : ℂ) ^ (-n) = b k * (ζ : ℂ) ^ (k - n) := fun ζ => by
      rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero ζ), sub_eq_add_neg]
    simp_rw [this]
    rw [integral_const_mul, mono]
    by_cases hk : k = n
    · simp [hk]
    · simp [hk, sub_eq_zero]
  simp_rw [H] at h
  have h2 := h.unique (hasSum_ite_eq n (b n))
  rw [← h2, coeff]
  exact integral_congr_ae (ae_of_all _ fun ζ => by
    simp only [← ((hg ζ).mul_right ((ζ : ℂ) ^ (-n))).tsum_eq])

/-- A sequence, continued by `0` to the negative integers. -/
def up (b : ℕ → ℂ) (n : ℤ) : ℂ := if 0 ≤ n then b n.toNat else 0

@[simp] lemma up_nat (b : ℕ → ℂ) (n : ℕ) : up b n = b n := by simp [up]
lemma up_neg (b : ℕ → ℂ) {n : ℤ} (h : n < 0) : up b n = 0 := by simp [up, h.not_ge]

lemma up_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {F : ℤ → E} {s : E}
    (h : ∀ n < 0, F n = 0) : HasSum (fun n : ℕ => F n) s ↔ HasSum F s :=
  Function.Injective.hasSum_iff (f := F) Nat.cast_injective fun n hn => h n (by
    by_contra c
    exact hn ⟨n.toNat, by simpa using not_lt.mp c⟩)

/-- The Taylor coefficients at `0`. -/
def tc (f : ℂ → ℂ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0

lemma tc_sum {f : ℂ → ℂ} {ρ : ℝ} (hf : DifferentiableOn ℂ f (ball 0 ρ)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) : HasSum (fun n => tc f n * z ^ n) (f z) := by
  have := Complex.hasSum_taylorSeries_on_ball hf hz
  convert this using 2 with n
  simp [tc]; ring

variable {f : ℂ → ℂ} {b : ℕ → ℂ} {ρ r : ℝ}

lemma abs_sum (h : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n => b n * z ^ n) (f z)) (h0 : 0 ≤ r)
    (hr : r < ρ) : Summable fun n => ‖b n‖ * r ^ n := by
  have := (h r (by simpa [abs_of_nonneg h0] using hr)).summable.norm
  simpa [abs_of_nonneg h0] using this

lemma circ_sum (h : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n => b n * z ^ n) (f z)) (h0 : 0 ≤ r)
    (hr : r < ρ) (ζ : Circle) :
    HasSum (fun n : ℤ => up (fun n => b n * r ^ n) n * (ζ : ℂ) ^ n) (dil f r ζ) := by
  rw [← up_sum fun n hn => by rw [up_neg _ hn, zero_mul]]
  refine (h (r * ζ) (by simpa [abs_of_nonneg h0] using hr)).congr_fun fun n => ?_
  simp; ring

/-- The coefficients of `f_r`. -/
lemma coeff_dil (h : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n => b n * z ^ n) (f z)) (h0 : 0 ≤ r)
    (hr : r < ρ) (n : ℤ) : coeff (dil f r) n = up (fun n => b n * r ^ n) n := by
  refine coeff_series ?_ (circ_sum h h0 hr) n
  refine ((up_sum fun n hn => by rw [up_neg _ hn, norm_zero]).mp ?_).summable (a := ∑' n, ‖b n‖ * r ^ n)
  simpa [abs_of_nonneg h0] using (abs_sum h h0 hr).hasSum

/-- `∫ |f_r|² dm = ∑ |b_n|² r^(2n)`. -/
lemma square_mean (h : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n => b n * z ^ n) (f z)) (h0 : 0 ≤ r)
    (hr : r < ρ) (c : Continuous (dil f r)) :
    HasSum (fun n => ‖b n‖ ^ 2 * r ^ (2 * n)) (∫ ζ, ‖dil f r ζ‖ ^ 2 ∂m) := by
  have H := parseval (c.memLp_of_hasCompactSupport (μ := m) (p := 2)
    (HasCompactSupport.of_compactSpace _))
  simp_rw [coeff_dil h h0 hr] at H
  rw [← up_sum fun n hn => by rw [up_neg _ hn]; simp] at H
  convert H using 2 with n
  simp [abs_of_nonneg h0, mul_pow, ← pow_mul, mul_comm]

end
end Arche.Lessons.HardySpaces.Series
