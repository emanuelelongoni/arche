import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Rabbits

open Filter Finset Metric
open scoped NNReal
noncomputable section

def ρ : ℝ := (Real.sqrt 5 - 1)/2
def f (z : ℂ) := 1 / (1 - z - z^2)

lemma root : 0 < ρ ∧ ρ + ρ^2 = 1 := by
  unfold ρ
  have p := Real.sqrt_nonneg 5
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  constructor <;> nlinarith

variable {F : ℕ → ℝ} (h0 : F 0 = 1) (h1 : F 1 = 1)
  (step : ∀ k, F (k+2) = F (k+1) + F k)

include h0 h1 step in
lemma bounds (n : ℕ) : 0 ≤ F n ∧ F n ≤ 2^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [h0]
  | one => norm_num [h1]
  | more n h k =>
    rw [step, pow_succ, pow_succ]
    rw [pow_succ] at k
    constructor <;> linarith

include h0 h1 step in
lemma converges {C q : ℝ} (bound : ∀ k, F k ≤ C * q^k) {z : ℂ}
    (small : q * ‖z‖ < 1) (hq : 0 ≤ q) :
    Summable (fun k => (F k : ℂ) * z^k) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (mul_nonneg hq (norm_nonneg z)) small).mul_left C) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bounds h0 h1 step n).1,
    norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound n) (by positivity)

include h0 h1 step in
lemma multiply {z s : ℂ} (h : HasSum (fun k => (F k : ℂ) * z^k) s) :
    s * (1 - z - z^2) = 1 := by
  have m := (hasSum_nat_add_iff' 1).mpr h
  have n := (hasSum_nat_add_iff' 2).mpr h
  have e := n.unique (show HasSum (fun k => (F (k+2) : ℂ) * z^(k+2))
      ((s - ∑ i ∈ range 1, (F i : ℂ) * z^i) * z + s * z^2) from
    ((m.mul_right z).add (h.mul_right (z^2))).congr_fun fun k => by
      rw [step, Complex.ofReal_add]
      ring)
  simp [sum_range_succ, h0, h1] at e
  linear_combination e

include h0 h1 step in
lemma localSeries : HasFPowerSeriesAt f
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (F k : ℂ))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1/2 by norm_num)] with z hz
  simp only [mem_ball, dist_zero_right] at hz
  have h := (converges h0 h1 step (C := 1) (q := 2)
    (fun n => by simpa using (bounds h0 h1 step n).2) (z := z) (by linarith)
    (by norm_num)).hasSum
  have e := multiply h0 h1 step h
  have ne : 1 - z - z^2 ≠ 0 := by intro bad; simp [bad] at e
  rw [← eq_div_iff ne] at e
  rw [e] at h
  simpa [f, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h

/- The positive root ρ is on the first singular circle. Cauchy's formula
extends the small series to every strictly smaller closed disc. -/
include h0 h1 step in
lemma series {z : ℂ} (hz : ‖z‖ < ρ) :
    HasSum (fun k => (F k : ℂ) * z^k) (f z) := by
  obtain ⟨r, hr, hρ⟩ := exists_between hz
  have hp := (norm_nonneg z).trans_lt hr
  let R : ℝ≥0 := ⟨r, hp.le⟩
  have hd : DifferentiableOn ℂ f (closedBall 0 (R : ℝ)) := by
    intro w hw
    have h : ‖w‖ < ρ := lt_of_le_of_lt (by simpa using hw : ‖w‖ ≤ (R : ℝ)) hρ
    have ne : 1 - w - w^2 ≠ 0 := by
      intro e
      have eq : w + w^2 = 1 := by linear_combination -e
      have b := norm_add_le w (w^2)
      rw [eq, norm_one, norm_pow] at b
      nlinarith [root.2, norm_nonneg w]
    have dp : DifferentiableAt ℂ (fun u : ℂ => 1 - u - u^2) w := by fun_prop
    exact ((differentiableAt_const (1 : ℂ)).div dp ne).differentiableWithinAt
  have h := hd.hasFPowerSeriesOnBall (show 0 < R from hp)
  rw [h.hasFPowerSeriesAt.eq_formalMultilinearSeries (localSeries h0 h1 step)] at h
  have mem : z ∈ eball (0 : ℂ) R := mem_eball_zero_iff.mpr
    (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < R from hr))
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h.hasSum_sub mem

include h0 h1 step in
lemma upper {q : ℝ} (hq : 1/ρ < q) : ∃ C : ℝ, ∀ k : ℕ, F k ≤ C * q^k := by
  have hp := root.1
  have hq' := (by positivity : 0 < 1/ρ).trans hq
  have hr : ‖((1/q : ℝ) : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ hq', mul_comm]
    exact (div_lt_iff₀ hp).mp hq
  have h := (series h0 h1 step hr).summable.tendsto_atTop_zero
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ h).exists_norm_le
  refine ⟨C, fun k => ?_⟩
  have b := hC _ (Set.mem_range_self k)
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (bounds h0 h1 step k).1, abs_of_pos (by positivity),
    div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at b
  exact b

/- A slower positive geometric bound forces convergence at the pole
itself, contradicting the coefficient identity there. -/
include h0 h1 step in
lemma lower {q : ℝ} (hq : q < 1/ρ) : ¬ ∃ C : ℝ, ∀ k : ℕ, F k ≤ C * q^k := by
  rintro ⟨C, bound⟩
  have pos : 0 < q := by
    have c := bound 0
    have b := bound 1
    rw [h0, pow_zero, mul_one] at c
    rw [h1, pow_one] at b
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C by linarith) h]
  have small : q * ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos root.1]
    exact (lt_div_iff₀ root.1).mp hq
  have e := multiply h0 h1 step (converges h0 h1 step bound small pos.le).hasSum
  have pole : 1 - (ρ : ℂ) - (ρ : ℂ)^2 = 0 := by
    exact_mod_cast (show 1 - ρ - ρ^2 = 0 by linarith [root.2])
  simp [pole] at e

include h0 h1 step in
theorem certificate :
    (∀ z : ℂ, ‖z‖ < ρ → HasSum (fun k => (F k : ℂ) * z^k) (1 / (1 - z - z^2))) ∧
    (∀ q : ℝ, 1/ρ < q → ∃ C : ℝ, ∀ k : ℕ, F k ≤ C * q^k) ∧
    (∀ q : ℝ, q < 1/ρ → ¬ ∃ C : ℝ, ∀ k : ℕ, F k ≤ C * q^k) :=
  ⟨fun _ => series h0 h1 step, fun _ => upper h0 h1 step, fun _ => lower h0 h1 step⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Rabbits
