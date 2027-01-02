import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
import TauCeti.Analysis.Complex.ModularForms.LevelOne.ModularInvariantBound

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Cusp
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open TauCeti.ModularForm

variable {p : ℕ}

lemma lower (h : PrimeData p) : 11 ≤ p := by
  have := h.large
  have := h.mod
  omega

lemma exponential (h : PrimeData p) : 20000 < Real.exp (π * Real.sqrt p) := by
  have hs : (33/10:ℝ) < Real.sqrt p := by
    have hh : (11:ℝ) ≤ p := by exact_mod_cast lower h
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p:ℝ)]
  have he : 10 < π * Real.sqrt p := by
    nlinarith [Real.pi_gt_three, Real.pi_gt_d2]
  have h1 : (27/10:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (20000:ℝ) < (27/10:ℝ)^10 := by norm_num
    _ < (Real.exp 1)^10 := by gcongr
    _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
    _ < _ := Real.exp_lt_exp.mpr he

lemma q_inv (p : ℕ) :
    (Function.Periodic.qParam 1 (om p))⁻¹ = -(Real.exp (π * Real.sqrt p) : ℂ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_neg]
  have he : -(2 * (π:ℂ) * Complex.I * om p / (↑(1:ℝ):ℂ)) =
      (π:ℂ) * Real.sqrt p + -(π:ℂ) * Complex.I := by
    rw [Complex.ofReal_one, om, delta]
    linear_combination -(π:ℂ) * (Real.sqrt p:ℂ) * Complex.I_sq
  rw [he, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_exp,
    Complex.ofReal_mul]
  simp

/-- The uniform estimate 2114.567 for |j - 1/q| suffices with room to spare. -/
theorem bound (h : PrimeData p) {n : ℤ} (hj : j (tau p h) = (n:ℂ)) : (n:ℝ) < -15^3 := by
  have hτ : Real.sqrt 3 / 2 ≤ (tau p h).im := by
    have hh : (3:ℝ) ≤ p := by exact_mod_cast h.large.le
    change _ ≤ (om p).im
    simp [om, delta, Complex.div_ofNat_im]
    gcongr
  have hc := norm_j_sub_inv_qParam_le hτ
  rw [hj, show ((tau p h) : ℂ) = om p from rfl, q_inv, sub_neg_eq_add, ← Complex.ofReal_intCast,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hc
  linarith [(abs_le.mp hc).2, exponential h]
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Cusp

