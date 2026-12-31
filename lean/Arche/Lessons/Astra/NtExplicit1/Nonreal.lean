import Arche.Lessons.ExplicitFormula.RiemannHypothesis

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.Nonreal

open Set Complex MeasureTheory
open Arche.Lessons.ExplicitFormula.Zeros Arche.Lessons.ExplicitFormula.Growth

lemma nonreal {ρ : ℂ} (h : ρ ∈ strip) : ρ.im ≠ 0 := by
  obtain ⟨hz,hp,hl⟩ := h
  intro hi
  have one : ρ ≠ 1 := by rintro rfl; simp at hl
  have bound : ∀ x, |b 1 x| ≤ 1/2 := by
    intro x
    rw [b,bernoulliFun_one,abs_le]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have est : ‖F 1 ρ‖ ≤ 1/2 * (1/ρ.re) := by
    have hg := (integrableOn_Ioi_rpow_of_lt
      (show -ρ.re - (1:ℕ) < -1 by push_cast; linarith) one_pos).const_mul (1/2 : ℝ)
    apply (norm_integral_le_of_norm_le hg _).trans_eq
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by push_cast; linarith) one_pos]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using norms bound hx
  rw [zetaEq one,Z,phiEq 0 (by simp; exact hp),show E 0 ρ = F 1 ρ by simp [E,P,Q]] at hz
  have eq := congrArg Complex.re (sub_eq_zero.mp hz)
  have he : (ρ / (ρ - 1)).re = ρ.re / (ρ.re - 1) := by
    have hr : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hr,← ofReal_one,← ofReal_sub,← ofReal_div,ofReal_re,ofReal_re]
  rw [sub_re,he,mul_re,hi] at eq
  norm_num at eq
  have neg := div_neg_of_pos_of_neg hp (sub_neg.mpr hl)
  have low := (abs_le.mp ((abs_re_le_norm _).trans est)).1
  have m := mul_le_mul_of_nonneg_left low hp.le
  have aux : ρ.re * -(1/2 * (1/ρ.re)) = -1/2 := by field_simp
  linarith

end Arche.Lessons.Astra.NtExplicit1.Nonreal
