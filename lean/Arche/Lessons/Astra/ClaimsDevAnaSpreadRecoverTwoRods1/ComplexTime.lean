import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.ComplexTime
open MeasureTheory
noncomputable section
def F (t : ℂ) (r : ℝ) := Complex.exp (-(r:ℂ)^2/(4*t))

lemma size (t : ℂ) (r : ℝ) :
    ‖F t r‖ = Real.exp (-(r^2/4)*(1/t).re) := by
  rw [F, Complex.norm_exp,show -(r:ℂ)^2/(4*t) = ((-(r^2/4):ℝ):ℂ)*(1/t) by push_cast; ring]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma pos (t : ℂ) (ht : t ≠ 0) : 0 < (1/t).re ↔ 0 < t.re := by
  rw [one_div,Complex.inv_re]
  exact div_pos_iff_of_pos_right (Complex.normSq_pos.mpr ht)

lemma ig (t : ℂ) (x : ℝ) : Integrable (fun y : ℝ => ‖F t (x-y)‖) ↔ 0 < (1/t).re := by
  have e : (fun y : ℝ => ‖F t (x-y)‖) = fun y => Real.exp (-((1/t).re/4) * (x-y)^2) := by
    funext y
    rw [size]
    congr 1
    ring
  rw [e,integrable_comp_sub_left (fun z => Real.exp (-((1/t).re/4) * z^2)) x,
    integrable_exp_neg_mul_sq_iff]
  norm_num
theorem certificate (t : ℂ) (ht : t ≠ 0) :
    (0 < (1/t).re ↔ 0 < t.re) ∧ (∀ r, ‖F t r‖ = Real.exp (-(r^2/4)*(1/t).re)) ∧
    (0 < t.re → ∀ (x : ℝ) (h : ℝ → ℂ), Measurable h → (∃ C : ℝ, ∀ y, ‖h y‖ ≤ C) →
      Integrable (fun y => F t (x-y) * h y)) ∧
    (t.re < 0 → ∀ x : ℝ, ¬ Integrable (fun y => F t (x-y) * 1)) := by
  refine ⟨pos t ht,size t,?_,?_⟩
  · rintro p x h mh ⟨C,hC⟩
    have i := ((ig t x).mpr ((pos t ht).mpr p)).mul_const C
    have c : Continuous (fun y : ℝ => F t (x-y)) := by unfold F; fun_prop
    apply i.mono' (c.measurable.mul mh).aestronglyMeasurable
    filter_upwards with y
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · intro n x i
    simp only [mul_one] at i
    exact n.not_gt ((pos t ht).mp ((ig t x).mp i.norm))
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.ComplexTime
