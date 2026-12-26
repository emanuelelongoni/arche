import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Integral

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- Uniform left-endpoint sums on [0,L]. -/
lemma grid {f : ℝ → ℂ} (hf : Continuous f) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (L/n) • f (j*(L/n))) atTop
      (𝓝 (∫ t in (0:ℝ)..L, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let c := ε / (2*L)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc 0 L))) c hc
  filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_const_div_atTop_nhds_zero_nat L).eventually (gt_mem_nhds hd)] with n hn hδ
  let r := L / (n:ℝ)
  let a := fun k : ℕ => k*r
  have hr : 0 < r := by unfold r; positivity
  have hstep (k : ℕ) : a (k+1) - a k = r := by simp [a, add_mul]
  have h0 : a 0 = 0 := by simp [a]
  have hl : a n = L := by unfold a r; field_simp
  have hi := intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := a)
    (n := n) (μ := volume) fun _ _ => hf.intervalIntegrable _ _
  rw [h0,hl] at hi
  rw [dist_eq_norm,← hi,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  have hbound (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖r • f (a j) - ∫ t in a j..a (j+1), f t‖ ≤ c*r := by
    have hlt : a j < a (j+1) := sub_pos.mp (by rwa [hstep])
    have hleft : 0 ≤ a j := by unfold a; positivity
    have hright : a (j+1) ≤ L := by
      rw [← hl]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hr.le
    have hpart : (∫ t in a j..a (j+1), f (a j) - f t) =
        r • f (a j) - ∫ t in a j..a (j+1), f t := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const,hstep]
    rw [← hpart]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) ?_)
    · rw [hstep,abs_of_pos hr]
    intro t ht
    rw [uIoc_of_le hlt.le] at ht
    rw [← dist_eq_norm]
    refine (hd' _ ⟨hleft,hlt.le.trans hright⟩ _ ⟨hleft.trans ht.1.le,ht.2.trans hright⟩ ?_).le
    rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    exact lt_of_le_of_lt ((sub_le_sub_right ht.2 _).trans_eq (hstep j)) hδ
  refine lt_of_le_of_lt (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh : (n:ℝ)*(c*r) = ε/2 := by unfold c r; field_simp
  linarith

def root (n : ℕ) := Complex.exp (↑(2*π/(n:ℝ)) * Complex.I)
def w (t : ℝ) := Complex.exp (↑t * Complex.I)

lemma primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n := by
  unfold root
  push_cast
  rw [div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp n hn.ne'

lemma angle (j n : ℕ) : root n ^ j = w (j * (2*π/(n:ℝ))) := by
  rw [root,w,← Complex.exp_natCast_mul]
  push_cast
  ring_nf

lemma norm_w (t : ℝ) : ‖w t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma weights (z : ℂ) (t : ℝ) : 1 - z * conj (w t) = (w t - z) / w t := by
  have hn : w t ≠ 0 := Complex.exp_ne_zero _
  have h : w t * conj (w t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_w]
    norm_num
  rw [eq_div_iff hn,sub_mul,one_mul,mul_assoc,mul_comm (conj _),h,mul_one]

lemma parametrize (p : Polynomial ℂ) (z : ℂ) :
    (1/(2*π:ℂ)) * (∫ t in (0:ℝ)..2*π, p.eval (w t) * w t / (w t - z)) =
    (1/(2*π*Complex.I)) * (∮ u in C(0, 1), p.eval u / (u-z)) := by
  have h : (∮ u in C(0, 1), p.eval u / (u-z)) =
      Complex.I * (∫ t in (0:ℝ)..2*π, p.eval (w t) * w t / (w t - z)) := by
    rw [circleIntegral,← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    simp only [deriv_circleMap,circleMap_zero,Complex.ofReal_one,one_mul,smul_eq_mul,w]
    ring
  rw [h,← mul_assoc,← div_div _ _ Complex.I,div_mul_cancel₀ _ Complex.I_ne_zero]

theorem certificate (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∀ n : ℕ, 0 < n → IsPrimitiveRoot (root n) n) ∧
    Tendsto (fun n : ℕ => (1 / (n:ℂ)) * ∑ j ∈ Finset.range n,
      p.eval (root n ^ j) * (1-z^n) / (1 - z * conj (root n ^ j))) atTop
      (𝓝 ((1/(2*π:ℂ)) * (∫ t in (0:ℝ)..2*π, p.eval (w t) * w t / (w t-z)))) ∧
    (1/(2*π:ℂ)) * (∫ t in (0:ℝ)..2*π, p.eval (w t) * w t / (w t-z)) =
    (1/(2*π*Complex.I)) * (∮ u in C(0, 1), p.eval u / (u-z)) := by
  refine ⟨fun _ h => primitive h, ?_, parametrize p z⟩
  let f := fun t => p.eval (w t) * w t / (w t-z)
  have hc : Continuous w := by unfold w; fun_prop
  have hf : Continuous f := by
    apply Continuous.div ((p.continuous.comp hc).mul hc) (hc.sub continuous_const)
    intro t h
    exact hz.ne ((congrArg norm (sub_eq_zero.mp h).symm).trans (norm_w t))
  have g := (grid hf (show 0 < 2*π by positivity)).const_mul (1/(2*π:ℂ))
  have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).const_sub 1).mul g
  rw [sub_zero,one_mul] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  simp only [angle, weights, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [Complex.real_smul]
  push_cast
  rw [div_div_eq_mul_div]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Integral
