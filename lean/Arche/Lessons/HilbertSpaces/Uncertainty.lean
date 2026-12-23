import Mathlib

namespace Arche.Lessons.HilbertSpaces.Uncertainty
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

private lemma boundary {F : ℝ → ℝ} (hi : Integrable F) {c : ℝ}
    (h : Tendsto (fun x => x * F x) atTop (𝓝 c)) : c = 0 := by
  by_contra hc
  have p := half_pos (abs_pos.mpr hc)
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (h.abs.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr hc)))))
  apply not_integrableOn_Ioi_inv (a := a)
  apply (hi.norm.div_const (|c|/2)).integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨px, hle⟩ := ha x hx.le
  simp only [abs_mul, abs_of_pos px] at hle
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos px, Real.norm_eq_abs, inv_le_iff_one_le_mul₀ px,
    mul_comm _ x, ← mul_div_assoc, le_div_iff₀ p, one_mul]
  exact hle.le

private lemma identity {f d : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hf : MemLp f 2) (hx : MemLp (fun x : ℝ => x • f x) 2) (hp : MemLp d 2) :
    (∫ x, ‖f x‖^2) = -2 * ∫ x, ⟪x • f x, d x⟫ := by
  let g := fun x : ℝ => x * ‖f x‖^2
  let D := fun x : ℝ => ‖f x‖^2 + 2 * ⟪x • f x, d x⟫
  have der (x) : HasDerivAt g (D x) x := by
    simpa only [Pi.mul_def, g, D, real_inner_smul_left, one_mul, mul_left_comm] using
      (hasDerivAt_id' x).mul (hd x).norm_sq
  have sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have cross : Integrable (fun x : ℝ => ⟪x • f x, d x⟫) :=
    (hx.norm.integrable_mul hp.norm).mono'
      (hx.aestronglyMeasurable.inner hp.aestronglyMeasurable) (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have di : Integrable D := sq.add (cross.const_mul 2)
  have top := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => der x) di.integrableOn
  have bot := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => der x) di.integrableOn
  have t := boundary sq top
  have b := boundary (sq.comp_neg) (show Tendsto (fun x => x * ‖f (-x)‖^2)
      atTop (𝓝 (-limUnder atBot g)) by
    simpa [g, Function.comp_def] using (bot.comp tendsto_neg_atTop_atBot).neg)
  have e := integral_of_hasDerivAt_of_tendsto der di bot top
  rw [t, neg_eq_zero.mp b, sub_zero] at e
  unfold D at e
  rw [integral_add sq (cross.const_mul 2), integral_const_mul] at e
  linarith

/-- ana.hilbert.uncertainty.proof, steps 1 and 2. -/
theorem inequality {f d : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hf : MemLp f 2) (hx : MemLp (fun x : ℝ => x • f x) 2) (hp : MemLp d 2) :
    (∫ x, ‖f x‖^2) ≤ 2 * Real.sqrt (∫ x : ℝ, x^2 * ‖f x‖^2) *
      Real.sqrt (∫ x, ‖d x‖^2) := by
  rw [identity hd hf hx hp, mul_assoc]
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hx.norm : MemLp (fun x : ℝ => ‖x • f x‖) (ENNReal.ofReal 2))
      (by simpa using hp.norm : MemLp (fun x => ‖d x‖) (ENNReal.ofReal 2))
  have b := norm_integral_le_of_norm_le (hx.norm.integrable_mul hp.norm)
    (f := fun x : ℝ => ⟪x • f x, d x⟫) (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have h := b.trans cs
  simp only [Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow,
    norm_smul, mul_pow, sq_abs] at h
  linarith [neg_le_abs (∫ x : ℝ, ⟪x • f x, d x⟫)]

noncomputable def G (x : ℝ) : ℂ := Real.exp (-x^2/2)

/-- ana.hilbert.uncertainty.proof, step 3. -/
theorem gaussian :
    (∫ x, ‖G x‖^2) = 2 * Real.sqrt (∫ x : ℝ, x^2 * ‖G x‖^2) *
      Real.sqrt (∫ x, ‖deriv G x‖^2) := by
  have hd (x : ℝ) : HasDerivAt G (-(x • G x)) x := by
    have e := (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.ofReal_comp
    convert e using 1
    · rfl
    · simp [G, Complex.real_smul]; ring
  have normG (x) : ‖G x‖^2 = Real.exp (-1 * x^2) := by
    simp only [G, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have cont : Continuous G := by unfold G; fun_prop
  have hf : MemLp G 2 := by
    rw [memLp_two_iff_integrable_sq_norm cont.aestronglyMeasurable]
    simpa only [normG] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hx : MemLp (fun x : ℝ => x • G x) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (continuous_id.smul cont).aestronglyMeasurable).mpr
    change Integrable (fun x : ℝ => ‖x • G x‖^2)
    simpa [norm_smul, mul_pow, normG, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1) (by norm_num : (-1:ℝ) < 2)
  have e := identity hd hf hx hx.neg
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, integral_neg] at e
  simp only [(hd _).deriv, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [mul_assoc, Real.mul_self_sqrt (integral_nonneg fun x => by positivity)]
  linarith

/-- ana.hilbert.uncertainty.proof. The stated C¹ inequality and its equality case. -/
theorem heisenberg (f : ℝ → ℂ) (h : ContDiff ℝ 1 f) (hf : MemLp f 2)
    (hx : MemLp (fun x : ℝ => x • f x) 2) (hp : MemLp (deriv f) 2) :
    (∫ x, ‖f x‖^2) ≤ 2 * Real.sqrt (∫ x : ℝ, x^2 * ‖f x‖^2) *
      Real.sqrt (∫ x, ‖deriv f x‖^2) ∧
    (∫ x, ‖G x‖^2) = 2 * Real.sqrt (∫ x : ℝ, x^2 * ‖G x‖^2) *
      Real.sqrt (∫ x, ‖deriv G x‖^2) :=
  ⟨inequality (fun x => (h.differentiable one_ne_zero x).hasDerivAt) hf hx hp, gaussian⟩
end Arche.Lessons.HilbertSpaces.Uncertainty
