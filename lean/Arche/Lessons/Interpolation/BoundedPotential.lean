import Arche.Lessons.Interpolation.Lorentz
import Arche.Lessons.Interpolation.WeakInclusions
import Arche.Lessons.Interpolation.HardyLittlewoodSobolev

open MeasureTheory Measure Filter Set Metric Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.BoundedPotential
open SharedB Defs HardyLittlewoodSobolev

variable {n : ℕ} {α : ℝ}

/-- The size of the kernel around `x` in the weak space, by the example for powers of the
distance and the invariance of the measure. -/
lemma kernel_weak (h0 : 0 < α) (hn : α < n) (x : Space n) :
    weakSize (n / (n - α)) (fun y => ((‖x - y‖ ^ (α - n) : ℝ) : ℂ)) volume =
      volume (ball (0 : Space n) 1) ^ (1 / ((n : ℝ) / (n - α))) := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have d0 : 0 < n - α := by linarith
  have p1 : 1 ≤ (n : ℝ) / (n - α) := by rw [one_le_div d0]; linarith
  have ex := (WeakInclusions.power_example p1 (by exact_mod_cast n0 : 0 < n)).2.1
  rw [← ex]
  have e : -(n : ℝ) / (n / (n - α)) = α - n := by field_simp; ring
  simp only [weakSize, distribution, e]
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  congr 2
  have m : MeasurableSet {z : Space n | t < ‖‖z‖ ^ (α - n)‖} :=
    measurableSet_lt measurable_const (measurable_norm.pow_const _).norm
  rw [← (measurePreserving_sub_left volume x).measure_preimage m.nullMeasurableSet]
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq, Complex.norm_real]

/-- Step 1. Part (a): the kernel lies in the space dual to the Lorentz space. -/
lemma bounded (h0 : 0 < α) (hn : α < n) {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfin : lorentzSize (n / α) f volume ≠ ∞) (x : Space n) :
    size α f x ≤ .ofReal (n / α) * volume (ball (0 : Space n) 1) ^ (1 / ((n : ℝ) / (n - α))) *
      lorentzSize (n / α) f volume := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have d0 : 0 < n - α := by linarith
  have cj : 1 / ((n : ℝ) / α) + 1 / (n / (n - α)) = 1 := by field_simp; ring
  let g := fun y : Space n => ((‖x - y‖ ^ (α - n) : ℝ) : ℂ)
  have mg : AEStronglyMeasurable g volume := (Complex.measurable_ofReal.comp
    ((kernel_measurable _).comp measurable_prodMk_left)).aestronglyMeasurable
  have norm : testSize (n / (n - α)) g volume ≤
      .ofReal (n / α) * volume (ball (0 : Space n) 1) ^ (1 / ((n : ℝ) / (n - α))) := by
    rw [← kernel_weak h0 hn x]
    have p1 : 1 < (n : ℝ) / (n - α) := by rw [one_lt_div d0]; linarith
    exact ((WeakInclusions.weakInclusions (𝕜 := ℂ) (E := ℂ) volume p1.le).2.1 (n / α) p1
      (by rw [add_comm]; exact cj) g mg).2.2.1
  have pair := Lorentz.pairing_le (by positivity) cj hf mg hfin
  refine (le_of_eq ?_).trans (pair.trans (mul_le_mul_left norm _))
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, ← ofReal_norm (g y), Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The function of part (b). -/
def spike (α : ℝ) (y : Space n) : ℝ :=
  if 0 < ‖y‖ ∧ ‖y‖ < 1 / 2 then ‖y‖ ^ (-α) / Real.log (1 / ‖y‖) else 0

lemma log_pos {r : ℝ} (h : 0 < r) (h' : r < 1 / 2) : 0 < Real.log (1 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ h]; linarith)

lemma spike_nonneg (y : Space n) : 0 ≤ spike α y := by
  unfold spike
  split_ifs with h
  · exact div_nonneg (by positivity) (log_pos h.1 h.2).le
  · exact le_rfl

lemma spike_meas : Measurable (spike (n := n) α) := by
  have m : Measurable fun y : Space n => ‖y‖ := measurable_norm
  have ms : MeasurableSet {y : Space n | 0 < ‖y‖ ∧ ‖y‖ < 1 / 2} :=
    m measurableSet_Ioo
  exact Measurable.ite ms ((m.pow_const _).div
    (Real.measurable_log.comp (measurable_const.div m))) measurable_const

/-- The substitution `s = ln (1 / r)`. -/
lemma substitution (β : ℝ) :
    ∫⁻ r in Ioo (0 : ℝ) (1 / 2), .ofReal (r⁻¹ * Real.log (1 / r) ^ (-β)) =
      ∫⁻ s in Ioi (Real.log 2), .ofReal (s ^ (-β)) := by
  have im : (fun s => Real.exp (-s)) '' Ioi (Real.log 2) = Ioo 0 (1 / 2) := by
    ext r; constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      have hs : Real.log 2 < s := hs
      have := Real.exp_lt_exp.mpr (neg_lt_neg hs)
      rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← one_div] at this
    · intro hr
      refine ⟨-Real.log r, ?_, by simp [Real.exp_log hr.1]⟩
      have := Real.log_lt_log hr.1 hr.2
      rw [one_div, Real.log_inv] at this
      exact mem_Ioi.mpr (by linarith)
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun s => -Real.exp (-s))
    (fun s _ => by simpa using ((hasDerivAt_neg s).exp).hasDerivWithinAt)
    (fun a _ b _ h => neg_injective (Real.exp_injective h))]
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos (Real.exp_pos _), one_div,
    ← Real.exp_neg, neg_neg, Real.log_exp, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- An integral of a function of the distance with the critical power, in polar coordinates. -/
lemma radial (hn : 0 < n) (β : ℝ) :
    ∫⁻ y : Space n, (if 0 < ‖y‖ ∧ ‖y‖ < 1 / 2 then
      .ofReal (‖y‖ ^ (-(n : ℝ)) * Real.log (1 / ‖y‖) ^ (-β)) else 0) =
      n * volume (ball (0 : Space n) 1) * ∫⁻ s in Ioi (Real.log 2), .ofReal (s ^ (-β)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have m : Measurable fun r : ℝ => if 0 < r ∧ r < 1 / 2 then
      ENNReal.ofReal (r ^ (-(n : ℝ)) * Real.log (1 / r) ^ (-β)) else 0 :=
    Measurable.ite measurableSet_Ioo ((measurable_id.pow_const _).mul
      ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const _)).ennreal_ofReal
      measurable_const
  rw [TauCeti.lintegral_fun_norm_addHaar (E := Space n) (μ := volume) m, finrank_euclideanSpace_fin,
    ← substitution]
  congr 1
  have inter : Ioo (0 : ℝ) (1 / 2) ∩ Ioi 0 = Ioo 0 (1 / 2) := inter_eq_left.mpr fun r hr => hr.1
  rw [← inter, ← restrict_restrict measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have r0 : 0 < r := hr
  by_cases h : 0 < r ∧ r < 1 / 2
  · rw [indicator_of_mem (show r ∈ Ioo 0 (1 / 2) from h), ite_eq_left h,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_add r0, Nat.cast_pred hn,
      show (n : ℝ) - 1 + -n = -1 by ring, Real.rpow_neg_one]
  · rw [indicator_of_notMem (show r ∉ Ioo 0 (1 / 2) from h), ite_eq_right h, mul_zero]

/-- Step 2. The function lies in `L ^ p`. -/
lemma spike_mem (h0 : 0 < α) (hn : α < n) :
    MemLp (fun y : Space n => ((spike α y : ℝ) : ℂ)) (.ofReal (n / α)) volume := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have p1 : 1 < n / α := (one_lt_div h0).mpr hn
  have p0 : 0 < n / α := by positivity
  have m : AEStronglyMeasurable (fun y : Space n => ((spike α y : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp spike_meas).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr p0).ne', norm_eq p0 m]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have e (y : Space n) : ‖((spike α y : ℝ) : ℂ)‖ₑ ^ ((n : ℝ) / α) =
      if 0 < ‖y‖ ∧ ‖y‖ < 1 / 2 then
        .ofReal (‖y‖ ^ (-(n : ℝ)) * Real.log (1 / ‖y‖) ^ (-(n / α))) else 0 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (spike_nonneg y),
      ENNReal.ofReal_rpow_of_nonneg (spike_nonneg y) p0.le, spike]
    split_ifs with h
    · have l0 := log_pos h.1 h.2
      rw [Real.div_rpow (by positivity) l0.le, ← Real.rpow_mul h.1.le, div_eq_mul_inv,
        ← Real.rpow_neg l0.le]
      congr 3; field_simp
    · rw [Real.zero_rpow p0.ne', ENNReal.ofReal_zero]
  simp only [e]
  rw [radial (by exact_mod_cast n0)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) measure_ball_lt_top) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by linarith) (Real.log_pos one_lt_two))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      Real.rpow_nonneg ((Real.log_pos one_lt_two).trans hs).le _)]
  exact ENNReal.ofReal_lt_top

/-- Step 3. The potential at the origin is infinite. -/
lemma origin (h0 : 0 < α) (hn : α < n) :
    size α (fun y : Space n => ((spike α y : ℝ) : ℂ)) 0 = ∞ := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have e (y : Space n) : ‖((spike α y : ℝ) : ℂ)‖ₑ * .ofReal (‖0 - y‖ ^ (α - n)) =
      if 0 < ‖y‖ ∧ ‖y‖ < 1 / 2 then
        .ofReal (‖y‖ ^ (-(n : ℝ)) * Real.log (1 / ‖y‖) ^ (-(1 : ℝ))) else 0 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (spike_nonneg y), zero_sub, norm_neg,
      ← ENNReal.ofReal_mul (spike_nonneg y), spike]
    split_ifs with h
    · rw [Real.rpow_neg_one, div_mul_eq_mul_div, ← Real.rpow_add h.1, div_eq_mul_inv]
      congr 3; ring
    · rw [zero_mul, ENNReal.ofReal_zero]
  simp only [size, e]
  rw [radial (by exact_mod_cast n0)]
  have inf : ∫⁻ s in Ioi (Real.log 2), .ofReal (s ^ (-(1 : ℝ))) = ∞ := by
    simp only [Real.rpow_neg_one]
    by_contra h
    refine not_integrableOn_Ioi_inv (a := Real.log 2) ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      inv_nonneg.mpr ((Real.log_pos one_lt_two).trans hs).le)]
    exact lt_top_iff_ne_top.mpr h
  rw [inf]
  exact ENNReal.mul_top (mul_ne_zero (by exact_mod_cast n0.ne') (ball_pos 0 one_pos))

/-- Step 3. By Fatou's lemma the potential is large in a whole ball around the origin. -/
lemma large (h0 : 0 < α) (hn : α < n) (N : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ ball (0 : Space n) ε,
      .ofReal N < size α (fun y : Space n => ((spike α y : ℝ) : ℂ)) x := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast n0⟩⟩
  set f := fun y : Space n => ((spike α y : ℝ) : ℂ) with hf
  suffices H : ∀ᶠ x in 𝓝 (0 : Space n), .ofReal N < size α f x from Metric.eventually_nhds_iff_ball.mp H
  by_contra h
  have often : ∃ᶠ x in 𝓝 (0 : Space n), ¬ .ofReal N < size α f x := not_eventually.mp h
  obtain ⟨x, hx, small⟩ := exists_seq_forall_of_frequently often
  have m (j : ℕ) : Measurable fun y => ‖f y‖ₑ * ENNReal.ofReal (‖x j - y‖ ^ (α - n)) :=
    (Complex.measurable_ofReal.comp spike_meas).eNorm.mul
      ((kernel_measurable _).comp measurable_prodMk_left).ennreal_ofReal
  have ne : ∀ᵐ y : Space n, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have lim : ∀ᵐ y : Space n, ‖f y‖ₑ * .ofReal (‖0 - y‖ ^ (α - n)) =
      liminf (fun j => ‖f y‖ₑ * .ofReal (‖x j - y‖ ^ (α - n))) atTop := by
    filter_upwards [ne] with y hy
    refine (Tendsto.liminf_eq ?_).symm
    refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (.inr eNorm_ne_top)
    exact (hx.sub_const y).norm.rpow_const (.inl (by simpa using hy))
  have := origin (n := n) h0 hn
  rw [size, lintegral_congr_ae lim] at this
  have fatou := lintegral_liminf_le (μ := volume) (u := atTop) m
  rw [this] at fatou
  have up : liminf (fun j => ∫⁻ y, ‖f y‖ₑ * .ofReal (‖x j - y‖ ^ (α - n))) atTop ≤ .ofReal N :=
    liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨j, hj⟩ := hb.exists
      exact hj.trans (not_lt.mp (small j))
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (fatou.trans up))

/-- The function is integrable, so its potential is finite almost everywhere. -/
lemma finite_ae (h0 : 0 < α) (hn : α < n) :
    ∀ᵐ x, Integrable fun y : Space n =>
      ((spike α y : ℝ) : ℂ) / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ) := by
  have p1 : 1 < n / α := (one_lt_div h0).mpr hn
  have on := (spike_mem h0 hn).restrict (ball 0 (1 / 2))
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) (1 / 2))) :=
    ⟨by rw [restrict_apply_univ]; exact measure_ball_lt_top⟩
  have on1 := on.mono_exponent (p := 1) (by simpa using ENNReal.ofReal_le_ofReal p1.le)
  have full : MemLp (fun y : Space n => ((spike α y : ℝ) : ℂ)) 1 volume := by
    rw [memLp_one_iff_integrable] at on1 ⊢
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).mp on1
    by_contra h
    refine hy ?_
    have : ¬ (0 < ‖y‖ ∧ ‖y‖ < 1 / 2) := fun k => h (mem_ball_zero_iff.mpr k.2)
    simp only [spike, ite_eq_right this, Complex.ofReal_zero]
  obtain ⟨C, hC⟩ := (HardyLittlewoodSobolev.certificate h0 hn).2
  exact (hC _ full).1

/-- x.ana.interpolation.bounded-potential.solution. (a) The potential of a function in the Lorentz
space `L^{p,1}` is bounded, with a constant chosen before the function. (b) For some `f ≥ 0` in
`L ^ p` the potential exceeds every bound on a set of positive measure, both as an integral with
values in `[0,∞]` and as the function defined almost everywhere. -/
theorem certificate (h0 : 0 < α) (hn : α < n) :
    (∃ C : NNReal, ∀ f : Space n → ℂ, AEStronglyMeasurable f volume →
      lorentzSize (n / α) f volume < ∞ → ∀ x,
        Integrable (fun y => f y / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)) ∧
        ‖potential α f x‖ₑ ≤ C * lorentzSize (n / α) f volume) ∧
    ∃ f : Space n → ℝ, (∀ y, 0 ≤ f y) ∧ Measurable f ∧
      MemLp (fun y => (f y : ℂ)) (.ofReal (n / α)) volume ∧
      (∀ᵐ x, Integrable fun y => (f y : ℂ) / ((‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ)) ∧
      ∀ N : ℝ, 0 < volume {x | .ofReal N < ∫⁻ y, .ofReal (f y / ‖x - y‖ ^ ((n : ℝ) - α))} ∧
        0 < volume {x | N < ‖potential α (fun y => (f y : ℂ)) x‖} := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  constructor
  · have ct : ENNReal.ofReal (n / α) *
        volume (ball (0 : Space n) 1) ^ (1 / ((n : ℝ) / (n - α))) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (one_div_nonneg.mpr (div_nonneg n0.le (by linarith))) (ball_top 0 1))
    refine ⟨(ENNReal.ofReal (n / α) *
      volume (ball (0 : Space n) 1) ^ (1 / ((n : ℝ) / (n - α)))).toNNReal, fun f hf hfin x => ?_⟩
    have b := bounded h0 hn hf hfin.ne x
    rw [← ENNReal.coe_toNNReal ct] at b
    exact ⟨integrable_of_size hf (b.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)),
      (potential_le α f x).trans b⟩
  · refine ⟨spike α, spike_nonneg, spike_meas, spike_mem h0 hn, finite_ae h0 hn, fun N => ?_⟩
    obtain ⟨ε, hε, hl⟩ := large h0 hn N
    have ballpos : 0 < volume (ball (0 : Space n) ε) := measure_ball_pos _ _ hε
    have eq (x : Space n) : ∫⁻ y, .ofReal (spike α y / ‖x - y‖ ^ ((n : ℝ) - α)) =
        size α (fun y : Space n => ((spike α y : ℝ) : ℂ)) x := by
      refine lintegral_congr fun y => ?_
      rw [← term_eNorm α (fun y : Space n => ((spike α y : ℝ) : ℂ)), ← Complex.ofReal_div, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (spike_nonneg y) (by positivity))]
    constructor
    · refine ballpos.trans_le (measure_mono fun x hx => ?_)
      change ENNReal.ofReal N < _
      rw [eq]; exact hl x hx
    · refine ballpos.trans_le (measure_mono_ae ?_)
      filter_upwards [finite_ae h0 hn] with x hx hb
      have b := hl x hb
      have nn (y : Space n) : 0 ≤ spike α y / ‖x - y‖ ^ ((n : ℝ) - α) :=
        div_nonneg (spike_nonneg y) (by positivity)
      have ir : Integrable fun y => spike α y / ‖x - y‖ ^ ((n : ℝ) - α) := by
        have := hx.re
        simpa only [← Complex.ofReal_div, RCLike.re_to_complex, Complex.ofReal_re] using this
      have v : potential α (fun y : Space n => ((spike α y : ℝ) : ℂ)) x =
          ((∫ y, spike α y / ‖x - y‖ ^ ((n : ℝ) - α) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp only [potential, Complex.ofReal_div]
      change N < ‖_‖
      rw [v, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg nn)]
      rw [← eq, ← ofReal_integral_eq_lintegral_ofReal ir (.of_forall nn)] at b
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp b).1

end Arche.Lessons.Interpolation.BoundedPotential

