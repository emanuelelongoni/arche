import Mathlib

open Complex Filter Function MeasureTheory Set
open scoped Topology Interval

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Wire

noncomputable section

def angle (α t : ℝ) : ℝ := α * Real.cos (2 * Real.pi * t)
def wave (r α : ℝ) (t : ℝ) : ℂ := r * exp (angle α t * I) - 1
def phi (r α : ℝ) (s : ℝ) : ℂ := ∫ y in (0 : ℝ)..s, wave r α y
def K : ℂ := (2 * Real.pi : ℝ) * I
def circle (t : ℝ) : ℂ := exp (K * t)
def wire (r α : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  circle t * (1 + K / N * phi r α (N * t))
def length (f : ℝ → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv f t‖

private theorem angle_half (α t : ℝ) : angle α (t+1/2) = -angle α t := by
  unfold angle
  rw [show 2*Real.pi*(t+1/2) = 2*Real.pi*t+Real.pi by ring, Real.cos_add_pi]
  ring

private theorem wave_cont (r α : ℝ) : Continuous (wave r α) := by
  unfold wave angle
  fun_prop

private theorem mean_zero (r α : ℝ) (hr : 1 < r)
    (hα : (∫ s in (0 : ℝ)..1, Real.cos (angle α s)) = 1/r) :
    (∫ t in (0 : ℝ)..1, wave r α t) = 0 := by
  let c (t : ℝ) := Real.cos (angle α t)
  let s (t : ℝ) := Real.sin (angle α t)
  have hc : Continuous c := by unfold c angle; fun_prop
  have hs : Continuous s := by unfold s angle; fun_prop
  have hshift : (∫ t in (1/2 : ℝ)..1, s t) = -(∫ t in (0 : ℝ)..(1/2), s t) := by
    have e := intervalIntegral.integral_comp_add_right (a := 0) (b := 1/2) (f := s) (1/2)
    rw [zero_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num] at e
    rw [← e, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    change Real.sin (angle α (t+1/2)) = -Real.sin (angle α t)
    rw [angle_half, Real.sin_neg]
  have hsin : (∫ t in (0 : ℝ)..1, s t) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable 0 (1/2)) (hs.intervalIntegrable (1/2) 1), hshift, add_neg_cancel]
  have hw (t : ℝ) : wave r α t = ((r*c t-1 : ℝ) : ℂ) + ((r*s t : ℝ) : ℂ) * I := by
    rw [wave, exp_mul_I]
    push_cast [c, s]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hcont₁ : Continuous (fun t => ((r*c t - 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul hc).sub continuous_const)
  have hcont₂ : Continuous (fun t => ((r*s t : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul hs)).mul continuous_const
  have hreal : (∫ t in (0 : ℝ)..1, r*c t-1) = 0 := by
    have hrc : Continuous (fun t => r * c t) := continuous_const.mul hc
    rw [intervalIntegral.integral_sub (hrc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    change r * (∫ t in (0 : ℝ)..1, c t) - (1-0) * 1 = 0
    rw [show (∫ t in (0 : ℝ)..1, c t) = 1/r from hα]
    field_simp [show r ≠ 0 by linarith]
    ring
  simp_rw [hw]
  rw [intervalIntegral.integral_add (hcont₁.intervalIntegrable 0 1) (hcont₂.intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hreal, intervalIntegral.integral_const_mul, hsin]
  simp

private theorem phi_derivative (r α t : ℝ) : HasDerivAt (phi r α) (wave r α t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((wave_cont r α).intervalIntegrable 0 t)
    (wave_cont r α).stronglyMeasurable.stronglyMeasurableAtFilter
    (wave_cont r α).continuousAt

private theorem phi_period (r α : ℝ) (h : (∫ y in (0 : ℝ)..1, wave r α y) = 0) :
    Periodic (phi r α) 1 := by
  intro t
  have hw (y : ℝ) : wave r α (y+1) = wave r α y := by
    unfold wave angle
    rw [show 2*Real.pi*(y+1) = 2*Real.pi*y+2*Real.pi by ring, Real.cos_add_two_pi]
  have e := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (f := wave r α) 1
  simp only [zero_add, hw] at e
  unfold phi
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((wave_cont r α).intervalIntegrable 0 1) ((wave_cont r α).intervalIntegrable 1 (t+1)), h, zero_add]
  exact e.symm

private theorem circle_period : Periodic circle 1 := by
  intro t
  rw [circle, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one]
  simpa only [circle, K, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc] using
    (Complex.exp_periodic (K * t))

private theorem norm_circle (t : ℝ) : ‖circle t‖ = 1 := by
  rw [circle, show K * (t : ℂ) = ((2*Real.pi*t : ℝ) : ℂ) * I by push_cast [K]; ring]
  exact norm_exp_ofReal_mul_I _

private theorem wire_derivative (r α : ℝ) (N : ℕ) (hN : 0 < N) (t : ℝ) :
    HasDerivAt (wire r α N)
      (K * circle t * ((r : ℂ) * exp (angle α (N*t) * I) + K / N * phi r α (N*t))) t := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul K).cexp
  have hnt : HasDerivAt (fun x : ℝ => (N : ℝ)*x) N t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (N : ℝ)
  have hp := ((phi_derivative r α (N*t)).scomp t hnt).const_mul (K / N)
  have hz := (hp.const_add 1)
  convert ht.mul hz using 1
  · funext x
    rfl
  · simp only [circle, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_natCast,
      ofReal_one, Complex.real_smul, mul_one, wave]
    field_simp [hN']
    ring

private theorem K_norm : ‖K‖ = 2*Real.pi := by
  simp [K, Complex.norm_real]

theorem short_wire (r α : ℝ) (hr : 1 < r) (_hα : α ∈ Ioo 0 Real.pi)
    (hm : (∫ s in (0 : ℝ)..1, Real.cos (angle α s)) = 1/r) :
    ∃ M : ℝ, (∃ s ∈ Icc (0 : ℝ) 1, M = ‖phi r α s‖) ∧
      (∀ s : ℝ, ‖phi r α s‖ ≤ M) ∧
      (∀ N : ℕ, 1 ≤ N → Periodic (wire r α N) 1 ∧
        ∀ t : ℝ, ‖wire r α N t - circle t‖ ≤ (2*Real.pi/N)*M) ∧
      Tendsto (fun N : ℕ => length (wire r α N)) atTop (𝓝 (2*Real.pi*r)) := by
  have hper := phi_period r α (mean_zero r α hr hm)
  have hp : Continuous (phi r α) :=
    (show Differentiable ℝ (phi r α) from fun t => (phi_derivative r α t).differentiableAt).continuous
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hp.norm.continuousOn
  let M := ‖phi r α s‖
  have hM t : ‖phi r α t‖ ≤ M := by
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ (by norm_num) t
    rw [he]
    exact hmax (Ico_subset_Icc_self hu)
  have hpre (N : ℕ) : Periodic (wire r α N) 1 := by
    intro t
    rw [wire, wire, circle_period]
    rw [show (N : ℝ) * (t+1) = (N : ℝ)*t + N • (1 : ℝ) by simp [mul_add] ]
    rw [hper.nsmul]
  have hpoint (N : ℕ) (t : ℝ) :
      ‖wire r α N t - circle t‖ ≤ 2*Real.pi/N*M := by
    rw [wire, show circle t*(1+K/N*phi r α (N*t))-circle t =
        circle t*(K/N*phi r α (N*t)) by ring, norm_mul, norm_mul, norm_div, norm_circle,
      one_mul, K_norm]
    rw [Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have herr (N : ℕ) (hN : 0 < N) (t : ℝ) :
      |‖deriv (wire r α N) t‖-2*Real.pi*r| ≤ (2*Real.pi)^2*M/N := by
    let v := K * circle t * ((r : ℂ) * exp (angle α (N*t) * I))
    have hv : ‖v‖ = 2*Real.pi*r := by
      unfold v
      rw [norm_mul, norm_mul, norm_mul, norm_circle, K_norm, norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r), mul_one, mul_one]
    rw [← hv, (wire_derivative r α N hN t).deriv]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have he : K * circle t * ((r : ℂ) * exp (angle α (N*t) * I) +
        K/N*phi r α (N*t)) - v = K * circle t * (K/N*phi r α (N*t)) := by
      unfold v
      ring
    rw [he, norm_mul, norm_mul, norm_mul, norm_div, norm_circle, K_norm, Complex.norm_natCast, mul_one]
    calc
      _ ≤ (2*Real.pi)*(2*Real.pi/N*M) := by gcongr; exact hM _
      _ = (2*Real.pi)^2*M/N := by ring
  refine ⟨M, ⟨s, hs, rfl⟩, hM, fun N _ => ⟨hpre N, hpoint N⟩, ?_⟩
  have hi (N : ℕ) (hN : 0 < N) : Continuous (deriv (wire r α N)) := by
    have he : deriv (wire r α N) = fun t =>
        K * circle t * ((r : ℂ) * exp (angle α (N*t) * I) + K/N*phi r α (N*t)) :=
      funext fun t => (wire_derivative r α N hN t).deriv
    rw [he]
    unfold circle angle
    fun_prop
  have hl (N : ℕ) (hN : 0 < N) :
      |length (wire r α N) - 2*Real.pi*r| ≤ (2*Real.pi)^2*M/N := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun t => ‖deriv (wire r α N) t‖ - 2*Real.pi*r)
      (C := (2*Real.pi)^2*M/N) (fun t _ => by simpa [Real.norm_eq_abs] using herr N hN t)
    rw [intervalIntegral.integral_sub ((hi N hN).norm.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const] at h
    simpa [length, Real.norm_eq_abs] using h
  have hlim := tendsto_const_div_atTop_nhds_zero_nat ((2*Real.pi)^2*M)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with N hN hn
  exact (by simpa only [Real.dist_eq] using (hl N hn).trans_lt hN)

def mean (α : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.cos (angle α t)

private theorem mean_cont : Continuous mean := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold angle Function.uncurry
  fun_prop

private theorem mean_zero_angle : mean 0 = 1 := by simp [mean, angle]

private theorem mean_pi : mean Real.pi ≤ 0 := by
  let c (t : ℝ) := Real.cos (2 * Real.pi * t)
  have hc : Continuous c := by unfold c; fun_prop
  have hint : (∫ t in (0 : ℝ)..1, c t ^ 2) = 1/2 := by
    have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
    unfold c
    simp_rw [mul_comm (2 * Real.pi) _]
    rw [intervalIntegral.integral_comp_mul_right (fun x : ℝ => Real.cos x ^ 2) hp,
      zero_mul, one_mul, integral_cos_sq, Real.sin_zero, Real.sin_two_pi]
    simp
    field_simp [hp]
  have hpt (t : ℝ) : Real.cos (angle Real.pi t) ≤ 1 - 2 * c t ^ 2 := by
    let x := |c t|
    have hx : 0 ≤ x := abs_nonneg _
    have hx1 : x ≤ 1 := Real.abs_cos_le_one _
    have harg : 0 ≤ Real.pi*x/2 := by positivity
    have harg' : Real.pi*x/2 ≤ Real.pi/2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hx1) (by norm_num)
    have hsin := Real.mul_le_sin harg harg'
    have hfactor : 2/Real.pi*(Real.pi*x/2) = x := by field_simp [Real.pi_ne_zero]
    rw [hfactor] at hsin
    have hs : x^2 ≤ Real.sin (Real.pi*x/2)^2 :=
      pow_le_pow_left₀ hx hsin 2
    have hcos : Real.cos (angle Real.pi t) = Real.cos (2*(Real.pi*x/2)) := by
      rw [show 2*(Real.pi*x/2) = Real.pi*x by ring]
      change Real.cos (Real.pi*c t) = Real.cos (Real.pi*|c t|)
      have habs : Real.pi*|c t| = |Real.pi*c t| := by rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
      rw [habs, Real.cos_abs]
    rw [hcos, Real.cos_two_mul_eq_one_sub]
    rw [show c t ^ 2 = x^2 by simp [x, sq_abs] ]
    linarith
  have h₁ : Continuous (fun t => Real.cos (angle Real.pi t)) := by unfold angle; fun_prop
  have h₂ : Continuous (fun t => 2 * c t ^ 2) := continuous_const.mul (hc.pow 2)
  have h₃ : Continuous (fun t => 1 - 2 * c t ^ 2) := continuous_const.sub h₂
  have hh := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (h₁.intervalIntegrable 0 1) (h₃.intervalIntegrable 0 1) (fun t _ => hpt t)
  rw [intervalIntegral.integral_sub ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1)
      (h₂.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, hint] at hh
  simpa [mean] using hh

theorem admissible_angle (r : ℝ) (hr : 1 < r) :
    ∃ α ∈ Ioo (0 : ℝ) Real.pi, mean α = 1/r := by
  have hp : (0 : ℝ) < 1/r := by positivity
  have hlt : 1/r < 1 := (div_lt_iff₀ (by linarith : 0 < r)).mpr (by simpa using hr)
  have hmem : 1/r ∈ Icc (mean Real.pi) (mean 0) :=
    ⟨mean_pi.trans hp.le, mean_zero_angle ▸ hlt.le⟩
  obtain ⟨α, ha, he⟩ := intermediate_value_Icc' Real.pi_pos.le mean_cont.continuousOn hmem
  refine ⟨α, ⟨?_, ?_⟩, he⟩
  · rcases ha.1.lt_or_eq with h | h
    · exact h
    · rw [← h, mean_zero_angle] at he
      linarith
  · rcases ha.2.lt_or_eq with h | h
    · exact h
    · rw [h] at he
      linarith [mean_pi]

theorem longer_circles :
    ∃ f : ℕ → ℝ → ℂ, (∀ n, Differentiable ℝ (f n) ∧ Continuous (deriv (f n))) ∧
      TendstoUniformlyOn f circle atTop (Icc 0 1) ∧
      Tendsto (fun n => length (f n)) atTop (𝓝 (4*Real.pi)) := by
  obtain ⟨α, ha, hm⟩ := admissible_angle 2 (by norm_num)
  obtain ⟨M, _, _, hpoint, hlength⟩ := short_wire 2 α (by norm_num) ha hm
  refine ⟨fun n => wire 2 α (n+1), ?_, ?_, ?_⟩
  · intro n
    have hn : 0 < n+1 := Nat.succ_pos _
    refine ⟨fun t => (wire_derivative 2 α (n+1) hn t).differentiableAt, ?_⟩
    have he := funext fun t => (wire_derivative 2 α (n+1) hn t).deriv
    have hp : Continuous (phi 2 α) :=
      (show Differentiable ℝ (phi 2 α) from fun t => (phi_derivative 2 α t).differentiableAt).continuous
    rw [he]
    unfold circle angle
    fun_prop
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi*M)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t _
    rw [dist_comm, dist_eq_norm]
    have hi := (hpoint (n+1) (Nat.succ_pos _)).2 t
    have hmul : 2*Real.pi / (↑(n+1) : ℝ) * M = 2*Real.pi*M/(↑(n+1) : ℝ) := by ring
    exact (hi.trans (le_of_eq hmul)).trans_lt hn
  · have h : Tendsto (fun n : ℕ => length (wire 2 α (n+1))) atTop (𝓝 (2*Real.pi*2)) :=
      hlength.comp (tendsto_add_atTop_nat 1)
    rwa [show 2*Real.pi*2 = 4*Real.pi by ring] at h

end

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Wire
