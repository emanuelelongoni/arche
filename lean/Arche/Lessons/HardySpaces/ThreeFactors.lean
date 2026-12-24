import Arche.Lessons.HardySpaces.Factorisation
import Arche.Lessons.HardySpaces.FalseBoundary

/-! # A function with a zero, a singular factor and an outer factor -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.ThreeFactors
noncomputable section
open Boundary Blaschke BlaschkeProduct Approach InnerMul HTwo Zeros

/-- The singular factor. -/
def S (z : ℂ) : ℂ := exp (-((1 + z) / (1 - z)))
/-- The outer factor. -/
def F (z : ℂ) : ℂ := 2 - z
/-- The function of the example. -/
def f (z : ℂ) : ℂ := (1 - 2 * z) * exp (-((1 + z) / (1 - z)))

variable {z : ℂ}

lemma one_ne (hz : z ∈ D) : 1 - z ≠ 0 := by
  intro h
  have := mem_D.mp hz
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

lemma H_one (z : ℂ) : (1 + z) / (1 - z) = H z 1 := by simp [H]

lemma re_eq (z : ℂ) : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [H_one, ← P_eq_re]; simp [P]

lemma re_pos (hz : z ∈ D) : 0 < ((1 + z) / (1 - z)).re := by
  rw [H_one, ← P_eq_re]; exact P_pos hz 1

lemma S_lt (hz : z ∈ D) : ‖S z‖ < 1 := by
  rw [S, norm_exp, neg_re, Real.exp_lt_one_iff]; linarith [re_pos hz]

lemma f_lt (hz : z ∈ D) : ‖f z‖ < 3 := by
  have h1 : ‖1 - 2 * z‖ < 3 := by
    have := norm_sub_le 1 (2 * z)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at this
    linarith [mem_D.mp hz]
  have h2 := S_lt hz
  change ‖(1 - 2 * z) * S z‖ < 3
  rw [norm_mul]
  nlinarith [norm_nonneg (1 - 2 * z), norm_nonneg (S z)]

lemma dq : DifferentiableOn ℂ (fun z : ℂ => (1 + z) / (1 - z)) D := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 + z) D := by fun_prop
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 - z) D := by fun_prop
  exact h1.div h2 fun z hz => one_ne hz

lemma dS : DifferentiableOn ℂ S D := dq.neg.cexp

lemma df : DifferentiableOn ℂ f D := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 - 2 * z) D := by fun_prop
  exact h1.mul dS

lemma b_eq (hz : z ∈ D) : b (1 / 2) z = (1 - 2 * z) / (2 - z) := by
  have h : (2 : ℂ) - z ≠ 0 := by
    intro h
    have := mem_D.mp hz
    rw [← sub_eq_zero.mp h, Complex.norm_ofNat] at this
    linarith
  have c : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, conj_ofReal]
  have h2 : (1 : ℂ) - 1 / 2 * z ≠ 0 := by
    intro h3; exact h (by linear_combination 2 * h3)
  rw [b, ite_eq_right (by norm_num), c]
  simp only [norm_div, norm_one, Complex.norm_ofNat]
  push_cast
  field_simp

lemma F_ne (hz : z ∈ D) : (2 : ℂ) - z ≠ 0 := by
  intro h
  have := mem_D.mp hz
  rw [← sub_eq_zero.mp h, Complex.norm_ofNat] at this
  linarith

lemma factor (hz : z ∈ D) : f z = b (1 / 2) z * S z * F z := by
  rw [b_eq hz, f, F, S]
  have := F_ne hz
  field_simp

/-! ### The singular factor -/

lemma circle_ne {ζ : Circle} (h : ζ ≠ 1) : 1 - (ζ : ℂ) ≠ 0 := fun h1 =>
  h (Circle.ext (by simpa using (sub_eq_zero.mp h1).symm))

lemma rad_S {ζ : Circle} (h : ζ ≠ 1) : Rad S ζ (S ζ) := by
  have c : ContinuousAt S ζ := by
    have h1 : ContinuousAt (fun z : ℂ => 1 + z) ζ := by fun_prop
    have h2 : ContinuousAt (fun z : ℂ => 1 - z) ζ := by fun_prop
    exact (h1.div h2 (circle_ne h)).neg.cexp
  have : Continuous fun r : ℝ => (r : ℂ) * ζ := by fun_prop
  have t := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rw [ofReal_one, one_mul] at t
  exact c.tendsto.comp t

lemma re_circle (ζ : Circle) : ((1 + (ζ : ℂ)) / (1 - ζ)).re = 0 := by
  rw [re_eq]; simp

lemma norm_S_circle (ζ : Circle) : ‖S ζ‖ = 1 := by
  rw [S, norm_exp, neg_re, re_circle, neg_zero, Real.exp_zero]

lemma ae_ne : ∀ᵐ ζ ∂m, ζ ≠ 1 := by
  rw [ae_iff]; simp

lemma inner_S : Inner S := by
  refine ⟨memH_bdd dS (c := 1) (fun z hz => (S_lt hz).le) ∞, ?_⟩
  filter_upwards [ae_ne] with ζ h using ⟨S ζ, norm_S_circle ζ, rad_S h⟩

lemma S_one : Tendsto (fun r : ℝ => S r) (𝓝[<] 1) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ r : ℝ, ‖S r‖ = Real.exp (-((1 + r) * (1 - r)⁻¹)) := fun r => by
    rw [S, norm_exp, show -((1 + (r : ℂ)) / (1 - r)) = ((-((1 + r) * (1 - r)⁻¹) : ℝ) : ℂ) by
      push_cast; rw [div_eq_mul_inv], ofReal_re]
  simp_rw [e]
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  have t1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => 1 - r := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (mem_Iio.mp hr)
  have t2 : Tendsto (fun r : ℝ => 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have : Continuous fun r : ℝ => 1 + r := by fun_prop
    have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    norm_num at h; exact h
  exact t2.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp t1)

lemma S_dirac (z : ℂ) : S z = exp (-∫ ζ, ((ζ : ℂ) + z) / ((ζ : ℂ) - z) ∂(Measure.dirac (1 : Circle))) := by
  rw [integral_dirac]; simp [S]

/-! ### The outer factor -/

/-- `ln |2 - ζ|`. -/
def k (ζ : Circle) : ℝ := Real.log ‖(2 : ℂ) - ζ‖

lemma dlog : DifferentiableOn ℂ (fun z : ℂ => log (2 - z)) (ball 0 2) := by
  refine DifferentiableOn.clog (by fun_prop) fun z hz => ?_
  left
  have h1 := mem_ball_zero_iff.mp hz
  have h2 := (le_abs_self _).trans (abs_re_le_norm z)
  rw [sub_re, Complex.re_ofNat]; linarith

lemma k_int : Integrable k m := by
  refine cont_int ?_
  have : Continuous fun ζ : Circle => ‖(2 : ℂ) - ζ‖ := by fun_prop
  refine this.log fun ζ h => ?_
  have h1 := sub_eq_zero.mp (norm_eq_zero.mp h)
  have h2 := Circle.norm_coe ζ
  rw [← h1, Complex.norm_ofNat] at h2
  norm_num at h2

lemma mean (hz : z ∈ D) : Real.log ‖F z‖ = PI k z := by
  have h := Outer.rep_re dlog zero_le_one one_lt_two hz
  have e : (fun ζ : Circle => (dil (fun z : ℂ => log (2 - z)) 1 ζ).re) = k := by
    ext ζ; simp [dil, log_re, k]
  rw [e, ofReal_one, one_mul, log_re] at h
  exact h

lemma P0 : ∫ ζ, k ζ ∂m = Real.log 2 := by
  rw [← Beurling.P0, ← mean (by simp [D])]; simp [F]

lemma outer_F : EqOn F (outer 1 k) D := by
  have D0 : (0 : ℂ) ∈ D := by simp [D]
  have dF : DifferentiableOn ℂ F D := by unfold F; fun_prop
  let q : ℂ → ℂ := fun z => outer 1 k z / F z
  have dq' : DifferentiableOn ℂ q D := (Outer.outer_diff k_int).div dF fun z hz => F_ne hz
  have nq : ∀ z ∈ D, ‖q z‖ = 1 := fun z hz => by
    have : 0 < ‖F z‖ := norm_pos_iff.mpr (F_ne hz)
    rw [norm_div, Outer.norm_outer k_int hz, ← mean hz, Real.exp_log this, norm_one, one_mul,
      div_self this.ne']
  obtain ⟨-, c⟩ := const_of_max dq' (fun z hz => (nq z hz).le) D0 (nq 0 D0).ge
  have q0 : q 0 = 1 := by
    have h1 : outer 1 k 0 = 2 := by
      have : ∀ ζ : Circle, H 0 ζ = 1 := fun ζ => by simp [H]
      simp only [outer, this, one_mul]
      have e : ∫ ζ, (k ζ : ℂ) ∂m = ((∫ ζ, k ζ ∂m : ℝ) : ℂ) := integral_ofReal
      rw [e, P0, ← ofReal_exp, Real.exp_log two_pos]; simp
    simp [q, h1, F]
  intro z hz
  have h := (c z hz).trans q0
  exact ((div_eq_one_iff_eq (F_ne hz)).mp h).symm

lemma isOuter : Outer F := ⟨k, k_int, 1, norm_one, outer_F⟩

/-! ### The boundary function -/

lemma abs_circle (ζ : Circle) : ‖(1 : ℂ) - 2 * ζ‖ = ‖(2 : ℂ) - ζ‖ := by
  have h := Circle.normSq_coe ζ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, Complex.re_ofNat,
    Complex.im_ofNat] at h ⊢
  linear_combination 3 * h

lemma bdry : IsBdry f fun ζ => (1 - 2 * ζ) * S ζ := by
  filter_upwards [ae_ne] with ζ h
  have : Continuous fun r : ℝ => 1 - 2 * ((r : ℂ) * ζ) := by fun_prop
  have t := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rw [ofReal_one, one_mul] at t
  exact t.mul (rad_S h)

/-! ### Density -/

/-- `1/S` is not in `H²`: its limits have the absolute value `1`, but `1/S(0) = e`. -/
lemma not_mem : ¬ ∃ h, MemH 2 h ∧ ∀ z ∈ D, (1 : ℂ) = S z * h z := by
  rintro ⟨h, hh, e⟩
  have l := Beurling.ratio inner_one inner_S h hh e 0 (by simp [D])
  have e0 := e 0 (by simp [D])
  have n := congrArg norm e0
  rw [norm_one, norm_mul] at n
  have := S_lt (z := 0) (by simp [D])
  nlinarith [norm_nonneg (S 0), norm_nonneg (h 0)]

lemma memS : MemH 2 S := memH_mono le_top inner_S.1
lemma one_mem : MemH 2 fun _ => (1 : ℂ) := memH_mono le_top inner_one.1

/-- All `p S` lie in the closed space `S H²`. -/
lemma not_dense : ¬ ∀ g, MemH 2 g → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ p : Polynomial ℂ, hnorm 2 (fun z => g z - p.eval z * S z) < ε := by
  intro h
  let R := LinearMap.range (mul S inner_S).toLinearMap
  have : toL _ one_mem ∈ R := by
    have cR : closure (R : Set L) = R := (closed_range inner_S).closure_eq
    change toL _ one_mem ∈ (R : Set L)
    rw [← cR]
    refine EMetric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨p, hp⟩ := h _ one_mem ε he
    obtain ⟨w, hw, e⟩ := Beurling.pol_ex (toL _ one_mem) p
    refine ⟨mul S inner_S w, ⟨w, rfl⟩, ?_⟩
    rw [eDist_eq_eNorm_sub, ← hnorm_fn]
    refine lt_of_le_of_lt (le_of_eq (Beurling.hnorm_congr (fun z hz => ?_) 2)) hp
    rw [Beurling.fn_sub _ _ hz, fn_mul _ _ hz, e z hz, fn_toL one_mem hz]; ring
  obtain ⟨u, hu, eu⟩ := (Beurling.mult_iff inner_S).mpr this
  exact not_mem ⟨u, hu, fun z hz => by rw [← eu z hz, fn_toL one_mem hz]⟩

lemma memF : MemH 2 F := by
  refine memH_bdd (by unfold F; fun_prop) (c := 3) (fun z hz => ?_) 2
  have := norm_sub_le 2 z
  rw [Complex.norm_ofNat] at this
  exact this.trans (by linarith [mem_D.mp hz])

/-- `ana.hardy.eg-three-factors`: all claims of the example, for
`f(z) = (1 - 2z) exp(-(1+z)/(1-z))`, `S(z) = exp(-(1+z)/(1-z))` and `F(z) = 2 - z`. -/
theorem three_factors :
    -- the function
    ((∀ z ∈ D, ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 ∧ 0 < ((1 + z) / (1 - z)).re ∧
      ‖S z‖ < 1 ∧ ‖f z‖ < 3) ∧ MemH ∞ f) ∧
    -- the factors
    ((∀ z ∈ D, (f z = 0 ↔ z = 1 / 2) ∧ b (1 / 2) z = (1 - 2 * z) / (2 - z) ∧ S z ≠ 0 ∧
      f z = b (1 / 2) z * S z * F z) ∧ analyticOrderAt f (1 / 2) = 1) ∧
    ((∀ ζ : Circle, ζ ≠ 1 → ((1 + (ζ : ℂ)) / (1 - ζ)).re = 0 ∧ Rad S ζ (S ζ) ∧ ‖S ζ‖ = 1) ∧ Inner S ∧
      Tendsto (fun r : ℝ => S r) (𝓝[<] 1) (𝓝 0) ∧
      ∀ z ∈ D, S z = exp (-∫ ζ, ((ζ : ℂ) + z) / ((ζ : ℂ) - z) ∂(Measure.dirac (1 : Circle)))) ∧
    (Outer F ∧ Integrable k m ∧ EqOn F (outer 1 k) D ∧ ∀ z ∈ D, Real.log ‖F z‖ = PI k z) ∧
    -- the values on the circle and at the centre
    (IsBdry f (fun ζ => (1 - 2 * ζ) * S ζ) ∧
      (∀ ζ : Circle, ‖(1 - 2 * ζ) * S ζ‖ = ‖(1 : ℂ) - 2 * ζ‖ ∧ ‖(1 : ℂ) - 2 * ζ‖ = ‖(2 : ℂ) - ζ‖) ∧
      ∫ ζ : Circle, Real.log ‖(1 - 2 * ζ) * S ζ‖ ∂m = Real.log 2 ∧ Real.log ‖F 0‖ = Real.log 2 ∧
      Real.log ‖f 0‖ = -1 ∧ Real.log ‖b (1 / 2) 0‖ = Real.log (1 / 2) ∧ Real.log ‖S 0‖ = -1 ∧
      (-1 : ℝ) = Real.log (1 / 2) - 1 + Real.log 2) ∧
    -- density
    (∀ g, MemH 2 g → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ p : Polynomial ℂ, hnorm 2 (fun z => g z - p.eval z * F z) < ε) ∧
    (¬ ∀ g, MemH 2 g → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ p : Polynomial ℂ, hnorm 2 (fun z => g z - p.eval z * S z) < ε) ∧
    ¬ ∃ h, MemH 2 h ∧ ∀ z ∈ D, (1 : ℂ) = S z * h z := by
  have D0 : (0 : ℂ) ∈ D := by simp [D]
  have half : (1 / 2 : ℂ) ∈ D := by rw [mem_D]; norm_num
  have S0 : Real.log ‖S 0‖ = -1 := by
    rw [S, norm_exp, Real.log_exp]; simp
  refine ⟨⟨fun z hz => ⟨re_eq z, re_pos hz, S_lt hz, f_lt hz⟩,
      memH_bdd df (c := 3) (fun z hz => (f_lt hz).le) ∞⟩,
    ⟨fun z hz => ⟨?_, b_eq hz, exp_ne_zero _, factor hz⟩, ?_⟩,
    ⟨fun ζ h => ⟨re_circle ζ, rad_S h, norm_S_circle ζ⟩, inner_S, S_one, fun z _ => S_dirac z⟩,
    ⟨isOuter, k_int, outer_F, fun z hz => mean hz⟩,
    ⟨bdry, fun ζ => ⟨by rw [norm_mul, norm_S_circle, mul_one], abs_circle ζ⟩, ?_, by simp [F], ?_, ?_,
      S0, ?_⟩,
    ((Beurling.beurling.2.2.2 F memF ⟨0, D0, F_ne D0⟩)).mpr isOuter, not_dense, not_mem⟩
  · rw [f, mul_eq_zero, or_iff_left (exp_ne_zero _)]
    constructor
    · intro h; linear_combination -(1 / 2 : ℂ) * h
    · rintro rfl; norm_num
  · have e : f = (fun z => z - 1 / 2) * fun z => -2 * S z := by
      funext z; simp only [f, S, Pi.mul_apply]; ring
    have d2 : DifferentiableOn ℂ (fun z => -2 * S z) D := dS.const_mul _
    rw [e, analyticOrderAt_mul (by fun_prop) (anal d2 _ half), order_linear, ite_eq_left rfl,
      (anal d2 _ half).analyticOrderAt_eq_zero.mpr
        (mul_ne_zero (by norm_num) (exp_ne_zero _)), add_zero]
  · rw [← P0]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [k]
    rw [norm_mul, norm_S_circle, mul_one, abs_circle]
  · have : f 0 = S 0 := by simp [f, S]
    rw [this, S0]
  · rw [b_eq D0]; simp
  · rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring

end
end Arche.Lessons.HardySpaces.ThreeFactors
