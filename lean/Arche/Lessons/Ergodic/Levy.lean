import Mathlib
import Arche.Lessons.Ergodic.GaussMap
import Arche.Lessons.Ergodic.Birkhoff

open Filter Topology Real Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.Ergodic.Levy

def G (x : ℝ) := x⁻¹ - ⌊x⁻¹⌋
def digit (x : ℝ) := (⌊x⁻¹⌋ : ℝ)

structure Convergent where
  p : ℝ
  q : ℝ
  prevP : ℝ
  prevQ : ℝ

def conv (x : ℝ) : ℕ → Convergent
  | 0 => ⟨0,1,1,0⟩
  | n+1 =>
    let c := conv x n
    let a := digit (G^[n] x)
    ⟨a*c.p + c.prevP, a*c.q + c.prevQ, c.p, c.q⟩

variable {x : ℝ} (hi : Irrational x) (hx : x ∈ Set.Ioo (0:ℝ) 1)
include hi hx

lemma orbit (n : ℕ) : Irrational (G^[n] x) ∧ G^[n] x ∈ Set.Ioo (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨hi,hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have a : Irrational (G (G^[n] x)) := ih.1.inv.sub_intCast _
    exact ⟨a,lt_of_le_of_ne (Int.fract_nonneg _) a.ne_zero.symm,Int.fract_lt_one _⟩

lemma denominators (n : ℕ) : 0 < (conv x n).q ∧ 0 ≤ (conv x n).prevQ ∧
    (conv x n).prevQ ≤ (conv x n).q := by
  induction n with
  | zero => norm_num [conv]
  | succ n ih =>
    have h := (orbit hi hx n).2
    have e : (1:ℤ) ≤ ⌊(G^[n] x)⁻¹⌋ := Int.le_floor.mpr (by
      push_cast
      exact (one_le_inv₀ h.1).mpr h.2.le)
    have a : 1 ≤ digit (G^[n] x) := by unfold digit; exact_mod_cast e
    simp only [conv]
    refine ⟨?_,ih.1.le,?_⟩ <;> nlinarith [ih.1, ih.2.1]

omit hi hx in
lemma det (x : ℝ) (n : ℕ) : |(conv x n).prevP * (conv x n).q -
    (conv x n).p * (conv x n).prevQ| = 1 := by
  induction n with
  | zero => norm_num [conv]
  | succ n ih =>
    simp only [conv]
    rw [← ih, ← abs_neg ((conv x n).prevP * _ - _)]
    congr 1
    ring

lemma fraction (n : ℕ) :
    x * ((conv x n).q + G^[n] x * (conv x n).prevQ) =
      (conv x n).p + G^[n] x * (conv x n).prevP := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    have e : digit (G^[n] x) + G (G^[n] x) = (G^[n] x)⁻¹ := by unfold digit G; ring
    have h := (orbit hi hx n).2.1.ne'
    simp only [conv, Function.iterate_succ_apply']
    rw [show G (G^[n] x) = (G^[n] x)⁻¹ - digit (G^[n] x) by linarith]
    field_simp
    linear_combination ih

lemma error (n : ℕ) : |(conv x n).prevQ*x - (conv x n).prevP| =
    1 / ((conv x n).q + G^[n] x * (conv x n).prevQ) := by
  have eq := fraction hi hx n
  have h := denominators hi hx n
  have pos := add_pos_of_pos_of_nonneg h.1
    (mul_nonneg (orbit hi hx n).2.1.le h.2.1)
  rw [eq_div_iff pos.ne', ← abs_of_pos pos, ← abs_mul, ← det x n]
  rw [← abs_neg ((conv x n).prevP * _ - _)]
  congr 1
  linear_combination (conv x n).prevQ * eq

lemma product (n : ℕ) : ∏ i ∈ range n, G^[i] x =
    |(conv x n).prevQ*x - (conv x n).prevP| := by
  induction n with
  | zero => norm_num [conv]
  | succ n ih =>
    rw [prod_range_succ, ih]
    have e : (conv x n).q*x - (conv x n).p =
        -((conv x n).prevQ*x - (conv x n).prevP) * G^[n] x := by
      linear_combination fraction hi hx n
    simp only [conv,e,abs_mul,abs_neg,abs_of_pos (orbit hi hx n).2.1]

/-- x.ana.ergodic.levy.solution, product estimate and logarithmic remainder. -/
theorem levyEstimate :
    (∀ n, 1 / (2*(conv x n).q) ≤ ∏ i ∈ range n, G^[i] x ∧
      ∏ i ∈ range n, G^[i] x ≤ 1 / (conv x n).q) ∧
    Tendsto (fun n : ℕ => log (conv x n).q / n -
      (∑ i ∈ range n, -log (G^[i] x)) / n) atTop (𝓝 0) := by
  have bounds (n) : 1 / (2*(conv x n).q) ≤ ∏ i ∈ range n, G^[i] x ∧
      ∏ i ∈ range n, G^[i] x ≤ 1 / (conv x n).q := by
    rw [product hi hx, error hi hx]
    obtain ⟨h,h',hle⟩ := denominators hi hx n
    have a := (orbit hi hx n).2
    have nn := mul_nonneg a.1.le h'
    constructor
    · apply one_div_le_one_div_of_le (by linarith)
      nlinarith [a.2]
    exact one_div_le_one_div_of_le h (by linarith)
  refine ⟨bounds, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  intro n
  have q := (denominators hi hx n).1
  have l := log_le_log (by positivity) (bounds n).1
  have u := log_le_log (lt_of_lt_of_le (by positivity) (bounds n).1) (bounds n).2
  have p := log_prod (s := range n) (f := fun i => G^[i] x)
    (fun i _ => (orbit hi hx i).2.1.ne')
  rw [p,one_div,log_inv,log_mul (by norm_num) q.ne'] at l
  rw [p,one_div,log_inv] at u
  rw [Real.norm_eq_abs, ← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),sum_neg_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

omit hi hx in
/-- x.ana.ergodic.levy.solution, step 2. Integrability after inserting
the Gauss density, prior to applying the ergodic theorem. -/
theorem weightedLog : IntegrableOn (fun t : ℝ => -log t / (1+t) / log 2)
    (Set.Ioc (0:ℝ) 1) := by
  have h : IntervalIntegrable log volume (0:ℝ) 1 :=
    (show MeromorphicOn (id : ℝ → ℝ) (Set.uIcc (0:ℝ) 1) from
      analyticOnNhd_id.meromorphicOn).intervalIntegrable_log
  apply Integrable.div_const
  apply h.1.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_div, norm_neg,Real.norm_of_nonneg (show 0 ≤ 1+t by linarith [ht.1])]
  exact div_le_self (norm_nonneg _) (show 1 ≤ 1+t by linarith [ht.1])

omit hi hx
private lemma logInt : IntervalIntegrable log volume (0:ℝ) 1 :=
  (show MeromorphicOn (id : ℝ → ℝ) (Set.uIcc (0:ℝ) 1) from
    analyticOnNhd_id.meromorphicOn).intervalIntegrable_log

private lemma moment (n : ℕ) :
    (∫ x in Set.Ioc (0:ℝ) 1, x^n * -log x) = 1 / ((n:ℝ)+1)^2 := by
  let F (x : ℝ) := x^n * negMulLog x / ((n:ℝ)+1) + x^(n+1) / ((n:ℝ)+1)^2
  have der (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt F (t^n * -log t) t := by
    have d := (((hasDerivAt_pow n t).mul (hasDerivAt_negMulLog ht.1.ne')).div_const
      ((n:ℝ)+1)).add ((hasDerivAt_pow (n+1) t).div_const (((n:ℝ)+1)^2))
    convert d using 1
    rw [negMulLog_def]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (show Continuous F by unfold F; fun_prop).continuousOn der
      (logInt.neg.continuousOn_mul (by fun_prop))]
  simp [F]

private lemma alternating : HasSum (fun n : ℕ => (-1:ℝ)^n * (1/((n:ℝ)+1)^2)) (π^2/12) := by
  let f (n : ℕ) := (1:ℝ)/(n:ℝ)^2
  let a (n : ℕ) := (-1:ℝ)^n * f n
  have ev : HasSum (fun k => (a (2*k) + f (2*k))) (π^2/6 / 2) := by
    convert hasSum_zeta_two.div_const 2 using 1
    ext k
    simp [a,f,pow_mul,mul_pow]
    ring
  have od : HasSum (fun k => a (2*k+1) + f (2*k+1)) 0 := by
    simp [a,pow_add,pow_mul]
  have s : HasSum (fun n => a n + f n) (π^2/6 / 2 + 0) := HasSum.even_add_odd ev od
  have t : HasSum a (π^2/6 / 2 + 0 - π^2/6) := by
    simpa only [f,add_sub_cancel_right] using s.sub hasSum_zeta_two
  have u := ((hasSum_nat_add_iff' 1).mpr t).neg
  convert u using 1
  · ext n
    simp [a,f,pow_succ]
  · simp [a,f]
    ring

/-- x.ana.ergodic.levy.solution. Evaluation of the permitted integral. -/
theorem value : (∫ x in Set.Ioc (0:ℝ) 1, -log x / (1+x)) = π^2/12 := by
  let F (n : ℕ) (x : ℝ) := (-x)^n * -log x
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have ig (n : ℕ) : Integrable (F n) ν :=
    (logInt.neg.continuousOn_mul (g := fun x => (-x)^n) (by fun_prop)).1
  have eq (n : ℕ) : (∫ x, ‖F n x‖ ∂ν) = 1 / ((n:ℝ)+1)^2 := by
    rw [← moment n]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [show F n x = _ from rfl,norm_mul,norm_pow,norm_neg,
      Real.norm_of_nonneg hx.1.le,Real.norm_of_nonneg (neg_nonneg.mpr (log_nonpos hx.1.le hx.2))]
  have sum : Summable (fun n => ∫ x, ‖F n x‖ ∂ν) := by
    simp_rw [eq]
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable
  have s : (∫ x, ∑' n, F n x ∂ν) = π^2/12 := by
    rw [← integral_tsum_of_summable_integral_norm ig sum,← alternating.tsum_eq]
    apply tsum_congr
    intro n
    have e (x : ℝ) : F n x = (-1:ℝ)^n * (x^n * -log x) := by unfold F; rw [neg_pow,mul_assoc]
    simp_rw [e]
    rw [integral_const_mul,moment]
  rw [← s]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  by_cases he : x = 1
  · simp [he,F]
  have a : ‖-x‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hx.1.le]; exact lt_of_le_of_ne hx.2 he
  simpa [F,div_eq_inv_mul] using
    ((hasSum_geometric_of_norm_lt_one a).mul_right (-log x)).tsum_eq.symm

open GaussMap

lemma weighted :
    Integrable (fun x => -log x) gamma ∧ (∫ x, -log x ∂gamma) = π^2/(12*log 2) := by
  have m : Measurable (fun x => ENNReal.ofReal (ρ x)) := by unfold ρ; fun_prop
  have a : ∀ᵐ x ∂lam, ENNReal.ofReal (ρ x) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq : (fun x => (ENNReal.ofReal (ρ x)).toReal • -log x) =ᵐ[lam]
      fun x => -log x / (1+x) / log 2 := by
    filter_upwards [ae_restrict_mem mx] with x hx
    have h := hx.1.1
    rw [ENNReal.toReal_ofReal (show 0 ≤ ρ x by unfold ρ; positivity), smul_eq_mul]
    unfold ρ
    ring
  have ev : X =ᵐ[volume] Set.Ioc (0:ℝ) 1 := by
    filter_upwards [irr] with x hx
    simp [X,hx,lt_iff_le_and_ne,hx.ne_one]
  unfold gamma
  rw [integrable_withDensity_iff_integrable_smul' m a, integrable_congr eq,
    integral_withDensity_eq_integral_toReal_smul m a, integral_congr_ae eq]
  unfold lam
  rw [Measure.restrict_congr_set ev]
  refine ⟨weightedLog,?_⟩
  rw [integral_div,value]
  ring

/-- x.ana.ergodic.levy.solution. For Lebesgue almost every x in (0,1)
the logarithm of its nth convergent denominator divided by n tends to
Lévy's constant. The convergent recurrence includes the initial digit 0. -/
theorem levy : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0:ℝ) 1)),
    Tendsto (fun n : ℕ => log (conv x n).q / n) atTop (𝓝 (π^2/(12*log 2))) := by
  obtain ⟨f,hf,_,_,_,_,h⟩ := Birkhoff.birkhoff preserves weighted.1
  have he := h (fun A ma inv => ergodicity A ma fun x _ =>
    show x ∈ GaussMap.G ⁻¹' A ↔ x ∈ A by rw [inv])
  have e : X =ᵐ[volume] Set.Ioo (0:ℝ) 1 := by
    filter_upwards [irr] with x hx
    simp [X,hx]
  rw [← Measure.restrict_congr_set e]
  apply Eventually.filter_mono reverseAC.ae_le
  filter_upwards [support,hf,he] with x hx hl he
  rw [weighted.2] at he
  rw [← he]
  have err := (levyEstimate hx.2 hx.1).2
  change Tendsto (fun n : ℕ => log (conv x n).q / n -
    Birkhoff.mean GaussMap.G (fun y => -log y) x n) atTop (𝓝 0) at err
  simpa using err.add hl

end Arche.Lessons.Ergodic.Levy
