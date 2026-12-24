import Mathlib
import Arche.Lessons.Ergodic.GaussMap
import Arche.Lessons.Ergodic.Birkhoff

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.Digits
open Arche.Lessons.Ergodic.Birkhoff

open Real

def weight (k : ℕ) := log (1 + 1 / ((k:ℝ)*(k+2))) / log 2

/-- ana.ergodic.digits.proof, step 1. Integrate the Gauss density on a digit interval. -/
theorem digitMass (k : ℕ) (hk : 0 < k) :
    (∫ x in 1/(k+1:ℝ)..1/(k:ℝ), 1 / (1 + x)) / log 2 = weight k := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x),
    integral_one_div_of_pos (by positivity) (by positivity)]
  unfold weight
  congr 2
  field_simp
  ring

lemma pos (k : ℕ) : 0 ≤ weight k :=
  div_nonneg (Real.log_nonneg (by simp; positivity)) (Real.log_nonneg (by norm_num))

lemma bound (k : ℕ) : weight k ≤ (1 / (k:ℝ)^2) / log 2 := by
  by_cases z : k = 0
  · simp [z,weight]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  calc
    _ ≤ 1 / ((k:ℝ)*(k+2)) := by
      simpa using Real.log_le_sub_one_of_pos
        (show 0 < 1 + 1 / ((k:ℝ)*(k+2)) by positivity)
    _ ≤ _ := by gcongr; nlinarith [(Nat.cast_nonneg (α := ℝ) k)]

/-- ana.ergodic.digits.proof, step 2. Logarithmic moment via comparison with p = 3/2. -/
theorem logMoment : Summable (fun k : ℕ => log k * weight k) := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le ?_ ?_
    (((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left 2).div_const
      (log 2))
  · intro k
    exact mul_nonneg (by
      cases k with
      | zero => simp
      | succ k => apply Real.log_nonneg; simp) (pos k)
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have kp : (0:ℝ) < k := by positivity
  have e : (k:ℝ)^(1/2:ℝ) * (k:ℝ)^(3/2:ℝ) = (k:ℝ)^2 := by
    rw [← Real.rpow_add kp, show (1:ℝ)/2+3/2 = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ ((k:ℝ)^(1/2:ℝ) / (1/2)) * ((1/(k:ℝ)^2) / log 2) :=
      mul_le_mul (Real.log_le_rpow_div kp.le (by norm_num)) (bound k) (pos k) (by positivity)
    _ = _ := by field_simp; nlinarith

lemma lower (k : ℕ) : 1 / (k:ℝ) ≤ (4 * log 2) * ((k:ℝ) * weight k) := by
  by_cases z : k = 0
  · simp [z]
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  let x := 1 / ((k:ℝ)*(k+2))
  have p := Real.le_log_one_add_of_nonneg (show 0 ≤ x by unfold x; positivity)
  unfold weight
  calc
    _ ≤ 4 * (k:ℝ) * (2*x/(x+2)) := by
      unfold x
      field_simp
      nlinarith
    _ ≤ 4 * (k:ℝ) * log (1+x) := by gcongr
    _ = _ := by unfold x; field_simp

/-- ana.ergodic.digits.proof, step 3. The digit moment diverges by harmonic comparison. -/
theorem divergent : Tendsto (fun n => ∑ k ∈ Finset.range n, (k:ℝ) * weight k) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => mul_nonneg
    (Nat.cast_nonneg _) (pos k))]
  intro h
  exact Real.not_summable_one_div_natCast
    (Summable.of_nonneg_of_le (fun _ => by positivity) lower (h.mul_left (4 * log 2)))

open Arche.Lessons.Ergodic.GaussMap Arche.Lessons.Ergodic.Birkhoff

lemma md : Measurable digit := by unfold digit; fun_prop

lemma distribution (k : ℕ) : gamma.real (digit ⁻¹' {k}) = weight k := by
  by_cases z : k = 0
  · subst k
    have e : digit ⁻¹' {0} =ᵐ[gamma] (∅ : Set ℝ) := by
      filter_upwards [GaussMap.support] with x hx
      simp [show digit x ≠ 0 from Nat.ne_of_gt (digitPos hx)]
    simp [Measure.real, measure_congr e, weight]
  have kp : 0 < k := Nat.pos_of_ne_zero z
  have e : digit ⁻¹' {k} =ᵐ[gamma] Ioo (1/(k+1:ℝ)) (1/(k:ℝ)) := by
    filter_upwards [GaussMap.support] with x hx
    have p := hx.1.1
    have ne := hx.2.inv.ne_nat k
    rw [mem_preimage, mem_singleton_iff, digit, Nat.floor_eq_iff (by positivity), mem_Ioo,
      one_div_lt (by positivity) p, lt_one_div p (by positivity), one_div]
    constructor
    · exact fun h => ⟨h.2, lt_of_le_of_ne h.1 ne.symm⟩
    · exact fun h => ⟨h.2.le,h.1⟩
  have up : 1/(k:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast kp
  rw [Measure.real, measure_congr e, intervalMass (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith)) up, GaussMap.mass, digitMass k kp,
    ENNReal.toReal_ofReal (pos k)]

lemma average (f : ℝ → ℝ) (hf : Integrable f gamma) :
    ∀ᵐ x ∂gamma, Tendsto (mean G f x) atTop (𝓝 (∫ y, f y ∂gamma)) := by
  obtain ⟨g, conv, _, _, _, _, ec⟩ := birkhoff preserves hf
  have eq := ec (fun A ma hi => ergodicity A ma (fun x _ => Set.ext_iff.mp hi x))
  filter_upwards [conv,eq] with x hx he
  rwa [← he]

def a (x : ℝ) (i : ℕ) := digit (G^[i] x)
def frequency (x : ℝ) (k n : ℕ) :=
  (((Finset.range n).filter (fun i => a x i = k)).card : ℝ) / n

/-- ana.ergodic.digits.proof, step 1. Count all occurrences of each digit. -/
theorem frequencies : ∀ᵐ x ∂gamma, ∀ k : ℕ, Tendsto (frequency x k) atTop (𝓝 (weight k)) := by
  apply ae_all_iff.mpr
  intro k
  have ms := md (measurableSet_singleton k)
  have t := average _ ((integrable_const (1:ℝ)).indicator ms)
  have e : (digit ⁻¹' {k}).indicator (fun _ => (1:ℝ)) =
      (digit ⁻¹' {k}).indicator (1 : ℝ → ℝ) := rfl
  rw [e, integral_indicator_one ms, distribution] at t
  filter_upwards [t] with x hx
  apply hx.congr
  intro n
  unfold mean birkhoffSum frequency a
  simp [Set.indicator]

abbrev law := gamma.map digit

lemma lawMass (k : ℕ) : law.real {k} = weight k := by
  rw [law,Measure.real,Measure.map_apply md (measurableSet_singleton _)]
  exact distribution k

def lf (k : ℕ) := log k

lemma il : Integrable lf law := by
  rw [← Measure.sum_smul_dirac law, integrable_sum_dirac_iff (fun _ => measure_ne_top _ _)]
  apply logMoment.congr
  intro k
  change _ = law.real {k} * ‖log k‖
  rw [lawMass, Real.norm_of_nonneg (by
    cases k with
    | zero => simp
    | succ k => apply Real.log_nonneg; simp), mul_comm]

def factor (k : ℕ) := (1 + 1 / ((k:ℝ)*(k+2))) ^ (log k / log 2)
def geometric (x : ℝ) (n : ℕ) := (∏ i ∈ Finset.range n, (a x i : ℝ)) ^ (1 / (n:ℝ))

lemma firstFactor : factor 0 = 1 := by
  unfold factor
  rw [Nat.cast_zero, Real.log_zero, zero_div, Real.rpow_zero]

lemma productEq : Multipliable (fun k : ℕ => factor (k+1)) ∧
    Real.exp (∑' k, log (factor k)) = ∏' k : ℕ, factor (k+1) := by
  have sf : Summable (fun k => log (factor k)) := by
    apply logMoment.congr
    intro k
    rw [factor, log_rpow (by positivity)]
    unfold weight
    ring
  have fp (i) : 0 < factor i := by unfold factor; positivity
  have tail : Summable (fun k : ℕ => log (factor (k+1))) :=
    (summable_nat_add_iff 1).mpr sf
  have mu := Real.multipliable_of_summable_log (fun i => fp (i+1)) tail
  have e := tprod_eq_zero_mul' (f := factor) mu
  rw [firstFactor,one_mul] at e
  exact ⟨mu,(Real.rexp_tsum_eq_tprod fp sf).trans e⟩

/-- ana.ergodic.digits.proof, step 2. Exponentiate the logarithmic mean. -/
theorem geometricLimit : ∀ᵐ x ∂gamma, Tendsto (geometric x) atTop (𝓝 (∏' k : ℕ, factor (k+1))) := by
  have ml : AEStronglyMeasurable lf law := il.aestronglyMeasurable
  have t := average _ ((integrable_map_measure ml md.aemeasurable).mp il)
  have e : (∫ x, (lf ∘ digit) x ∂gamma) = ∑' k, log (factor k) := by
    simp only [comp_apply]
    rw [← integral_map md.aemeasurable ml, integral_countable il]
    apply tsum_congr
    intro k
    rw [lawMass,smul_eq_mul,factor,log_rpow (by positivity)]
    unfold lf weight
    ring
  rw [e] at t
  rw [← productEq.2]
  filter_upwards [t,GaussMap.support] with x hx hX
  apply hx.rexp.congr
  intro n
  have p (i : ℕ) : (0:ℝ) < a x i := by
    exact_mod_cast (show 0 < a x i from digitPos (maps.iterate i hX))
  rw [geometric, Real.rpow_def_of_pos (Finset.prod_pos fun i _ => p i),
    Real.log_prod (fun i _ => (p i).ne'), ← mul_div_assoc, mul_one]
  rfl

def trunc (m k : ℕ) := min (k:ℝ) (m:ℝ)

lemma truncInt (m : ℕ) : Integrable (trunc m) law := by
  apply (integrable_const (m:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun k => by
    unfold trunc
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_right _ _

lemma truncBound (m : ℕ) : (∑ k ∈ Finset.range m, (k:ℝ) * weight k) ≤
    ∫ x, (trunc m ∘ digit) x ∂gamma := by
  have sm : Summable (fun k => law.real {k} * ‖trunc m k‖) := by
    have h := truncInt m
    rw [← Measure.sum_smul_dirac law] at h
    exact h.summable_of_dirac
  have nn (k) : 0 ≤ trunc m k := by unfold trunc; positivity
  simp_rw [Real.norm_of_nonneg (nn _)] at sm
  simp only [comp_apply]
  rw [← integral_map md.aemeasurable (truncInt m).aestronglyMeasurable,
    integral_countable (truncInt m)]
  simp only [smul_eq_mul]
  refine le_trans (le_of_eq ?_) (sm.sum_le_tsum (Finset.range m)
    (fun k _ => mul_nonneg measureReal_nonneg (nn k)))
  apply Finset.sum_congr rfl
  intro k hk
  rw [lawMass,trunc,min_eq_left (by exact_mod_cast (Finset.mem_range.mp hk).le),mul_comm]

def arithmetic (x : ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, (a x i : ℝ)) / n

/-- ana.ergodic.digits.proof, step 3. Simultaneous lower bounds from all integer cutoffs. -/
theorem arithmeticLimit : ∀ᵐ x ∂gamma, Tendsto (arithmetic x) atTop atTop := by
  have c (m : ℕ) := average _ ((integrable_map_measure (truncInt m).aestronglyMeasurable
    md.aemeasurable).mp (truncInt m))
  filter_upwards [ae_all_iff.mpr c] with x hx
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨m,hm⟩ := (divergent.eventually (eventually_gt_atTop b)).exists
  filter_upwards [(hx m).eventually (lt_mem_nhds (hm.trans_le (truncBound m)))] with n hn
  exact hn.le.trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => min_le_left (a x i : ℝ) (m:ℝ)) (by positivity))

/-- The share of the digit 1 is 0.415…, by comparing powers of 2, 3 and 4. -/
lemma shareOfOne : 0.415 < weight 1 ∧ weight 1 < 0.416 := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have e : weight 1 = log (4/3) / log 2 := by unfold weight; norm_num
  rw [e,lt_div_iff₀ lp,div_lt_iff₀ lp]
  have a : log ((2:ℝ)^83) < log ((4/3:ℝ)^200) := Real.log_lt_log (by positivity) (by norm_num)
  have b : log ((4/3:ℝ)^125) < log ((2:ℝ)^52) := Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at a b
  push_cast at a b
  constructor <;> linarith

/-- ana.ergodic.digits.proof. All three conclusions for Lebesgue almost every
point. The digits are numbered from 0, so a x i is the digit a_{i+1} of the text. -/
theorem digits : (∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),
    Expansion x (a x) ∧ (∀ b, Expansion x b → a x = b) ∧
    (∀ k : ℕ, 1 ≤ k → Tendsto (frequency x k) atTop (𝓝 (weight k))) ∧
    Tendsto (geometric x) atTop (𝓝 (∏' k : ℕ, factor (k+1))) ∧
    Tendsto (arithmetic x) atTop atTop) ∧
    Multipliable (fun k : ℕ => factor (k+1)) ∧ (0.415 < weight 1 ∧ weight 1 < 0.416) := by
  refine ⟨?_,productEq.1,shareOfOne⟩
  have e : Ioo (0:ℝ) 1 =ᵐ[volume] X := by
    filter_upwards [irr] with x hx
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  rw [Measure.restrict_congr_set e]
  apply reverseAC.ae_le
  filter_upwards [GaussMap.support,frequencies,geometricLimit,arithmeticLimit] with x hx h k l
  exact ⟨canonical hx, fun b hb => funext (digitsUnique hb), fun i _ => h i,k,l⟩
end Arche.Lessons.Ergodic.Digits
