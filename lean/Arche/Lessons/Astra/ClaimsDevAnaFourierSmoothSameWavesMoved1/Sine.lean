import Arche.Lessons.FourierPointwise.Gibbs

open Real Set Filter intervalIntegral MeasureTheory
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine
open Arche.Lessons.FourierPointwise.Shared
open Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.Gibbs

def area : ℝ := ∫ t in (0:ℝ)..π, sin t / t

def term (i : ℕ) (u : ℝ) := (-1:ℝ)^i * u^(2*i) / (Nat.factorial (2*i+1))
def approxArea (n : ℕ) : ℝ := ∑ i ∈ Finset.range n,
  (-1:ℝ)^i * (π^(2*i+1)/(2*(i:ℝ)+1)) / (Nat.factorial (2*i+1))

lemma poly (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, term i x) * x =
    ∑ i ∈ Finset.range n, (-1:ℝ)^i * x^(2*i+1) / (Nat.factorial (2*i+1)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term,pow_succ]
  ring

lemma integral_poly (n : ℕ) :
    (∫ x in (0:ℝ)..π, ∑ i ∈ Finset.range n, term i x) = approxArea n := by
  rw [integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by unfold term; fun_prop) _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
  simp

lemma bracket : approxArea 8 ≤ area ∧ area ≤ approxArea 9 := by
  have int (n : ℕ) : IntervalIntegrable (fun x => ∑ i ∈ Finset.range n, term i x) volume 0 π :=
    Continuous.intervalIntegrable (by unfold term; fun_prop) _ _
  rw [← integral_poly,← integral_poly]
  constructor
  · refine integral_mono_on_of_le_Ioo pi_pos.le (int 8) quot_int fun x hx => ?_
    rw [le_div_iff₀ hx.1,poly]
    exact (sum_lt_sin_of_pos hx.1 (by decide) (by decide)).le
  · refine integral_mono_on_of_le_Ioo pi_pos.le quot_int (int 9) fun x hx => ?_
    rw [div_le_iff₀ hx.1,poly]
    exact (sin_lt_sum_of_pos hx.1 (by decide)).le

lemma decimal : 1.8519 < area ∧ area < 1.852 := by
  have lo (i : ℕ) : (3.141592:ℝ)^i ≤ π^i := by gcongr; exact pi_gt_d6.le
  have hi (i : ℕ) : π^i ≤ (3.141593:ℝ)^i := by gcongr; exact pi_lt_d6.le
  constructor
  · refine lt_of_lt_of_le ?_ bracket.1
    norm_num [approxArea,Finset.sum_range_succ,Nat.factorial]
    linarith only [lo 1,hi 3,lo 5,hi 7,lo 9,hi 11,lo 13,hi 15]
  · refine lt_of_le_of_lt bracket.2 ?_
    norm_num [approxArea,Finset.sum_range_succ,Nat.factorial]
    linarith only [hi 1,lo 3,hi 5,lo 7,hi 9,lo 11,hi 13,lo 15,hi 17]

lemma correction {z : ℝ} (hz : 0 < z) (lt : z < 2) :
    (sin z)⁻¹ - z⁻¹ < 1 := by
  have h : 0 < sin z := Real.sin_pos_of_pos_of_lt_pi hz (by linarith [pi_gt_three])
  have lt' : z*(1+z) < 6 := by nlinarith
  have h' := mul_lt_mul_of_pos_left lt' (sq_pos_of_pos hz)
  field_simp
  nlinarith [mul_lt_mul_of_pos_left (Real.sin_gt_sub_cube hz) (show 0 < 1+z by positivity)]

lemma arch (n : ℕ) {x : ℝ} (hx : 0 < x) (hhalf : x ≤ 1/2)
    (hx' : x ≤ 1/(2*n+1 : ℝ)) : s n x < G := by
  let c : ℝ := (2*n+1)*π
  have hc : 0 < c := by unfold c; positivity
  have maxx : c*x ≤ π := by
    have := (le_div_iff₀ (by positivity : 0 < (2*n+1:ℝ))).mp hx'
    unfold c
    nlinarith [mul_le_mul_of_nonneg_right this pi_pos.le]
  have cmp (t : ℝ) (ht : t ∈ Ioc 0 x) :
      D n t - 1 < (2*n+1 : ℝ)*sinc (c*t) := by
    have ht' := ht.2.trans hhalf
    have hz : 0 < π*t := mul_pos pi_pos ht.1
    have hz' : π*t < 2 := by nlinarith [pi_lt_four,mul_le_mul_of_nonneg_left ht' pi_pos.le]
    have lt := correction hz hz'
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_pos hc ht.1).le ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans maxx)
    have bound : sin (c*t)*((sin (π*t))⁻¹ - (π*t)⁻¹) < 1 := by
      rcases hsin.eq_or_lt with h|h
      · rw [← h,zero_mul]; norm_num
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left lt h) (by simpa using sin_le_one (c*t))
    rw [D_quot n ht.1 ht',sinc_of_ne_zero (mul_pos hc ht.1).ne',
      show (2*n+1 : ℝ)*(sin (c*t)/(c*t)) = sin (c*t)*(π*t)⁻¹ by
        unfold c; field_simp,div_eq_mul_inv]
    change sin (c*t)*_ - 1 < _
    linarith
  have cmp' := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => D n t - 1) (g := fun t => (2*n+1 : ℝ)*sinc (c*t))
    hx ((D_cont n).sub continuous_const).continuousOn
    (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id'))).continuousOn
    (fun t ht => (cmp t ht).le) ⟨x,right_mem_Icc.mpr hx.le,cmp x (right_mem_Ioc.mpr hx)⟩
  rw [intervalIntegral.integral_sub ((D_cont n).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,intervalIntegral.integral_const_mul,
    integral_comp_mul_left sinc hc.ne',mul_zero,smul_eq_mul] at cmp'
  have bound : (∫ t in (0:ℝ)..c*x, sinc t) ≤ area := by
    have eq : area = ∫ t in (0:ℝ)..π, sinc t := by
      unfold area
      rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (sinc_of_ne_zero ht.1.ne').symm
    rw [eq]
    refine intervalIntegral.integral_mono_interval le_rfl (mul_pos hc hx).le maxx ?_
      (continuous_sinc.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [sinc_of_ne_zero ht.1.ne']
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) ht.1.le
  rw [s_eq]
  refine lt_of_lt_of_le cmp' ?_
  change _ ≤ 1/π * area
  rw [← mul_assoc,show (2*n+1 : ℝ)*c⁻¹ = 1/π by unfold c; field_simp]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

lemma global_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : s n x < G := by
  have eq : s n x = s n (Int.fract x) := by
    have := ((s_per n).int_mul ⌊x⌋) (Int.fract x)
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  rw [eq]
  have low : 1/2 < G := by linarith [G_big]
  rcases le_total (Int.fract x) (1/2) with h|h
  · rcases (Int.fract_nonneg x).eq_or_lt with e|pos
    · rw [← e]
      simp [s,sines]
      linarith
    rcases le_total (Int.fract x) (1/(2*n+1 : ℝ)) with first|later
    · exact arch n pos h first
    have half : 1/(2*n+1:ℝ) ≤ 1/2 := by
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have max := arch n (by positivity) half le_rfl
    rw [at_first] at max
    linarith [(left_half n pos.le h).2]
  · exact lt_of_le_of_lt (right_half n h (Int.fract_lt_one x).le) low

def sineSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, sin (2*π*k*x) / k

lemma sine_eq (n : ℕ) (x : ℝ) : sineSum n x = π * s n x := by
  rw [sineSum,sum_shift,s,sines,mul_div_cancel₀ _ pi_ne_zero]
  push_cast
  rfl

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, sineSum n x < area) ∧
    1.851 < area ∧ area < 1.852 ∧
    Tendsto (fun n : ℕ => sineSum n (1/(2*n+1))) atTop (𝓝 area) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, cos (2*π*k*0) / k) atTop atTop := by
  have e : π*G = area := by unfold G area; field_simp
  refine ⟨?_,by linarith [decimal.1],decimal.2,?_,?_⟩
  · intro n hn x
    rw [sine_eq,← e]
    exact mul_lt_mul_of_pos_left (global_bound n hn x) pi_pos
  · have dz : Tendsto (fun n : ℕ => 1 / (2*n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
    simpa only [sine_eq,at_first,sub_zero,e] using (J_lim.sub dz).const_mul π
  · simpa only [sum_shift,Nat.cast_add,Nat.cast_one,mul_zero,cos_zero] using
      tendsto_sum_range_one_div_nat_succ_atTop

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine
