import Mathlib
import Arche.Lessons.Univalent.Approximation

open Set MeasureTheory Real
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.ThirdCoefficient
open Defs SharedB

/-- The parameter `m` with `m (1 - log m) = I`. -/
lemma parameter {J : ℝ} (h0 : 0 < J) (h1 : J ≤ 1) : ∃ m, 0 < m ∧ m ≤ 1 ∧ m * (1 - log m) = J := by
  have c : ContinuousOn (fun m : ℝ => m - m * log m) (Icc 0 1) :=
    (continuous_id.sub continuous_mul_log).continuousOn
  obtain ⟨m,hm,e⟩ := intermediate_value_Icc zero_le_one c (show J ∈ Icc _ _ by simp [h0.le,h1])
  have e' : m - m * log m = J := e
  refine ⟨m,lt_of_le_of_ne hm.1 ?_,hm.2,by linarith⟩
  rintro rfl
  simp at e'
  exact h0.ne e'

/-- The first step: an inequality for a function with values between zero and one. -/
lemma step1 {C : ℝ → ℝ} (h0 : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ C x) (h1 : ∀ x ∈ Ioc (0:ℝ) 1, C x ≤ 1)
    (i : IntervalIntegrable C volume 0 1)
    (j : IntervalIntegrable (fun x => C x ^ 2 * x) volume 0 1) :
    (∫ x in (0:ℝ)..1, C x) ^ 2 - ∫ x in (0:ℝ)..1, C x ^ 2 * x ≤ 1 / 2 := by
  set J := ∫ x in (0:ℝ)..1, C x with hJ
  have K0 : 0 ≤ ∫ x in (0:ℝ)..1, C x ^ 2 * x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx => mul_nonneg (sq_nonneg _) hx.1.le
  have J0 : 0 ≤ J := by
    rw [hJ,intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc h0
  have J1 : J ≤ 1 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i
      (intervalIntegrable_const (c := (1:ℝ))) fun x hx => h1 x (Ioo_subset_Ioc_self hx)
    simpa using this
  rcases J0.eq_or_lt with z | pos
  · rw [← z]; linarith
  obtain ⟨m,m0,m1,em⟩ := parameter pos J1
  have sub1 : uIcc 0 m ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le m0.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl m1
  have sub2 : uIcc m 1 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le m1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc m0.le le_rfl
  have i1 := i.mono_set sub1
  have i2 := i.mono_set sub2
  have low : 2*m*(∫ x in (0:ℝ)..m, C x) - 3/2*m^2 ≤ ∫ x in (0:ℝ)..m, C x ^ 2 * x := by
    have p : IntervalIntegrable (fun x : ℝ => 2*m - x) volume 0 m :=
      (by fun_prop : Continuous fun x : ℝ => 2*m - x).intervalIntegrable _ _
    have e : (∫ x in (0:ℝ)..m, (2*m*C x - (2*m - x))) = 2*m*(∫ x in (0:ℝ)..m, C x) - 3/2*m^2 := by
      rw [intervalIntegral.integral_sub (i1.const_mul _) p,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by simp) (by simp)]
      simp
      ring
    rw [← e]
    apply intervalIntegral.integral_mono_on_of_le_Ioo m0.le ((i1.const_mul _).sub p) (j.mono_set sub1)
    intro x hx
    have a := h0 x ⟨hx.1,(hx.2.trans_le m1).le⟩
    have b := h1 x ⟨hx.1,(hx.2.trans_le m1).le⟩
    have : 0 ≤ (1 - C x) * (2*m - x*(1 + C x)) := by
      apply mul_nonneg (by linarith)
      nlinarith [hx.1,hx.2]
    nlinarith
  have high : 2*m*(∫ x in m..1, C x) + m^2*log m ≤ ∫ x in m..1, C x ^ 2 * x := by
    have ne : ∀ x ∈ uIcc m 1, x ≠ 0 := fun x hx => by
      rw [uIcc_of_le m1] at hx; exact (m0.trans_le hx.1).ne'
    have p : IntervalIntegrable (fun x : ℝ => m^2 * x⁻¹) volume m 1 :=
      (intervalIntegral.intervalIntegrable_inv ne continuousOn_id).const_mul _
    have e : (∫ x in m..1, (2*m*C x - m^2 * x⁻¹)) = 2*m*(∫ x in m..1, C x) + m^2*log m := by
      rw [intervalIntegral.integral_sub (i2.const_mul _) p,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,integral_inv_of_pos m0 one_pos,
        one_div,log_inv]
      ring
    rw [← e]
    apply intervalIntegral.integral_mono_on_of_le_Ioo m1 ((i2.const_mul _).sub p) (j.mono_set sub2)
    intro x hx
    have xp := m0.trans hx.1
    have : 0 ≤ (x * C x - m)^2 * x⁻¹ := by positivity
    have e : (x * C x - m)^2 * x⁻¹ = C x^2 * x - 2*m*C x + m^2 * x⁻¹ := by field_simp; ring
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (j.mono_set sub1) (j.mono_set sub2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2] at hJ
  set v := -log m
  have v0 : 0 ≤ v := neg_nonneg.mpr (log_nonpos m0.le m1)
  have ev : m = exp (-v) := by simp [v,exp_log m0]
  have eJ : J = m * (1+v) := by rw [← em]; ring
  have key : m^2 * (v^2 + v + 1/2) ≤ 1/2 := by
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ 2*v by linarith)
    have : m^2 * exp (2*v) = 1 := by
      rw [ev,← exp_natCast_mul,← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg m)]
  have lv : log m = -v := by simp [v]
  rw [lv] at high
  nlinarith

variable {f : ℂ → ℂ}

/-- The second step: the estimate of the real part. -/
lemma realCase (hf : S f) : (coeff f 3).re ≤ 3 := by
  have lim : ∀ ε > 0, (coeff f 3).re ≤ 3 + 5*ε + ε^2 := by
    intro ε he
    obtain ⟨r,r0,r1,κ,st,nκ,e1,e2⟩ := Approximation.approximation hf he
    let C := fun x => if x ≤ r then 0 else |(κ x).re|
    have eC : EqOn (fun x => |(κ x).re|) C (uIoc r 1) := fun x hx => by
      rw [uIoc_of_le r1.le] at hx
      simp [C,not_le.mpr hx.1]
    have zC : EqOn (fun _ => (0:ℝ)) C (uIoc 0 r) := fun x hx => by
      rw [uIoc_of_le r0.le] at hx
      simp [C,hx.2]
    have eC2 : EqOn (fun x => |(κ x).re|^2*x) (fun x => C x^2*x) (uIoc r 1) := fun x hx => by
      simp only [← eC hx]
    have zC2 : EqOn (fun _ => (0:ℝ)) (fun x => C x^2*x) (uIoc 0 r) := fun x hx => by
      simp only [← zC hx]; simp
    have i1 : IntervalIntegrable (fun x => |(κ x).re|) volume r 1 :=
      st.integrable (G := fun _ c => |c.re|) fun _ => continuous_const
    have i2 : IntervalIntegrable (fun x => |(κ x).re|^2*x) volume r 1 :=
      st.integrable (G := fun x c => |c.re|^2*x) fun _ => by fun_prop
    have i3 : IntervalIntegrable (fun x => κ x) volume r 1 :=
      st.integrable (G := fun _ c => c) fun _ => continuous_const
    have i4 : IntervalIntegrable (fun x => κ x^2*x) volume r 1 :=
      st.integrable (G := fun x c => c^2*x) fun _ => by fun_prop
    have j0 : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 r := intervalIntegrable_const
    have key := step1 (C := C)
      (fun x _ => by simp only [C]; split_ifs <;> positivity)
      (fun x hx => by
        simp only [C]
        split_ifs with h
        · exact zero_le_one
        · exact (Complex.abs_re_le_norm _).trans_eq (nκ x ⟨(not_le.mp h).le,hx.2⟩))
      ((j0.congr zC).trans (i1.congr eC)) ((j0.congr zC2).trans (i2.congr eC2))
    rw [← intervalIntegral.integral_add_adjacent_intervals (j0.congr zC) (i1.congr eC),
      ← intervalIntegral.integral_add_adjacent_intervals (j0.congr zC2) (i2.congr eC2),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => zC hx),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => eC hx),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => zC2 hx),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => eC2 hx),
      intervalIntegral.integral_zero,zero_add,zero_add] at key
    set J := ∫ x in r..1, |(κ x).re|
    set K := ∫ x in r..1, |(κ x).re|^2*x
    have J0 : 0 ≤ J := intervalIntegral.integral_nonneg r1.le fun _ _ => abs_nonneg _
    have J1 : J ≤ 1 := by
      have := intervalIntegral.integral_mono_on r1.le i1
        (intervalIntegrable_const (c := (1:ℝ))) fun x hx =>
          (Complex.abs_re_le_norm _).trans_eq (nκ x hx)
      rw [intervalIntegral.integral_const] at this
      simp only [smul_eq_mul,mul_one] at this
      linarith
    have re1 : (∫ x in r..1, κ x).re = ∫ x in r..1, (κ x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm i3).symm
    have a1 : |(∫ x in r..1, κ x).re| ≤ J := by
      rw [re1]; exact intervalIntegral.abs_integral_le_integral_abs r1.le
    have re2 : (∫ x in r..1, κ x^2*x).re = 2*K - (1-r^2)/2 := by
      have e : (∫ x in r..1, κ x^2*x).re = ∫ x in r..1, (κ x^2*x).re :=
        (Complex.reCLM.intervalIntegral_comp_comm i4).symm
      rw [e,intervalIntegral.integral_congr (g := fun x => 2*(|(κ x).re|^2*x) - x)
        (fun x hx => ?_),intervalIntegral.integral_sub (i2.const_mul 2) (by simp),
        intervalIntegral.integral_const_mul,integral_id,one_pow]
      rw [uIcc_of_le r1.le] at hx
      have n := nκ x hx
      have n2 : (κ x).re^2 + (κ x).im^2 = 1 := by
        have : Complex.normSq (κ x) = 1 := by rw [Complex.normSq_eq_norm_sq,n,one_pow]
        rw [Complex.normSq_apply] at this
        linarith
      change (κ x^2*x).re = 2*(|(κ x).re|^2*x) - x
      rw [sq_abs]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,sq]
      linear_combination -x*n2
    have b1 : |(coeff f 2).re| ≤ 2*J + ε := by
      have h := (Complex.abs_re_le_norm _).trans e1
      simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,
        sub_zero] at h
      rw [abs_le] at h a1 ⊢
      constructor <;> linarith
    have b2 : (coeff f 2^2).re ≤ (2*J+ε)^2 := by
      rw [sq,Complex.mul_re]
      nlinarith [sq_le_sq' (abs_le.mp b1).1 (abs_le.mp b1).2,mul_self_nonneg (coeff f 2).im]
    have b3 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans e2)
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re (2:ℂ),Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,sub_zero,re2] at b3
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr J1),sq_nonneg r]
  have t : Filter.Tendsto (fun ε : ℝ => 3 + 5*ε + ε^2) (nhdsWithin 0 (Ioi 0))
      (nhds (3 + 5*0 + 0^2)) :=
    (by fun_prop : Continuous fun ε : ℝ => 3 + 5*ε + ε^2).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto t (by filter_upwards [self_mem_nhdsWithin] with ε he using lim ε he)
  simpa using this

/-- The second step: rotate the function so that the third coefficient is real. -/
lemma step2 (hf : S f) : ‖coeff f 3‖ ≤ 3 := by
  obtain ⟨c,hc,e⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c^2 * coeff f 3 = ‖coeff f 3‖ := by
    refine ⟨Complex.exp ((-(Complex.arg (coeff f 3))/2 : ℝ) * Complex.I),
      Complex.norm_exp_ofReal_mul_I _,?_⟩
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (coeff f 3)]
    rw [← Complex.exp_natCast_mul,mul_left_comm,← Complex.exp_add]
    have : ((2:ℕ):ℂ) * (((-(Complex.arg (coeff f 3))/2 : ℝ):ℂ) * Complex.I)
        + (Complex.arg (coeff f 3) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this,Complex.exp_zero,mul_one]
  obtain ⟨s,co⟩ := Operations.rotate hf hc
  have c3 : coeff (fun z => conj c * f (c*z)) 3 = ‖coeff f 3‖ := (co 3).trans e
  have := realCase s
  rwa [c3,Complex.ofReal_re] at this

/-- The third step. -/
lemma step3 (hf : S f) : ‖coeff f 3 - coeff f 2^2‖ ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨r,r0,r1,κ,st,nκ,-,e2⟩ := Approximation.approximation hf he
  have b : ‖∫ x in r..1, κ x^2*x‖ ≤ ∫ x in r..1, x :=
    intervalIntegral.norm_integral_le_of_norm_le r1.le (Filter.Eventually.of_forall fun x hx => by
      rw [norm_mul,norm_pow,nκ x (Ioc_subset_Icc_self hx),one_pow,one_mul,Complex.norm_real,
        Real.norm_of_nonneg (r0.trans hx.1).le]) (by simp)
  rw [integral_id,one_pow] at b
  have e : coeff f 3 - coeff f 2^2 = (coeff f 3 - coeff f 2^2 + 2*∫ x in r..1, κ x^2*x)
      - 2*∫ x in r..1, κ x^2*x := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  nlinarith [sq_nonneg r]

/-- ana.univalent.loewner.proof. The integrals of the approximation theorem, estimated with a
pointwise bound that has one free parameter. -/
theorem loewner : (∀ f, S f → ‖coeff f 3‖ ≤ 3 ∧ ‖coeff f 3 - coeff f 2^2‖ ≤ 1) ∧
    S koebe ∧ ‖coeff koebe 3‖ = 3 ∧ ‖coeff koebe 3 - coeff koebe 2^2‖ = 1 := by
  refine ⟨fun f hf => ⟨step2 hf,step3 hf⟩,koebe_mem,?_,?_⟩
  · rw [koebe_coeff]; simp
  · rw [koebe_coeff,koebe_coeff]; norm_num

end Arche.Lessons.Univalent.ThirdCoefficient
