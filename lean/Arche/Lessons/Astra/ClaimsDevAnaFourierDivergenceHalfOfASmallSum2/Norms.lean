import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Norms
noncomputable section
open Set Real MeasureTheory Filter

def unit (f : ℝ → ℂ) := Continuous f ∧ Function.Periodic f 1 ∧ ∀ x, ‖f x‖ ≤ 1
def sizes (T : (ℝ → ℂ) → ℂ) := (fun f => ‖T f‖) '' {f | unit f}
def wave (x : ℝ) := Complex.exp (10 * (π:ℂ) * Complex.I * x)
def w (x : ℝ) := 1 + Real.cos (2 * π * x)
lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by simp [wave, Complex.norm_exp]

lemma wave_unit : unit wave := by
  refine ⟨by unfold wave; fun_prop, ?_, fun x => (norm_wave x).le⟩
  intro x
  unfold wave
  push_cast
  rw [mul_add, Complex.exp_add]
  have he := Complex.exp_nat_mul_two_pi_mul_I 5
  norm_num at he
  rw [show 10 * (π:ℂ) * Complex.I * 1 = 5 * (2 * π * Complex.I) by ring,he,mul_one]

lemma w_nonneg (x : ℝ) : 0 ≤ w x := by
  unfold w
  linarith [Real.neg_one_le_cos (2*π*x)]

lemma w_int : ∫ x in (0:ℝ)..1, w x = 1 := by
  unfold w
  rw [intervalIntegral.integral_add (by exact intervalIntegrable_const)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2*π ≠ 0), integral_cos]
  simp

theorem three_norms :
    IsGreatest (sizes (fun f => 3*f 0 - 2*f (1/2))) 5 ∧
    IsGreatest (sizes (fun f => ∫ x in (0:ℝ)..1,
      f x * Complex.exp (-(10 * (π:ℂ) * Complex.I * x)))) 1 ∧
    IsGreatest (sizes (fun f => ∫ x in (0:ℝ)..1, f x * w x)) 1 := by
  refine ⟨⟨⟨wave,wave_unit,?_⟩,?_⟩,⟨⟨wave,wave_unit,?_⟩,?_⟩,
    ⟨⟨fun _ => 1,⟨continuous_const, fun _ => rfl, by simp⟩,?_⟩,?_⟩⟩
  · have half : wave (1/2) = -1 := by
      unfold wave
      push_cast
      rw [show 10 * (π:ℂ) * Complex.I * (1/2) = π * Complex.I + 2 * (2 * π * Complex.I) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      have he := Complex.exp_nat_mul_two_pi_mul_I 2
      norm_num at he
      simp [he]
    simp only [half]
    norm_num [wave]
  · rintro _ ⟨f,hf,rfl⟩
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith [hf.2.2 0,hf.2.2 (1/2)]
  · simp [wave, ← Complex.exp_add]
  · rintro _ ⟨f,hf,rfl⟩
    have h (x : ℝ) : ‖f x * Complex.exp (-(10 * (π:ℂ) * Complex.I * x))‖ ≤ 1 := by
      simpa [norm_mul, Complex.norm_exp] using hf.2.2 x
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (fun x _ => h x)
  · simp only [one_mul, intervalIntegral.integral_ofReal, w_int, Complex.ofReal_one,norm_one]
  · rintro _ ⟨f,hf,rfl⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := w) zero_le_one ?_
      (Continuous.intervalIntegrable (by unfold w; fun_prop) _ _)).trans_eq w_int
    exact .of_forall fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w_nonneg x)]
      exact mul_le_of_le_one_left (w_nonneg x) (hf.2.2 x)

abbrev T := ℕ → (ℝ → ℝ) → ℝ
def diff : T := fun n f => n * (f (1/n) - f 0)
def avg : T := fun n f => n * ∫ x in (0:ℝ)..1/n, f x
def harm : T := fun n f => ∑ k ∈ Finset.range n, (1 / (k+1:ℝ)) * f (1/(k+1:ℝ))
def tri : T := fun n f => 4*n * ∫ x in (0:ℝ)..1/n, (1-n*x)*f x
def bounded (L : T) := ∀ f, ContinuousOn f (Icc 0 1) → ∃ B, ∀ n : ℕ, 1 ≤ n → ‖L n f‖ ≤ B

lemma small {n : ℕ} (hn : 1 ≤ n) : 1/(n:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,div_le_self zero_le_one (by exact_mod_cast hn)⟩

lemma weight (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (0:ℝ)..1/n, 1-n*x) = 1 / (2*n:ℝ) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma estimates (f : ℝ → ℝ) (B : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ B)
    (n : ℕ) (hn : 1 ≤ n) : ‖avg n f‖ ≤ B ∧ ‖tri n f‖ ≤ 2*B := by
  have a := small hn
  have b : 0 < (n:ℝ) := by positivity
  constructor
  · rw [avg,norm_mul,Real.norm_of_nonneg b.le]
    have hi : ‖∫ x in (0:ℝ)..1/n, f x‖ ≤ B * |1/(n:ℝ)-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le a.1] at hx
      exact h x ⟨hx.1.le,hx.2.trans a.2⟩
    rw [sub_zero,abs_of_nonneg a.1] at hi
    exact (mul_le_mul_of_nonneg_left hi b.le).trans_eq (by field_simp)
  · rw [tri,norm_mul,Real.norm_of_nonneg (by positivity)]
    have hi : ‖∫ x in (0:ℝ)..1/n, (1-n*x)*f x‖ ≤
        ∫ x in (0:ℝ)..1/n, (1-n*x)*B := by
      apply intervalIntegral.norm_integral_le_of_norm_le a.1 _ (Continuous.intervalIntegrable
        (by fun_prop) _ _)
      refine .of_forall fun x hx => ?_
      have k : 0 ≤ 1-(n:ℝ)*x := sub_nonneg.mpr (by
        rw [mul_comm]; exact (le_div_iff₀ b).mp hx.2)
      rw [norm_mul,Real.norm_of_nonneg k]
      exact mul_le_mul_of_nonneg_left (h x ⟨hx.1.le,hx.2.trans a.2⟩) k
    rw [intervalIntegral.integral_mul_const,weight n hn] at hi
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*(n:ℝ))).trans_eq (by field_simp; ring)

theorem which_stay_bounded : ¬ bounded diff ∧ bounded avg ∧ ¬ bounded harm ∧ bounded tri := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨B,hB⟩ := h Real.sqrt Real.continuous_sqrt.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_gt (B^2)
    have p : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
    have ht := hB n (by exact_mod_cast (show 0 < (n:ℝ) from p))
    rw [diff,Real.sqrt_zero,sub_zero,Real.norm_of_nonneg (by positivity)] at ht
    have e : ((n:ℝ)*Real.sqrt (1/n))^2 = n := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
    nlinarith [show 0 ≤ (n:ℝ)*Real.sqrt (1/n) by positivity]
  · intro f hf
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨B, fun n hn => (estimates f B hB n hn).1⟩
  · intro h
    obtain ⟨B,hB⟩ := h (fun _ => 1) continuousOn_const
    obtain ⟨n,hn,hgt⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop B))).exists
    have he := (le_abs_self _).trans (hB n hn)
    simp [harm] at he
    exact hgt.not_ge (by simpa using he)
  · intro f hf
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨2*B, fun n hn => (estimates f B hB n hn).2⟩

def realSizes (L : T) (n : ℕ) := (fun f => ‖L n f‖) ''
  {f | ContinuousOn f (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ 1}

theorem four_norms (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (realSizes diff n) (2*n) ∧ IsGreatest (realSizes avg n) 1 ∧
    IsGreatest (realSizes harm n) (∑ k ∈ Finset.range n, 1/(k+1:ℝ)) ∧
    IsGreatest (realSizes tri n) 2 := by
  have p : 0 < (n:ℝ) := by positivity
  have u : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ‖(1:ℝ)‖ ≤ 1 := ⟨continuousOn_const,by simp⟩
  refine ⟨⟨⟨fun x => Real.cos (π*n*x),⟨by fun_prop,fun x _ => Real.abs_cos_le_one _⟩,?_⟩,?_⟩,
    ⟨⟨_,u,?_⟩,?_⟩,⟨⟨_,u,?_⟩,?_⟩,⟨⟨_,u,?_⟩,?_⟩⟩
  · simp only [diff,show π*n*(1/(n:ℝ)) = π by field_simp,mul_zero,Real.cos_pi,Real.cos_zero]
    rw [norm_mul,Real.norm_of_nonneg p.le]
    norm_num
    ring
  · rintro _ ⟨f,⟨_,hf⟩,rfl⟩
    change ‖diff n f‖ ≤ 2*n
    rw [diff,norm_mul,Real.norm_of_nonneg p.le,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ p.le
    exact (norm_sub_le _ _).trans ((add_le_add (hf _ (small hn))
      (hf 0 ⟨le_rfl,zero_le_one⟩)).trans_eq (by norm_num))
  · simp only [avg,intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero]
    rw [show (n:ℝ)*(1/n) = 1 by field_simp,norm_one]
  · rintro _ ⟨f,⟨_,hf⟩,rfl⟩
    exact (estimates f 1 hf n hn).1
  · simp only [harm,mul_one]
    exact Real.norm_of_nonneg (by positivity)
  · rintro _ ⟨f,⟨_,hf⟩,rfl⟩
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(k+1:ℝ))]
    exact mul_le_of_le_one_right (by positivity) (hf _ ⟨by positivity, div_le_self zero_le_one (by simp)⟩)
  · simp only [tri,mul_one,weight n hn]
    rw [show 4*(n:ℝ)*(1/(2*n)) = 2 by field_simp; ring]
    norm_num
  · rintro _ ⟨f,⟨_,hf⟩,rfl⟩
    exact (estimates f 1 hf n hn).2.trans_eq (by norm_num)

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Norms
