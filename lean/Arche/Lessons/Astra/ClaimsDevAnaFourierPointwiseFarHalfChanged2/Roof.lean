import Arche.Lessons.FourierPointwise.Absolutely
open Filter Topology Set
open scoped Real
open Arche.Lessons.FourierPointwise Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Roof

def f (x : ℝ) : ℂ := ((|Real.cos (2*π*x)| - Real.cos (2*π*x) : ℝ) : ℂ)

lemma cont : Continuous f := by unfold f; fun_prop

lemma per : Function.Periodic f 1 := by
  intro x
  simp [f,mul_add,Real.cos_add_two_pi]

lemma even (x : ℝ) : f (1-x) = f x := by
  simp [f,show 2*π*(1-x) = - (2*π*x) + 2*π by ring,Real.cos_add_two_pi]

lemma near (x : ℝ) (hx : |x| < 1/10) : f x = 0 := by
  have a := abs_lt.mp hx
  have b := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2*π*x)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  simp [f,abs_of_nonneg b]

lemma conv (x : ℝ) : Tendsto (fun N => S f N x) atTop (𝓝 (f x)) := by
  refine (Absolutely.absolutely per (α := 1) (L := 4*π) (by norm_num) ?_).2.tendsto_at x
  intro a b
  unfold f
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Real.rpow_one]
  have h := Real.abs_cos_sub_cos_le (2*π*a) (2*π*b)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  have u := (abs_abs_sub_abs_le_abs_sub _ _).trans h
  rw [abs_le] at h u ⊢
  constructor <;> linarith

lemma symm (n : ℤ) : coeff f n = coeff f (-n) := by
  have a := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x => f x * wave (-n) x) 1
  simp only [sub_self,sub_zero] at a
  rw [coeff,coeff,← a]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [even,show 1-x = -x+1 by ring,wave_per,wave_neg]

lemma analytic (M : ℕ) : AnalyticOnNhd ℝ (S f M) univ := by
  intro x _
  unfold S
  apply Finset.analyticAt_fun_sum
  intro i _
  refine analyticAt_const.mul ?_
  unfold wave
  apply analyticAt_cexp.restrictScalars.comp
  exact analyticAt_const.mul (Complex.ofRealCLM.analyticAt x)

lemma step (N : ℕ) (x : ℝ) :
    S f (N+1) x = S f N x + coeff f (N+1) * (wave (N+1) x + wave (-(N+1)) x) := by
  rw [S,S,pair,pair,Finset.sum_range_succ,← symm ((N:ℤ)+1)]
  ring

lemma not_final : ¬ ∃ M, ∀ N ≥ M, S f N 0 = 0 := by
  rintro ⟨M,hM⟩
  have vanish (N : ℕ) (h : M ≤ N) : coeff f (N+1) = 0 := by
    have a := step N 0
    rw [hM (N+1) (by omega),hM N h,wave_at,wave_at] at a
    linear_combination -a/2
  have eq : S f M = f := by
    funext x
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (conv x) ?_
    filter_upwards [eventually_ge_atTop M] with N h
    induction N,h using Nat.le_induction with
    | base => rfl
    | succ N h ih => rw [step,vanish N h,zero_mul,add_zero]; exact ih
  have a := analytic M
  rw [eq] at a
  have b : f = fun _ => 0 := by
    refine a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := 0) ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/10)] with x hx
    exact near x (by simpa [Metric.mem_ball,Real.dist_eq] using hx)
  have t := congrFun b (1/2)
  norm_num [f,show 2*π*(1/2) = π by ring] at t

theorem equal_in_the_end :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧ Function.Periodic f 1 ∧
      Function.Periodic g 1 ∧ (∀ x, |x| < 1/10 → f x = g x) ∧
      Tendsto (fun N => S f N 0 - S g N 0) atTop (𝓝 0) ∧
      ¬ ∃ M, ∀ N ≥ M, S f N 0 = S g N 0 := by
  refine ⟨f,fun _ => 0,cont,continuous_const,fun x => per x,fun _ => rfl,near,?_⟩
  have z (N : ℕ) : S (fun _ => 0) N 0 = 0 := by simp [S,coeff]
  simp only [z,sub_zero]
  exact ⟨by simpa only [near 0 (by norm_num)] using conv 0,not_final⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Roof
end
