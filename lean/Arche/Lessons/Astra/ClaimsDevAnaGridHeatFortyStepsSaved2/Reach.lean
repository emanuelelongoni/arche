import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Reach

open Real Filter MeasureTheory
open scoped Topology
noncomputable section

/-- All 21 positions are available, including the centre. Weights may vary with k. -/
def offsets : Finset ℤ := Finset.Icc (-10) 10

def step (a : ℝ → ℤ → ℝ) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ m ∈ offsets, a k m * f (x - m * (100*k))

def table (a : ℝ → ℤ → ℝ) (f : ℝ → ℝ) (x t : ℝ) (n : ℕ) :=
  (step a (t/n))^[n] f x

/-- The one-dimensional heat kernel solution. -/
def heat (f : ℝ → ℝ) (x t : ℝ) :=
  ∫ y, (Real.sqrt (4*π*t))⁻¹ * exp (-(x-y)^2/(4*t)) * f y

/-- The computed value is controlled only by values within the reach of n steps. -/
lemma reach (a : ℝ → ℤ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (f : ℝ → ℝ) (M : ℝ) (n : ℕ) (x : ℝ)
    (h : ∀ y, |y-x| ≤ n*1000*k → |f y| ≤ M) :
    |(step a k)^[n] f x| ≤ (∑ m ∈ offsets, |a k m|)^n * M := by
  induction n generalizing x with
  | zero => simpa using h x (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, pow_succ', mul_assoc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (ih _ ?_) (abs_nonneg _)
    intro y hy
    apply h
    have hm' : |(m:ℝ)| ≤ 10 := by
      have h' := Finset.mem_Icc.mp hm
      exact_mod_cast (abs_le.mpr h' : |m| ≤ 10)
    have shift : |x - m * (100*k) - x| ≤ 1000*k := by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 100*k)]
      linarith [mul_le_mul_of_nonneg_right hm' hk]
    push_cast
    linarith [abs_sub_le y (x-m*(100*k)) x]

lemma fixedReach (a : ℝ → ℤ → ℝ) (f : ℝ → ℝ) (x t M : ℝ) (ht : 0 < t)
    (h : ∀ y, |y-x| ≤ 1000*t → |f y| ≤ M) (n : ℕ) (hn : 0 < n) :
    |table a f x t n| ≤ (∑ m ∈ offsets, |a (t/n) m|)^n * M := by
  apply reach _ _ (by positivity)
  rwa [show (n:ℝ)*1000*(t/n) = 1000*t by field_simp]

private def tent (p y : ℝ) := max 0 (1 - |y-p|)

/-- One fire works for every choice of weights, even when they are all positive. -/
theorem fire (x t : ℝ) (ht : 0 < t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y, |y-x| ≤ 1000*t → f y = 0) ∧ 0 < heat f x t ∧
      ∀ a : ℝ → ℤ → ℝ, (∀ n : ℕ, 0 < n → table a f x t n = 0) ∧
        ¬ Tendsto (table a f x t) atTop (𝓝 (heat f x t)) := by
  let p := x + 1000*t + 2
  have hc : Continuous (tent p) := by unfold tent; fun_prop
  have comp : HasCompactSupport (tent p) := by
    refine HasCompactSupport.intro (K := Set.Icc (p-1) (p+1)) isCompact_Icc ?_
    intro y hy
    apply max_eq_left
    have h : ¬ |y-p| ≤ 1 := fun e => hy ⟨by linarith [(abs_le.mp e).1], by linarith [(abs_le.mp e).2]⟩
    linarith
  have nonneg (y : ℝ) : 0 ≤ tent p y := le_max_left _ _
  have far (y : ℝ) (hy : |y-x| ≤ 1000*t) : tent p y = 0 := by
    apply max_eq_left
    unfold p
    linarith [neg_le_abs (y-(x+1000*t+2)), le_abs_self (y-x)]
  have pos : 0 < heat (tent p) x t := by
    let K (y : ℝ) := (Real.sqrt (4*π*t))⁻¹ * exp (-(x-y)^2/(4*t))
    have kp (y : ℝ) : 0 < K y := by unfold K; positivity
    have kc : Continuous K := by unfold K; fun_prop
    apply (kc.mul hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      comp.mul_left (fun y => mul_nonneg (kp y).le (nonneg y)) (x := p)
    have e : tent p p = 1 := by simp [tent]
    exact mul_ne_zero (kp p).ne' (e.trans_ne one_ne_zero)
  refine ⟨tent p,hc,comp,nonneg,far,pos,fun a => ?_⟩
  have z (n : ℕ) (hn : 0 < n) : table a (tent p) x t n = 0 := by
    have h := fixedReach a (tent p) x t 0 ht (fun y hy => by simp [far y hy]) n hn
    simpa using h
  refine ⟨z,fun h => pos.ne ?_⟩
  have lim : Tendsto (table a (tent p) x t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn using (z n hn).symm)
  exact tendsto_nhds_unique lim h

/-- The uniform average asks all twenty neighbours and the centre. It does not
amplify bounded data, even under arbitrarily many iterations. -/
def uniform (_ : ℝ) (_ : ℤ) := (1:ℝ)/21

lemma mass (k : ℝ) : ∑ m ∈ offsets, |uniform k m| = 1 := by
  norm_num [uniform, offsets, Int.card_Icc]

theorem certificate :
    (∀ x t : ℝ, 0 < t →
      ∃ f : ℝ → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
        (∀ y, |y-x| ≤ 1000*t → f y = 0) ∧ 0 < heat f x t ∧
        ∀ a : ℝ → ℤ → ℝ, (∀ n : ℕ, 0 < n → table a f x t n = 0) ∧
          ¬ Tendsto (table a f x t) atTop (𝓝 (heat f x t))) ∧
    (∀ k, (∀ m ∈ offsets, 0 < uniform k m) ∧ ∑ m ∈ offsets, uniform k m = 1) ∧
    (∀ k : ℝ, 0 < k → ∀ (f : ℝ → ℝ) (M : ℝ), (∀ y, |f y| ≤ M) →
      ∀ (n : ℕ) (x : ℝ), |(step uniform k)^[n] f x| ≤ M) ∧
    (∀ x t : ℝ, 0 < t → ∀ f : ℝ → ℝ, Continuous f →
      ∃ M : ℝ, ∀ n : ℕ, 0 < n → |table uniform f x t n| ≤ M) := by
  refine ⟨fire, fun k => ⟨fun _ _ => by unfold uniform; norm_num, ?_⟩, ?_, ?_⟩
  · simpa [uniform] using mass k
  · intro k hk f M h n x
    simpa only [mass,one_pow,one_mul] using reach uniform k hk.le f M n x (fun y _ => h y)
  · intro x t ht f hf
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := x-1000*t) (b := x+1000*t)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨M,fun n hn => ?_⟩
    have localBound (y : ℝ) (hy : |y-x| ≤ 1000*t) : |f y| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact hM y ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
    simpa only [mass,one_pow,one_mul] using fixedReach uniform f x t M ht localBound n hn

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Reach
