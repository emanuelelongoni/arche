import Arche.Lessons.Astra.AnaStepsComputation5.Half


namespace Arche.Lessons.Astra.AnaStepsComputation5.Growth

open Set
noncomputable section

def euler (h x : ℝ) := x+h*x
def mid (h x : ℝ) := x+h*(x+h/2*x)
def rk (h x : ℝ) :=
  let k₁ := x
  let k₂ := x+h/2*k₁
  let k₃ := x+h/2*k₂
  let k₄ := x+h*k₃
  x+h/6*(k₁+2*k₂+2*k₃+k₄)
def R (h : ℝ) := 1+h+h^2/2+h^3/6+h^4/24

def error (step : ℝ → ℝ → ℝ) (n : ℕ) :=
  Real.exp 1 - (step (1/n))^[n] 1

lemma powers (n : ℕ) (h : ℝ) :
    (euler h)^[n] 1 = (1+h)^n ∧ (mid h)^[n] 1 = (1+h+h^2/2)^n ∧
    (rk h)^[n] 1 = R h ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih.1, ih.2.1, ih.2.2, pow_succ]
    unfold euler mid rk R
    constructor
    · ring
    constructor <;> ring

def data (step : ℝ → ℝ → ℝ) (a b c d lo hi : ℝ) :=
  error step 10 ∈ Ioo a b ∧ error step 20 ∈ Ioo c d ∧
    error step 10 / error step 20 ∈ Ioo lo hi

lemma numbers (step : ℝ → ℝ → ℝ) (a b c d lo hi : ℝ)
    (u : error step 10 ∈ Ioo a b) (v : error step 20 ∈ Ioo c d)
    (hc : 0 < c) (hl : 0 < lo) (hh : 0 < hi)
    (x : lo*d ≤ a) (y : b ≤ hi*c) : data step a b c d lo hi :=
  ⟨u,v,(lt_div_iff₀ (hc.trans v.1)).mpr
    ((mul_lt_mul_of_pos_left v.2 hl).trans_le x |>.trans u.1),
    (div_lt_iff₀ (hc.trans v.1)).mpr
      ((u.2.trans_le y).trans (mul_lt_mul_of_pos_left v.1 hh))⟩

theorem certificate :
    Real.exp 0 = 1 ∧ (∀ t, HasDerivAt Real.exp (Real.exp t) t) ∧
    (∀ y : ℝ → ℝ, y 0 = 1 → (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (y t) t) →
      y 1 = Real.exp 1) ∧
    (∀ (n : ℕ) (h : ℝ), (euler h)^[n] 1 = (1+h)^n ∧
      (mid h)^[n] 1 = (1+h+h^2/2)^n ∧ (rk h)^[n] 1 = R h ^ n) ∧
    data euler 0.12453 0.12455 0.06498 0.06499 1.91 1.92 ∧
    data mid 0.004200 0.004202 0.001090 0.001091 3.84 3.86 ∧
    data rk 0.000002084 0.000002085 0.0000001356 0.0000001361 15.3 15.4 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 500000 → |error rk 10| < |error euler n|) := by
  refine ⟨Real.exp_zero,Real.hasDerivAt_exp,?_,powers,?_,?_,?_,?_⟩
  · intro y h0 hy
    let g := fun t => y t * Real.exp (-t)
    have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g 0 t := by
      convert (hy t ht).mul ((hasDerivAt_id' t).neg.exp) using 1
      simp
    have H := constant_of_has_deriv_right_zero
      (show ContinuousOn g (Icc 0 1) from fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 (by simp)
    simpa [g,h0, Real.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Real.exp_pos _).ne'] using H
  · apply numbers <;> norm_num [mem_Ioo,error,(powers _ _).1] <;>
      constructor <;> linarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
  · apply numbers <;> norm_num [mem_Ioo,error,(powers _ _).2.1] <;>
      constructor <;> linarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
  · apply numbers <;> norm_num [mem_Ioo,error,(powers _ _).2.2,R] <;>
      constructor <;> linarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
  · intro n hn hm
    unfold error
    rw [(powers _ _).1,(powers _ _).2.2]
    have h : R (1/10) ^ 10 < Real.exp 1 := by unfold R;linarith [Real.exp_one_gt_d9]
    have l : (1+1/(n:ℝ))^n < R (1/10)^10 := Half.half n hn hm
    push_cast
    rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr (l.trans h))]
    linarith
end

end Arche.Lessons.Astra.AnaStepsComputation5.Growth
