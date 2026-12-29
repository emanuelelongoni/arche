import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation2.Stages
open Filter Topology Polynomial Finset
noncomputable section

/- Zero-based stage indices. Stage i uses exactly the earlier indices j < i. -/
variable (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (s : ℕ)
variable {K : Type*} [Field K] [Algebra ℝ K]

def stage (f : K → K) (h x : K) (i : ℕ) : K :=
  f (x + h * ∑ j : Fin i, algebraMap ℝ K (a i j) * stage f h x j)
termination_by i
decreasing_by exact j.isLt

def step (f : K → K) (h x : K) : K :=
  x + h * ∑ i : Fin s, algebraMap ℝ K (b i) * stage a f h x i

def P (i : ℕ) : ℝ[X] :=
  X * (1 + ∑ j : Fin i, C (a i j) * P j)
termination_by i
decreasing_by exact j.isLt

def R := 1 + ∑ i : Fin s, C (b i) * P a i

lemma P_degree (i : ℕ) : (P a i).natDegree ≤ i + 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [P,add_comm i 1]
    refine natDegree_mul_le.trans (Nat.add_le_add (by simp) ((natDegree_add_le _ _).trans
      (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_))))
    intro j _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (ih j j.isLt).trans j.isLt

lemma R_degree : (R a b s).natDegree ≤ s := by
  unfold R
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_))
  intro i _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (P_degree a i).trans i.isLt

lemma P_zero (i : ℕ) : (P a i).eval 0 = 0 := by
  rw [P,eval_mul,eval_X,zero_mul]

lemma R_zero : (R a b s).eval 0 = 1 := by
  simp [R,eval_finsetSum,P_zero]

lemma stage_value (c h x : K) (i : ℕ) :
    h * stage a (fun y => c*y) h x i = aeval (h*c) (P a i) * x := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [stage,P,map_mul,aeval_X,map_add,map_one,map_sum,mul_assoc (h*c),add_mul,one_mul]
    rw [← mul_assoc]
    congr 2
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,aeval_C,mul_assoc,← ih j j.isLt]
    ring

lemma step_value (c h x : K) :
    step a b s (fun y => c*y) h x = aeval (h*c) (R a b s) * x := by
  rw [step,R,map_add,map_one,map_sum,add_mul,one_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,aeval_C,mul_assoc,← stage_value]
  ring

def Order (p : ℕ) : Prop := ∃ M : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ k : ℕ, k < N →
  let h := 1 / (N : ℝ)
  |Real.exp ((k+1 : ℝ)*h) - step a b s id h (Real.exp (k*h))| ≤ M * h^(p+1)

def taylorSum (p : ℕ) : ℝ[X] := ∑ j ∈ range (p+1), X^j * C (1/(j.factorial : ℝ))

lemma taylor_eval (p : ℕ) (h : ℝ) :
    (taylorSum p).eval h = ∑ j ∈ range (p+1), h^j / (j.factorial : ℝ) := by
  simp only [taylorSum,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,div_eq_mul_inv,one_mul]

lemma taylor_coeff (p : ℕ) : (taylorSum p).coeff p = 1/(p.factorial : ℝ) := by
  rw [taylorSum,finsetSum_coeff,Finset.sum_eq_single_of_mem p (by simp)]
  · simp
  intro j _ hj
  simp [coeff_X_pow,hj.symm]

/-- Strip one power of X at a time. At each stage the remaining quotient
tends to its constant term along the grid, and the bound forces this to vanish. -/
lemma grid_div (m : ℕ) (D : ℝ[X]) (M : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → |D.eval (1/(N : ℝ))| ≤ M * (1/N : ℝ)^m) : X^m ∣ D := by
  induction m generalizing D with
  | zero => simp
  | succ m ih =>
    have ht : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hu : Tendsto (fun n : ℕ => M * (1/n : ℝ)^(m+1)) atTop (𝓝 0) := by
      simpa using (ht.pow (m+1)).const_mul M
    have hd : D.eval 0 = 0 := by
      apply abs_nonpos_iff.mp
      exact le_of_tendsto_of_tendsto (D.continuous.continuousAt.tendsto.comp ht).abs hu
        ((eventually_ge_atTop 1).mono h)
    obtain ⟨Q,hq⟩ := X_dvd_iff.mpr (show D.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,hd])
    rw [hq,pow_succ']
    apply mul_dvd_mul_left
    apply ih
    intro N hN
    have hn : 0 < 1 / (N : ℝ) := by positivity
    have hs := h N hN
    rw [hq,eval_mul,eval_X,abs_mul,abs_of_pos hn,pow_succ',mul_left_comm M] at hs
    exact le_of_mul_le_mul_left hs hn

lemma matching (p : ℕ) (hp : Order a b s p) : X^(p+1) ∣ R a b s - taylorSum p := by
  obtain ⟨M,hm⟩ := hp
  refine grid_div _ _ (M + ((p+1).succ : ℝ) / ((p+1).factorial * (p+1 : ℕ) : ℝ)) ?_
  intro N hN
  let h := 1 / (N : ℝ)
  have hn : 0 < (N : ℝ) := by positivity
  have hh : 0 < h := by unfold h; positivity
  have hh' : |h| ≤ 1 := by
    rw [abs_of_pos hh]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hN)
      |>.trans (by norm_num)
  have he : step a b s id h 1 = (R a b s).eval h := by
    simpa [coe_aeval_eq_eval] using! step_value a b s (1 : ℝ) h 1
  have hl : |Real.exp h - (R a b s).eval h| ≤ M * h^(p+1) := by
    rw [← he]
    simpa [h] using hm N hN 0 hN
  have ht := Real.exp_bound hh' (Nat.succ_pos p)
  rw [abs_of_pos hh] at ht
  rw [eval_sub,taylor_eval,add_mul]
  refine (abs_sub_le _ (Real.exp h) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hl
  · rw [mul_comm]
    exact ht

theorem certificate (_hs : 1 ≤ s) :
    ∃ r : ℝ[X], r.natDegree ≤ s ∧ r.eval 0 = 1 ∧
    (∀ c x : ℂ, ∀ h : ℝ, step a b s (fun y => c*y) (h : ℂ) x = aeval ((h : ℂ)*c) r * x) ∧
    (∀ p : ℕ, Order a b s p →
      X^(p+1) ∣ r - taylorSum p ∧ r.coeff p = 1 / (p.factorial : ℝ) ∧ p ≤ s) := by
  refine ⟨R a b s,R_degree a b s,R_zero a b s,fun c x h => step_value a b s c h x,?_⟩
  intro p hp
  have hd := matching a b s p hp
  have he := X_pow_dvd_iff.mp hd p (Nat.lt_succ_self p)
  rw [coeff_sub,taylor_coeff,sub_eq_zero] at he
  refine ⟨hd,he,?_⟩
  by_contra! h
  rw [coeff_eq_zero_of_natDegree_lt ((R_degree a b s).trans_lt h)] at he
  exact (by positivity : 0 < 1 / (p.factorial : ℝ)).ne he

end
end Arche.Lessons.Astra.AnaStepsComputation2.Stages
