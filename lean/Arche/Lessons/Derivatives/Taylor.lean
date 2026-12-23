import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Taylor
open Finset
noncomputable def poly (D : ℕ → ℝ → ℝ) (n : ℕ) (x t : ℝ) :=
  ∑ k ∈ range (n+1), D k t / (k.factorial : ℝ) * (x-t)^k

private lemma collapse (D : ℕ → ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (h : ∀ k ≤ n, HasDerivAt (D k) (D (k+1) t) t) :
    HasDerivAt (poly D n x) (D (n+1) t / (n.factorial : ℝ) * (x-t)^n) t := by
  induction n with
  | zero => rw [show poly D 0 x = D 0 by ext; simp [poly]]; simpa using h 0 le_rfl
  | succ n ih =>
    have prev := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have term := ((h (n+1) le_rfl).div_const ((n+1).factorial : ℝ)).mul
      (((hasDerivAt_id' t).const_sub x).pow (n+1))
    have e : poly D (n+1) x = fun u => poly D n x u +
        D (n+1) u / ((n+1).factorial : ℝ) * (x-u)^(n+1) := by
      funext u
      simp only [poly,sum_range_succ _ (n+1)]
    rw [e]
    convert prev.add term using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply]
    field_simp
    ring

/-- ana.deriv.taylor.proof. D k is the kth derivative, specified by its chain of derivatives. -/
theorem remainder (D : ℕ → ℝ → ℝ) (n : ℕ) {a x : ℝ} (ne : a ≠ x)
    (h : ∀ t ∈ uIcc a x, ∀ k ≤ n, HasDerivAt (D k) (D (k+1) t) t) :
    ∃ u ∈ Ioo (min a x) (max a x), D 0 x = poly D n x a +
      D (n+1) u / ((n+1).factorial : ℝ) * (x-a)^(n+1) := by
  let F := fun t => D 0 x - poly D n x t
  let A := fun t => -(D (n+1) t / (n.factorial : ℝ) * (x-t)^n)
  have Fx : F x = 0 := by
    unfold F poly
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  have df : ∀ t ∈ uIcc a x, HasDerivAt F (A t) t :=
    fun t ht => (collapse D n x t (h t ht)).const_sub _
  let G := fun t => (x-t)^(n+1)
  let B := fun t => -((n:ℝ)+1)*(x-t)^n
  have Gx : G x = 0 := by simp [G]
  have dg (t : ℝ) : HasDerivAt G (B t) t := by
    simpa only [G,B,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel, mul_neg_one,neg_mul] using! (((hasDerivAt_id' t).const_sub x).pow (n+1))
  obtain ⟨u,hu,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F A
    (min_lt_max.mpr ne) (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => df t (Ioo_subset_Icc_self ht)) G B
    (fun t _ => (dg t).continuousAt.continuousWithinAt) (fun t _ => dg t)
  have cross : F a * B u = G a * A u ∧ x ≠ u := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [min_eq_left lt.le,max_eq_right lt.le] at eq hu
      exact ⟨by rw [Fx,Gx] at eq; linarith,hu.2.ne'⟩
    rw [min_eq_right gt.le,max_eq_left gt.le] at eq hu
    exact ⟨by rw [Fx,Gx] at eq; linarith,hu.1.ne⟩
  refine ⟨u,hu,?_⟩
  have nz : B u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (show (n:ℝ)+1 ≠ 0 by positivity))
    (pow_ne_zero _ (sub_ne_zero.mpr cross.2))
  rw [← sub_eq_iff_eq_add']
  change F a = _
  apply mul_right_cancel₀ nz
  rw [cross.1]
  dsimp [G,A,B]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp


private lemma rootExample :
    (∃ u ∈ Ioo (100:ℝ) 102, √102 = 10 + 2/20 - 1/2 * (4/(4*u*√u)) ∧
      1/2 * (4/(4*u*√u)) ∈ Ioo (0:ℝ) (1/2000)) ∧
    √102 ∈ Ioo (10.0995:ℝ) 10.1 := by
  let D : ℕ → ℝ → ℝ
    | 0 => fun x => √x
    | 1 => fun x => 1/(2*√x)
    | _ => fun x => -1/(4*x*√x)
  have h (t : ℝ) (ht : t ∈ uIcc (100:ℝ) 102) (k : ℕ) (hk : k ≤ 1) :
      HasDerivAt (D k) (D (k+1) t) t := by
    rw [Set.uIcc_of_le (by norm_num : (100:ℝ) ≤ 102)] at ht
    have pos : 0 < t := by linarith [ht.1]
    have ds := hasDerivAt_sqrt pos.ne'
    interval_cases k
    · exact ds
    change HasDerivAt (fun x => 1/(2*√x)) (-1/(4*t*√t)) t
    simp only [one_div]
    convert (ds.const_mul 2).fun_inv (by positivity) using 1
    field_simp
    nlinarith [sq_sqrt pos.le]
  obtain ⟨u,hu,eq⟩ := remainder D 1 (a := 100) (x := 102) (by norm_num) h
  norm_num [min_def,max_def] at hu
  have sq : √(100:ℝ) = 10 := by norm_num
  have su := sq ▸ Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 100) hu.1
  have big : 4000 < 4*u*√u := by nlinarith [hu.1,su,mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr su)]
  have err : 1/2 * (4/(4*u*√u)) ∈ Ioo (0:ℝ) (1/2000) := by
    have pos : 0 < 4*u*√u := by linarith
    constructor
    · exact mul_pos (by norm_num) (div_pos (by norm_num) pos)
    rw [← mul_div_assoc,div_lt_iff₀ pos]
    linarith
  norm_num [D,poly,sum_range_succ,Nat.factorial, sq] at eq
  have form : √102 = 10 + 2/20 - 1/2 * (4/(4*u*√u)) := by
    rw [eq]
    ring
  exact ⟨⟨u,hu,form,err⟩,by constructor <;> linarith [err.1,err.2]⟩

private lemma sineExample (x : ℝ) : |sin x - x| ≤ |x|^3/6 := by
  by_cases e : 0 = x
  · simp [← e]
  let D : ℕ → ℝ → ℝ
    | 0 => sin
    | 1 => cos
    | 2 => fun t => -sin t
    | _ => fun t => -cos t
  obtain ⟨u,_,eq⟩ := remainder D 2 e (by
    intro t _ k hk
    interval_cases k
    · exact hasDerivAt_sin t
    · exact hasDerivAt_cos t
    · exact (hasDerivAt_sin t).neg)
  norm_num [D,poly,sum_range_succ,Nat.factorial] at eq
  rw [eq,add_sub_cancel_left,abs_mul,abs_div,abs_neg,abs_pow]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one u) (pow_nonneg (abs_nonneg x) 3)]

private lemma expExample (x : ℝ) :
    (∀ n : ℕ, ∃ u ∈ uIcc 0 x, (x ≠ 0 → u ∈ Ioo (min 0 x) (max 0 x)) ∧
      exp x - ∑ k ∈ range (n+1), x^k / (k.factorial : ℝ) =
        exp u / ((n+1).factorial : ℝ) * x^(n+1)) ∧
    HasSum (fun k : ℕ => x^k / (k.factorial : ℝ)) (exp x) := by
  have formula (n : ℕ) : ∃ u ∈ uIcc 0 x, (x ≠ 0 → u ∈ Ioo (min 0 x) (max 0 x)) ∧
      exp x - ∑ k ∈ range (n+1), x^k / (k.factorial : ℝ) =
        exp u / ((n+1).factorial : ℝ) * x^(n+1) := by
    by_cases e : 0 = x
    · subst x
      refine ⟨0,left_mem_uIcc,by simp,?_⟩
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      · simp
    obtain ⟨u,hu,eq⟩ := remainder (fun _ => exp) n e (fun t _ _ _ => hasDerivAt_exp t)
    refine ⟨u,Ioo_subset_Icc_self hu,fun _ => hu,?_⟩
    simpa [poly,div_eq_mul_inv,mul_comm] using sub_eq_iff_eq_add'.mpr eq
  refine ⟨formula,(hasSum_iff_tendsto_nat_of_summable_norm (by
    simpa [Real.norm_eq_abs,abs_div,abs_pow] using summable_pow_div_factorial |x|)).mpr ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim := ((summable_pow_div_factorial |x|).tendsto_atTop_zero.const_mul (exp (max 0 x)))
  rw [mul_zero] at lim
  apply squeeze_zero (fun n => norm_nonneg _) _ ((tendsto_add_atTop_iff_nat 1).mpr lim)
  intro n
  obtain ⟨u,hu,_,eq⟩ := formula n
  rw [norm_sub_rev,eq,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_pos (exp_pos u),
    abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial)]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu.2)
    (by positivity)) (by positivity)

/-- ana.deriv.eg-taylor -/
theorem examples :
    ((∃ u ∈ Ioo (100:ℝ) 102, √102 = 10 + 2/20 - 1/2 * (4/(4*u*√u)) ∧
      1/2 * (4/(4*u*√u)) ∈ Ioo (0:ℝ) (1/2000)) ∧
      √102 ∈ Ioo (10.0995:ℝ) 10.1) ∧
    √102 ∈ Ico (10.0995:ℝ) 10.09951 ∧
    (∀ x : ℝ, |sin x - x| ≤ |x|^3/6) ∧ |sin 0.1 - 0.1| < 0.0002 ∧
    ∀ x : ℝ, (∀ n : ℕ, ∃ u ∈ uIcc 0 x, (x ≠ 0 → u ∈ Ioo (min 0 x) (max 0 x)) ∧
      exp x - ∑ k ∈ range (n+1), x^k / (k.factorial : ℝ) =
        exp u / ((n+1).factorial : ℝ) * x^(n+1)) ∧
    HasSum (fun k : ℕ => x^k / (k.factorial : ℝ)) (exp x) :=
  ⟨rootExample,⟨rootExample.2.1.le,(Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩,sineExample,(sineExample _).trans_lt (by norm_num),expExample⟩

/-- ana.deriv.false-taylor.witness, concluding observation on ordinary partial sums. -/
theorem errorCriterion (D : ℕ → ℝ → ℝ) (a x : ℝ)
    (h : ∀ t ∈ uIcc a x, ∀ k, HasDerivAt (D k) (D (k+1) t) t) :
    (Tendsto (fun n => D 0 x - poly D n x a) atTop (𝓝 0) →
      Tendsto (fun n => poly D n x a) atTop (𝓝 (D 0 x))) ∧
    ((∃ C : ℝ, ∀ t ∈ uIcc a x, ∀ k, |D k t| ≤ C) →
      Tendsto (fun n => D 0 x - poly D n x a) atTop (𝓝 0)) := by
  constructor
  · intro lim
    simpa using lim.const_sub (D 0 x)
  rintro ⟨C,bound⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim := ((summable_pow_div_factorial |x-a|).tendsto_atTop_zero.const_mul C)
  rw [mul_zero] at lim
  apply squeeze_zero (fun n => norm_nonneg _) _ ((tendsto_add_atTop_iff_nat 1).mpr lim)
  intro n
  by_cases e : a = x
  · subst a
    unfold poly
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  obtain ⟨u,hu,eq⟩ := remainder D n e (fun t ht k _ => h t ht k)
  rw [sub_eq_iff_eq_add'.mpr eq,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,
    abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial),div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (bound u (Ioo_subset_Icc_self hu) _) (by positivity)) (by positivity)

