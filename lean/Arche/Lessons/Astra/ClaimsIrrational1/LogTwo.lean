import Mathlib

namespace Arche.Lessons.Astra.ClaimsIrrational1.LogTwo

open Set MeasureTheory
open scoped Interval
noncomputable section

def B (n : ℕ) := ∫ x in (0:ℝ)..1, (x*(1-x)/(1+x))^n / (1+x)

def Form (n : ℕ) (y : ℝ) :=
  ∃ q p : ℤ, (Nat.lcmUpto n : ℝ) * y = (q : ℝ) * Real.log 2 - p

variable {n : ℕ} {y z : ℝ}

lemma Form.sub (h : Form n y) (k : Form n z) : Form n (y-z) := by
  obtain ⟨q,p,hq⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨q-r,p-s,?_⟩
  push_cast
  rw [mul_sub,hq,hr]
  ring

lemma Form.scale (m : ℕ) (h : Form n y) : Form n (m*y) := by
  obtain ⟨q,p,hq⟩ := h
  refine ⟨m*q,m*p,?_⟩
  push_cast
  rw [mul_left_comm, hq]
  ring

lemma cleared {k : ℕ} (hk : k+1 ≤ n) :
    Form n (((2:ℝ)^(k+1)-1)/((k:ℝ)+1)) := by
  have d : k+1 ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k,hk⟩)
  obtain ⟨m,hm⟩ := d
  refine ⟨0,-((m:ℤ)*(2^(k+1)-1)),?_⟩
  rw [hm]
  push_cast
  field_simp
  ring

/-- In the variable t = 1 + x the hump is 3 - t - 2/t. Keep track
of both monomials so that negative powers carry their factors of two. -/
def term (a b k : ℕ) (t : ℝ) := t^a * (2/t)^b * (3-t-2/t)^k / t

lemma pos {t : ℝ} (ht : t ∈ [[(1:ℝ),2]]) : 0 < t := by
  rw [uIcc_of_le (by norm_num)] at ht
  exact zero_lt_one.trans_le ht.1

lemma integ (a b k : ℕ) : IntervalIntegrable (term a b k) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have e := (pos ht).ne'
  apply ContinuousAt.continuousWithinAt
  unfold term
  fun_prop (disch := assumption)

lemma negative (k : ℕ) (hk : k+1 ≤ n) :
    Form n (∫ t in (1:ℝ)..2, term 0 (k+1) 0 t) := by
  have eq : (∫ t in (1:ℝ)..2, term 0 (k+1) 0 t) =
      (2:ℝ)^(k+1) * ∫ t in (1:ℝ)..2, t^(-((k:ℤ)+1)-1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have et := (pos ht).ne'
    dsimp only
    rw [term,zpow_sub₀ et,zpow_neg,zpow_one,← Int.natCast_succ,zpow_natCast,div_pow]
    simp only [pow_zero, one_mul, mul_one, div_eq_mul_inv, mul_assoc]
  rw [eq,integral_zpow (Or.inr ⟨by omega,notMem_uIcc_of_lt (by norm_num) (by norm_num)⟩),
    sub_add_cancel,one_zpow,zpow_neg,← Int.natCast_succ,zpow_natCast]
  convert cleared hk using 1
  push_cast
  rw [sub_add_cancel, div_neg, Nat.succ_eq_add_one]
  field_simp
  ring

lemma base (a b : ℕ) (h : a+b ≤ n) :
    Form n (∫ t in (1:ℝ)..2, term a b 0 t) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp only [term,pow_zero,mul_one,integral_one_div_of_pos (by norm_num : (0:ℝ)<1)
        (by norm_num : (0:ℝ)<2), div_one]
      exact ⟨Nat.lcmUpto n,0,by simp⟩
    | succ k => exact negative k (by omega)
  | succ a ih =>
    cases b with
    | zero =>
      have eq : (∫ t in (1:ℝ)..2, term (a+1) 0 0 t) = ∫ t in (1:ℝ)..2, t^a := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp [term,pow_succ,(pos ht).ne']
      rw [eq,integral_pow,one_pow]
      exact cleared (by omega)
    | succ b =>
      have eq : (∫ t in (1:ℝ)..2, term (a+1) (b+1) 0 t) =
          2 * ∫ t in (1:ℝ)..2, term a b 0 t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        have et := (pos ht).ne'
        unfold term
        rw [pow_succ,pow_succ]
        field_simp
      rw [eq]
      simpa only [Nat.cast_ofNat] using Form.scale 2 (ih b (by omega))

lemma expand (k a b : ℕ) (h : a+b+k ≤ n) :
    Form n (∫ t in (1:ℝ)..2, term a b k t) := by
  induction k generalizing a b with
  | zero => exact base a b h
  | succ k ih =>
    have e : term a b (k+1) = fun t =>
        3 * term a b k t - term (a+1) b k t - term a (b+1) k t := by
      funext t
      unfold term
      simp only [pow_succ]
      ring
    rw [e,intervalIntegral.integral_sub (((integ a b k).const_mul 3).sub
      (integ (a+1) b k)) (integ a (b+1) k),intervalIntegral.integral_sub
      ((integ a b k).const_mul 3) (integ (a+1) b k),intervalIntegral.integral_const_mul]
    simpa only [Nat.cast_ofNat] using ((Form.scale 3 (ih a b (by omega))).sub
      (ih (a+1) b (by omega))).sub (ih a (b+1) (by omega))

lemma arith (n : ℕ) : Form n (B n) := by
  have eq : B n = ∫ x in (0:ℝ)..1, term 0 0 n (1+x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have en : 1+x ≠ 0 := by linarith [hx.1]
    have e : x*(1-x)/(1+x) = 3-(1+x)-2/(1+x) := by field_simp; ring
    simp only [term,pow_zero,one_mul,e]
  rw [eq,intervalIntegral.integral_comp_add_left,add_zero,one_add_one_eq_two]
  exact expand n 0 0 (by omega)

theorem certificate (n : ℕ) :
    (∃ q p : ℤ, (Nat.lcmUpto n : ℝ) * B n = (q : ℝ) * Real.log 2 - p) ∧
    0 < B n ∧ B n ≤ (3 - 2*Real.sqrt 2)^n := by
  let f (x : ℝ) := (x*(1-x)/(1+x))^n / (1+x)
  have cont : ContinuousOn f (Icc 0 1) := by
    intro x hx
    have e : 1+x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := assumption)
  have low (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ x*(1-x)/(1+x) :=
    div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by linarith [hx.1])
  have high (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : x*(1-x)/(1+x) ≤ 3-2*Real.sqrt 2 := by
    apply (div_le_iff₀ (by linarith [hx.1] : 0 < 1+x)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_nonneg (x-(Real.sqrt 2-1))]
  refine ⟨arith n,intervalIntegral.integral_pos zero_lt_one cont ?_ ?_,?_⟩
  · intro x hx
    exact div_nonneg (pow_nonneg (low x (Ioc_subset_Icc_self hx)) _) (by linarith [hx.1])
  · refine ⟨1/2,by norm_num,?_⟩
    exact div_pos (pow_pos (by norm_num) _) (by norm_num)
  · have i : IntervalIntegrable f volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cont)
    have j := intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1)
      (c := (3-2*Real.sqrt 2)^n)
    refine (intervalIntegral.integral_mono_on zero_le_one i j ?_).trans_eq (by simp)
    intro x hx
    exact (div_le_self (pow_nonneg (low x hx) n) (by linarith [hx.1] : 1 ≤ 1+x)).trans
      (pow_le_pow_left₀ (low x hx) (high x hx) n)

end
end Arche.Lessons.Astra.ClaimsIrrational1.LogTwo
