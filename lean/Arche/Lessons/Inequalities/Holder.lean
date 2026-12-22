import Mathlib

namespace Arche.Lessons.Inequalities.Holder
open Real Finset Set

private lemma tangent (x : ℝ) : 1 + x ≤ exp x := by
  let h := fun u : ℝ => exp u - 1 - u
  have d (u : ℝ) : HasDerivAt h (exp u - 1) u :=
    ((hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id' u)
  have c : Continuous h := continuous_iff_continuousAt.mpr fun u => (d u).continuousAt
  have left : AntitoneOn h (Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) c.continuousOn
      (f' := fun u => exp u - 1) (fun u _ => (d u).hasDerivWithinAt)
    intro u hu
    exact sub_nonpos.mpr (exp_le_one_iff.mpr (interior_subset hu))
  have right : MonotoneOn h (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) c.continuousOn
      (f' := fun u => exp u - 1) (fun u _ => (d u).hasDerivWithinAt)
    intro u hu
    exact sub_nonneg.mpr (one_le_exp_iff.mpr (interior_subset hu))
  have e : h 0 ≤ h x := by
    rcases le_total x 0 with l|r
    · exact left l (mem_Iic.mpr le_rfl) l
    · exact right (mem_Ici.mpr le_rfl) r r
  simp only [h, exp_zero] at e
  linarith

variable {p q : ℝ}

/-- ana.ineq.young.proof -/
theorem young (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ x^p/p + y^q/q := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  rcases hx.eq_or_lt with rfl|X
  · rw [zero_mul]; positivity
  rcases hy.eq_or_lt with rfl|Y
  · rw [mul_zero]; positivity
  have weighted (s t : ℝ) : exp (s/p+t/q) ≤ exp s/p + exp t/q := by
    let m := s/p+t/q
    have e : 1 ≤ exp (s-m)/p + exp (t-m)/q := by
      calc
        1 = (1/p+1/q)*(1-m)+m := by rw [h]; ring
        _ = (1+(s-m))/p + (1+(t-m))/q := by unfold m; ring
        _ ≤ _ := add_le_add (div_le_div_of_nonneg_right (tangent _) P.le)
          (div_le_div_of_nonneg_right (tangent _) Q.le)
    have z := mul_le_mul_of_nonneg_right e (exp_pos m).le
    rw [one_mul, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← exp_add, ← exp_add, sub_add_cancel, sub_add_cancel] at z
    exact z
  have z := weighted (p*log x) (q*log y)
  rw [mul_div_cancel_left₀ _ P.ne', mul_div_cancel_left₀ _ Q.ne', exp_add,
    exp_log X, exp_log Y, mul_comm p, mul_comm q, ← rpow_def_of_pos X,
    ← rpow_def_of_pos Y] at z
  exact z

variable {n : ℕ} {a b : Fin n → ℝ}

noncomputable def size (p : ℝ) (a : Fin n → ℝ) := (∑ i, a i ^ p) ^ (1/p)

lemma size_nn (ha : ∀ i, 0 ≤ a i) (p : ℝ) : 0 ≤ size p a :=
  rpow_nonneg (sum_nonneg fun i _ => rpow_nonneg (ha i) _) _

lemma size_pow (ha : ∀ i, 0 ≤ a i) (hp : 0 < p) :
    size p a ^ p = ∑ i, a i ^ p := by
  unfold size
  rw [one_div, rpow_inv_rpow (sum_nonneg fun i _ => rpow_nonneg (ha i) _) hp.ne']

lemma vanish (ha : ∀ i, 0 ≤ a i) (hp : 0 < p) (hz : size p a = 0) :
    ∀ i, a i = 0 := by
  have e := (size_pow ha hp).symm
  rw [hz, zero_rpow hp.ne'] at e
  intro i
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => rpow_nonneg (ha j) p)).mp e i (mem_univ i)
  exact (ha i).eq_or_lt.elim Eq.symm fun hi => absurd z (rpow_pos_of_pos hi p).ne'

lemma unitSum (ha : ∀ i, 0 ≤ a i) (hp : 0 < p) (hz : 0 < size p a) :
    ∑ i, (a i / size p a)^p = 1 := by
  simp_rw [div_rpow (ha _) hz.le]
  rw [← sum_div, ← size_pow ha hp, div_self (rpow_pos_of_pos hz p).ne']

/-- ana.ineq.holder.proof -/
theorem holder (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, a i * b i ≤ size p a * size q b := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  rcases (size_nn ha p).eq_or_lt with z|A
  · rw [← z]; simp [vanish ha P z.symm]
  rcases (size_nn hb q).eq_or_lt with z|B
  · rw [← z]; simp [vanish hb Q z.symm]
  have unit (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
      (U : ∑ i, u i ^ p = 1) (V : ∑ i, v i ^ q = 1) : ∑ i, u i*v i ≤ 1 := by
    have e := sum_le_sum (s := univ) fun i _ => young hp hq h (hu i) (hv i)
    rwa [sum_add_distrib, ← sum_div, ← sum_div, U, V, h] at e
  have e := unit _ _ (fun i => div_nonneg (ha i) A.le) (fun i => div_nonneg (hb i) B.le)
    (unitSum ha P A) (unitSum hb Q B)
  simp_rw [div_mul_div_comm] at e
  rwa [← sum_div, div_le_iff₀ (mul_pos A B), one_mul] at e

/-- ana.ineq.young.proof, the displayed quadratic specialization. -/
theorem youngTwo {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ 1/2*x^2 + 1/2*y^2 := by
  have e := young (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) hx hy
  norm_num at e
  linarith

end Arche.Lessons.Inequalities.Holder
