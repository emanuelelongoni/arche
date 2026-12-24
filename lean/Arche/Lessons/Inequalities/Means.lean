import Mathlib

namespace Arche.Lessons.Inequalities.Means
open Finset Real

/-- ana.ineq.bernoulli.proof -/
theorem bernoulli (x : ℝ) (hx : -1 ≤ x) (n : ℕ) :
    1 + n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have extra : 0 ≤ (n : ℝ)*x^2 := by positivity
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith))

/-- ana.ineq.amgm-two.proof -/
theorem two (a b : ℝ) :
    ((a+b)/2)^2-a*b = ((a-b)/2)^2 ∧ a*b ≤ ((a+b)/2)^2 ∧
    (a*b = ((a+b)/2)^2 ↔ a=b) := by
  have d : (a+b)^2-(a-b)^2 = 4*a*b := by ring
  have e : ((a+b)/2)^2-a*b = ((a-b)/2)^2 := by linarith
  refine ⟨e, by linarith [sq_nonneg ((a-b)/2)], ?_⟩
  rw [eq_comm, ← sub_eq_zero, e, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- ana.ineq.exponential-tangent.proof -/
theorem tangent (x : ℝ) : 1+x ≤ exp x ∧ (1+x = exp x ↔ x=0) := by
  let h := fun t : ℝ => exp t - 1 - t
  have dh (t : ℝ) : deriv h t = exp t - 1 :=
    (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).deriv
  have c : Continuous h := by unfold h; fun_prop
  have l : StrictAntiOn h (Set.Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) c.continuousOn
    simp only [interior_Iic, Set.mem_Iio, dh, sub_neg, Real.exp_lt_one_iff]
    exact fun _ ht => ht
  have r : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) c.continuousOn
    simp only [interior_Ici, Set.mem_Ioi, dh, sub_pos, Real.one_lt_exp_iff]
    exact fun _ ht => ht
  by_cases hx : x=0
  · simp [hx]
  have pos : h 0 < h x := by
    rcases lt_or_gt_of_ne hx with p|p
    · exact l p.le (show (0:ℝ) ≤ 0 from le_rfl) p
    · exact r (show (0:ℝ) ≤ 0 from le_rfl) p.le p
  simp [h] at pos
  exact ⟨by linarith, iff_of_false (by linarith) hx⟩

/-- ana.ineq.amgm.proof-by-the-exponential -/
theorem exponential {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let S := (∑ i, a i) / n
    let G := (∏ i, a i) ^ ((n : ℝ)⁻¹)
    G ≤ S ∧ (G = S ↔ ∀ i, a i = S) := by
  intro S G
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have ss : 0 ≤ S := div_nonneg (sum_nonneg fun i _ => ha i) nn.le
  have pp := prod_nonneg (s := univ) (f := a) fun i _ => ha i
  have gg : 0 ≤ G := Real.rpow_nonneg pp _
  rw [← pow_le_pow_iff_left₀ gg ss hn.ne', ← pow_left_inj₀ gg ss hn.ne']
  dsimp only [G]
  rw [Real.rpow_inv_natCast_pow pp hn.ne']
  have same (e : ∀ i, a i = S) : ∏ i, a i = S^n := by simp [show a = fun _ => S from funext e]
  rcases ss.lt_or_eq with p|z
  · let x := fun i => a i / S - 1
    have sx : ∑ i, x i = 0 := by
      simp only [x, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [sub_eq_zero, div_eq_iff p.ne', show (∑ i, a i) = S*n from (div_eq_iff nn.ne').mp rfl, mul_comm]
    have bound (i) : a i / S ≤ exp (x i) := by
      simpa [x] using (tangent (x i)).1
    have nonneg (i) := div_nonneg (ha i) p.le
    have top : ∏ i, exp (x i) = 1 := by rw [← Real.exp_sum, sx, Real.exp_zero]
    have bot : ∏ i, a i / S = (∏ i, a i) / S^n := by simp [prod_div_distrib]
    have le := prod_le_prod₀ (s := univ) (fun i _ => nonneg i) (fun i _ => bound i)
    rw [bot, top, div_le_one (pow_pos p n)] at le
    refine ⟨le, ?_, same⟩
    intro eq i
    by_contra ne
    have strict : a i / S < exp (x i) := by
      apply (bound i).lt_of_ne
      intro e
      have xi := (tangent (x i)).2.mp (by simpa [x] using e)
      exact ne ((div_eq_one_iff_eq p.ne').mp (sub_eq_zero.mp xi))
    have small : (∏ j, a j / S) < ∏ j, exp (x j) := by
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => exp (x j)) (mem_univ i)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun j _ => nonneg j) (fun j _ => bound j)) (nonneg i))
        (mul_lt_mul_of_pos_right strict (prod_pos fun j _ => exp_pos _))
    rw [bot, top, eq, div_self (pow_pos p n).ne'] at small
    exact lt_irrefl _ small
  · have hsum : ∑ i, a i = 0 := (div_eq_zero_iff.mp z.symm).resolve_right nn.ne'
    have all : ∀ i, a i = S := fun i =>
      ((sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hsum i (mem_univ i)).trans z
    exact ⟨(same all).le, fun _ => all, same⟩

/-- x.ana.ineq.amgm.01.solution -/
theorem minimum (x : ℝ) (hx : 0 < x) :
    3 ≤ x^2+2/x ∧ (x^2+2/x=3 ↔ x=1) := by
  let a : Fin 3 → ℝ := ![x^2, 1/x, 1/x]
  have h := exponential (by decide : 0 < 3) a (by intro i; fin_cases i <;> simp [a] <;> positivity)
  have prod : ∏ i, a i = 1 := by simp [a, Fin.prod_univ_succ]; field_simp
  simp only [prod, Real.one_rpow, Fin.sum_univ_succ, a, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.univ_eq_empty, sum_empty, add_zero, Nat.cast_ofNat] at h
  rw [show 2/x = 1/x + 1/x by ring]
  refine ⟨by linarith [h.1], ?_⟩
  constructor
  · intro e
    have all := h.2.mp (by linarith)
    have pair : x^2 = 1/x := (all 0).trans (all 1).symm
    apply (pow_left_inj₀ hx.le zero_le_one (by decide : 3 ≠ (0:ℕ))).mp
    rw [one_pow, pow_succ, pair]
    field_simp
  · rintro rfl; norm_num

end Arche.Lessons.Inequalities.Means
