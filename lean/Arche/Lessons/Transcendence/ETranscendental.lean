import Mathlib

namespace Arche.Lessons.Transcendence.ETranscendental
open Polynomial Finset Real Filter
noncomputable section

private def rootsP (n : ℕ) : ℤ[X] := ∏ j ∈ range n, (X - C ((j : ℤ)+1))
private def H (n p : ℕ) := X^(p-1) * (rootsP n)^p
private def I (u : ℤ[X]) (p k : ℕ) :=
  ∫ x in (0:ℝ)..k, exp (k-x) * (u.map (Int.castRingHom ℝ)).eval x / (p-1).factorial

private lemma identity (u : ℤ[X]) (p k : ℕ) :
    I u p k = (exp k * ((sumIDeriv u).eval 0 : ℤ) -
      ((sumIDeriv u).eval (k : ℤ) : ℤ)) / (p-1).factorial := by
  let f := u.map (Int.castRingHom ℝ)
  let F (x : ℝ) := -(exp (k-x) * (sumIDeriv f).eval x) / (p-1).factorial
  have der (x : ℝ) : HasDerivAt F (exp (k-x) * f.eval x / (p-1).factorial) x := by
    have d := ((hasDerivAt_id' x).const_sub (k : ℝ)).exp
    convert! (d.mul ((sumIDeriv f).hasDerivAt x)).fun_neg.div_const
      ((p-1).factorial : ℝ) using 1
    nth_rw 1 [sumIDeriv_eq_self_add f]
    rw [eval_add]
    ring
  unfold I
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F, f, sumIDeriv_map, eval_natCast_map, eval_zero_map]
  ring

private def J (n p : ℕ) (a : ℕ → ℤ) :=
  ∑ k ∈ range (n+1), (a k : ℝ) * I (H n p) p k

private lemma cancel (n p : ℕ) (a : ℕ → ℤ)
    (rel : ∑ k ∈ range (n+1), (a k : ℝ)* exp k = 0) :
    J n p a = -(∑ k ∈ range (n+1), (a k : ℝ) *
      ((↑((sumIDeriv (H n p)).eval (k : ℤ)) : ℝ) / (p-1).factorial)) := by
  unfold J
  simp_rw [identity, sub_div, mul_sub, ← mul_div_assoc, ← mul_assoc]
  rw [sum_sub_distrib, ← sum_div, ← sum_mul, rel, zero_mul, zero_div, zero_sub]

private lemma integerJ (n p : ℕ) (a : ℕ → ℤ)
    (rel : ∑ k ∈ range (n+1), (a k : ℝ)* exp k = 0)
    (hp : p.Prime) (hn : n < p) (ha : (a 0).natAbs < p) (hz : a 0 ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ J n p a = z := by
  obtain ⟨q,_,hq⟩ := eval_sumIDeriv_of_pos (H n p) hp.pos
  let b := ((-1 : ℤ)^n * n.factorial)^p
  have values (k : ℕ) (hk : k ∈ range (n+1)) :
      (sumIDeriv (H n p)).eval (k : ℤ) =
      ((p-1).factorial : ℤ) * ((if k = 0 then b else 0) + p * q.eval (k : ℤ)) := by
    have hfac : (p.factorial : ℤ) = p * ((p-1).factorial : ℤ) := by
      exact_mod_cast (show p.factorial = p * (p-1).factorial by
        conv => lhs; rw [← Nat.succ_pred_eq_of_pos hp.pos, Nat.factorial_succ]
        rw [show p.pred + 1 = p from Nat.succ_pred_eq_of_pos hp.pos]; rfl)
    cases k with
    | zero =>
      have ev : (rootsP n).eval 0 = (-1 : ℤ)^n * n.factorial := by
        rw [rootsP, eval_prod, Nat.factorial_eq_prod_range_add_one]
        push_cast
        rw [show (-1:ℤ)^n = ∏ _i ∈ range n, (-1 : ℤ) by simp, ← prod_mul_distrib]
        simp
      rw [hq _ (p' := (rootsP n)^p) (by simp [H]), eval_pow]
      simp only [Nat.cast_zero, ev, nsmul_eq_mul, hfac, ite_true,b]
      ring
    | succ j =>
      have hj : j ∈ range n := by simp at hk ⊢; omega
      have hd : (X - C ((j.succ : ℕ) : ℤ))^p ∣ H n p := by
        apply dvd_mul_of_dvd_right
        apply pow_dvd_pow_of_dvd
        simpa [rootsP] using dvd_prod_of_mem (fun i : ℕ => (X - C ((i : ℤ)+1))) hj
      obtain ⟨v,hv⟩ := hd
      rw [hq _ (p' := (X - C (j.succ : ℤ)) * v) (by
        rw [hv, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos])]
      simp [hfac]
      ring
  let w := ∑ k ∈ range (n+1), a k * q.eval (k : ℤ)
  refine ⟨-(a 0 * b + p*w), ?_, ?_⟩
  · rw [neg_ne_zero]
    intro he
    have hd : (p : ℤ) ∣ a 0 * b := ⟨-w, by linear_combination he⟩
    rw [Int.natCast_dvd, Int.natAbs_mul] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ha.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h)
    · simp [b, Int.natAbs_mul, Int.natAbs_pow] at h
      exact hn.not_ge (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h))
  · rw [cancel n p a rel]
    have term (k : ℕ) (hk : k ∈ range (n+1)) :
        (a k : ℝ) * ((↑((sumIDeriv (H n p)).eval (k : ℤ)) : ℝ) / (p-1).factorial) =
        ↑(if k = 0 then a 0*b else (0:ℤ)) + (p : ℝ) * ↑(a k*q.eval (k : ℤ)) := by
      rw [values k hk]
      split_ifs with h
      · subst k; push_cast; field_simp
      · push_cast; field_simp; ring
    rw [sum_congr rfl term, sum_add_distrib, ← mul_sum]
    simp [w]

private lemma smallI (n p k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    |I (H n p) p k| ≤ (k : ℝ) * exp k * ((n : ℝ)^(n+1))^p / (p-1).factorial := by
  let c := ((n : ℝ)^(n+1))^p
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have bound (x : ℝ) (hx : x ∈ Set.uIoc (0 : ℝ) k) :
      ‖exp (k-x) * ((H n p).map (Int.castRingHom ℝ)).eval x / (p-1).factorial‖ ≤
      exp k * c / (p-1).factorial := by
    rw [Set.uIoc_of_le (by positivity)] at hx
    have hx0 := hx.1.le
    have hxn := hx.2.trans (show (k : ℝ) ≤ n by exact_mod_cast hk)
    have hprod : |∏ j ∈ range n, (x - ((j : ℝ)+1))| ≤ (n : ℝ)^n := by
      rw [Finset.abs_prod]
      apply le_trans (b := ∏ _j ∈ range n, (n : ℝ)) _ (by simp)
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro j hj
      have hj' : (j : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      exact abs_le.mpr ⟨by linarith, by linarith [(Nat.cast_nonneg (α := ℝ) j)]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p-1).factorial), abs_mul,
      abs_of_pos (exp_pos _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul (exp_le_exp.mpr (sub_le_self _ hx0)) _ (abs_nonneg _) (exp_pos _).le
    simp only [H, rootsP, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_prod,
      eval_mul, eval_pow, eval_X, eval_prod, Polynomial.map_sub, map_C, eval_sub, eval_C,
      Int.coe_castRingHom, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_mul, abs_pow,
      abs_of_nonneg hx0]
    unfold c
    rw [pow_succ, mul_comm ((n:ℝ)^n), mul_pow]
    exact mul_le_mul ((pow_le_pow_left₀ hx0 hxn _).trans
      (pow_le_pow_right₀ hn' (Nat.sub_le p 1))) (pow_le_pow_left₀ (abs_nonneg _) hprod _)
        (by positivity) (by positivity)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at he
  exact he.trans_eq (by unfold c; ring)

private lemma impossible (n : ℕ) (a : ℕ → ℤ) (hz : a 0 ≠ 0)
    (rel : ∑ k ∈ range (n+1), (a k : ℝ)* exp k = 0) : False := by
  have hn : 1 ≤ n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    simp [hz] at rel
  let A := ∑ k ∈ range (n+1), |(a k : ℝ)| * k * exp k
  let c := (n : ℝ)^(n+1)
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A c 1).eventually_lt_const
      zero_lt_one)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (m+n+(a 0).natAbs+1)
  obtain ⟨z,hz',eq⟩ := integerJ n p a rel hpr (by omega) (by omega) hz
  have hs : |J n p a| < 1 := by
    refine lt_of_le_of_lt ?_ (hm p (by omega))
    unfold J A c
    rw [sum_mul, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (smallI n p k hn (by simpa using hk))
      (abs_nonneg _)).trans_eq (by ring)
  rw [eq] at hs
  norm_cast at hs
  have := abs_pos.mpr hz'
  omega

/-- nt.transc.e.proof. Remove the initial zero coefficients before applying Hermite's argument. -/
theorem transcendentalE : Transcendental ℤ (exp 1) := by
  intro h
  obtain ⟨q,hq,he⟩ := h.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (exp_pos 1).ne')
  apply impossible q.natDegree q.coeff hq
  rw [aeval_eq_sum_range] at he
  simpa [zsmul_eq_mul, ← exp_natCast_mul] using he

/-- nt.transc.e.proof. Every coefficient in a vanishing integer relation is zero. -/
theorem coefficients (n : ℕ) (a : ℕ → ℤ)
    (h : ∑ k ∈ range (n+1), (a k : ℝ) * exp 1 ^ k = 0) : ∀ k ≤ n, a k = 0 := by
  let q : ℤ[X] := ∑ k ∈ range (n+1), C (a k) * X^k
  have eq : aeval (exp 1) q = 0 := by simpa [q] using h
  have e : q = 0 := (transcendental_iff_injective.mp transcendentalE)
    (eq.trans (map_zero _).symm)
  intro k hk
  have := congrArg (fun u : ℤ[X] => u.coeff k) e
  simpa [q, coeff_C_mul_X_pow, Nat.lt_succ_of_le hk] using this

end
end Arche.Lessons.Transcendence.ETranscendental
