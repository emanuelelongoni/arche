import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Legendre

open intervalIntegral

noncomputable def base : ℝ[X] := X^2 - 1
noncomputable def P (n : ℕ) : ℝ[X] :=
  C ((2^n * (n.factorial:ℝ))⁻¹) * derivative^[n] (base^n)

lemma degreeBound (n : ℕ) : (P n).natDegree ≤ n := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_iterate_derivative _ _).trans
  rw [natDegree_pow]
  have h : base.natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  have := Nat.mul_le_mul_left n h
  omega

/-- ana.approx.legendre.proof. Leading term in Rodrigues' formula. -/
theorem leading (n : ℕ) : (P n).natDegree = n ∧
    (P n).coeff n = ((2*n).factorial:ℝ) / (2^n * (n.factorial:ℝ)^2) := by
  have m : base.Monic := by simpa [base] using (monic_X_pow_sub_C (1:ℝ) (by decide : (2:ℕ) ≠ 0))
  have d : base.natDegree = 2 := by
    unfold base
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have top := (m.pow n).coeff_natDegree
  rw [natDegree_pow, d, mul_comm, two_mul] at top
  have c : (P n).coeff n = ((2*n).factorial:ℝ) / (2^n * (n.factorial:ℝ)^2) := by
    rw [P, coeff_C_mul, coeff_iterate_derivative, top, nsmul_eq_mul, mul_one, ← two_mul]
    have fact := Nat.factorial_mul_descFactorial (show n ≤ 2*n by omega)
    rw [show 2*n-n = n by omega] at fact
    rw [← fact]
    push_cast
    field_simp
  exact ⟨le_antisymm (degreeBound n) (le_natDegree_of_ne_zero (by rw [c]; positivity)), c⟩

/-- ana.approx.legendre.proof. Only the full derivative of the first factor survives. -/
theorem endpoint (n : ℕ) : (P n).eval 1 = 1 := by
  have fac : base^n = (X-C (1:ℝ))^n * (X+1)^n := by
    rw [← mul_pow, C_1, base]; ring
  rw [P, eval_mul, eval_C, fac, iterate_derivative_mul, eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, iterate_derivative_X_sub_pow_self, Nat.choose_zero_right,
      one_smul, Function.iterate_zero_apply, eval_mul, eval_natCast, eval_pow, eval_add,
      eval_X, eval_one]
    norm_num
    field_simp
  · intro j hj ne
    have pos : 0 < n-(n-j) := by
      simp only [Finset.mem_range] at hj
      omega
    rw [iterate_derivative_X_sub_pow]
    simp [zero_pow pos.ne']
  · simp

lemma boundary (n k : ℕ) (hk : k < n) (t : ℝ) (ht : t^2 = 1) :
    (derivative^[k] (base^n)).eval t = 0 := by
  obtain ⟨r, hr⟩ := pow_sub_dvd_iterate_derivative_pow base n k
  rw [hr, eval_mul, eval_pow]
  simp [base, ht, zero_pow (Nat.sub_pos_of_lt hk).ne']

lemma parts (n k : ℕ) (hk : k ≤ n) (f : ℝ[X]) :
    (∫ x in (-1:ℝ)..1, f.eval x * (derivative^[k] (base^n)).eval x) =
    (-1:ℝ)^k * ∫ x in (-1:ℝ)..1, (derivative^[k] f).eval x * (base^n).eval x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let v := derivative^[k] (base^n)
    have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1) f.continuous.continuousOn v.continuous.continuousOn
      (fun x _ => f.hasDerivAt x) (fun x _ => v.hasDerivAt x)
      (f.derivative.continuous.intervalIntegrable _ _)
      (v.derivative.continuous.intervalIntegrable _ _)
    unfold v at h
    rw [boundary n k hk 1 (by norm_num), boundary n k hk (-1) (by norm_num),
      ih (by omega) f.derivative] at h
    rw [Function.iterate_succ_apply' derivative k (base^n), h,
      Function.iterate_succ_apply, pow_succ]
    ring

/-- ana.approx.legendre.proof. Repeated integration by parts. -/
theorem rodrigues (n : ℕ) (f : ℝ[X]) :
    (∫ x in (-1:ℝ)..1, f.eval x * (P n).eval x) =
    (2^n * (n.factorial:ℝ))⁻¹ *
      ∫ x in (-1:ℝ)..1, (derivative^[n] f).eval x * (1-x^2)^n := by
  simp only [P, eval_mul, eval_C, ← integral_const_mul]
  have h := parts n n le_rfl f
  simp only [eval_pow, base, eval_sub, eval_one, eval_X, ← integral_const_mul] at h
  simp_rw [show ∀ x : ℝ, 1-x^2 = -1*(x^2-1) by intro x; ring, mul_pow]
  simp_rw [mul_left_comm (f.eval _) ((2^n * (n.factorial:ℝ))⁻¹),
    mul_left_comm ((derivative^[n] f).eval _) ((-1:ℝ)^n)]
  rw [integral_const_mul, integral_const_mul, base, h]

/-- ana.approx.legendre.proof. Orthogonality to every lower degree. -/
theorem lower (n : ℕ) (f : ℝ[X]) (hf : f.degree < n) :
    (∫ x in (-1:ℝ)..1, f.eval x * (P n).eval x) = 0 := by
  rw [rodrigues, iterate_derivative_eq_zero_of_degree_lt hf]
  simp

lemma moment (n : ℕ) :
    (∫ x in (-1:ℝ)..1, (1-x^2)^n) =
      2^(2*n+1) * (n.factorial:ℝ)^2 / (2*n+1).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let u := fun x : ℝ => x * (1-x^2)^(n+1)
    let d := fun x : ℝ => (2*n+3 : ℝ)*(1-x^2)^(n+1) - (2*n+2 : ℝ)*(1-x^2)^n
    have du (x : ℝ) : HasDerivAt u (d x) x := by
      have h := (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).const_sub 1).pow (n+1))
      convert h using 1
      simp [d, pow_succ]
      ring
    have c : Continuous d := by unfold d; fun_prop
    have h := integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
      (fun x _ => du x) (c.intervalIntegrable _ _)
    have z : u 1 - u (-1) = 0 := by simp [u]
    rw [z] at h
    unfold d at h
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul,
      integral_const_mul, ih] at h
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, pow_succ, pow_succ,
      Nat.factorial_succ (2*n+1+1), Nat.factorial_succ (2*n+1), Nat.factorial_succ n]
    push_cast
    rw [(eq_div_iff (by positivity : (2*(n:ℝ)+3) ≠ 0)).mpr
      (show (∫ x in (-1:ℝ)..1, (1-x^2)^(n+1)) * (2*n+3 : ℝ) =
        (2*n+2 : ℝ) * (2^(2*n+1) * (n.factorial:ℝ)^2 / (2*n+1).factorial) by linarith)]
    field_simp
    ring

/-- ana.approx.legendre.proof. The diagonal integral. -/
theorem normSq (n : ℕ) :
    (∫ x in (-1:ℝ)..1, (P n).eval x * (P n).eval x) = 2/(2*n+1:ℝ) := by
  have deg : (derivative^[n] (P n)).natDegree = 0 := by
    have h := natDegree_iterate_derivative (P n) n
    rw [(leading n).1, Nat.sub_self] at h
    exact Nat.eq_zero_of_le_zero h
  rw [rodrigues, eq_C_of_natDegree_eq_zero deg, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, (leading n).2]
  simp only [eval_C, nsmul_eq_mul]
  rw [integral_const_mul, moment, Nat.factorial_succ, pow_succ (2:ℝ) (2*n), two_mul n, pow_add]
  push_cast
  field_simp
  ring

/-- ana.approx.legendre.proof. Both cases of the integral identity. -/
theorem integrals (m n : ℕ) :
    (∫ x in (-1:ℝ)..1, (P m).eval x * (P n).eval x) =
      if m = n then 2/(2*n+1:ℝ) else 0 := by
  split_ifs with h
  · subst m; exact normSq n
  rcases lt_or_gt_of_ne h with lt | gt
  · apply lower
    exact degree_le_natDegree.trans_lt (by rw [(leading m).1]; exact_mod_cast lt)
  · simp_rw [mul_comm ((P m).eval _)]
    apply lower
    exact degree_le_natDegree.trans_lt (by rw [(leading n).1]; exact_mod_cast gt)

lemma lc (n : ℕ) : (P n).coeff n ≠ 0 := by rw [(leading n).2]; positivity

lemma drop (n : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ n) :
    (f - C (f.coeff n / (P n).coeff n) * P n).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub, coeff_C_mul]
  rcases hj.eq_or_lt with rfl | lt
  · rw [div_mul_cancel₀ _ (lc _), sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt lt),
      coeff_eq_zero_of_natDegree_lt ((degreeBound n).trans_lt lt), mul_zero, sub_self]

noncomputable def test (j : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (-1:ℝ)..1, f.eval x * (P j).eval x
  map_add' f g := by
    simp only [eval_add, add_mul]
    exact integral_add ((f.continuous.mul (P j).continuous).intervalIntegrable _ _)
      ((g.continuous.mul (P j).continuous).intervalIntegrable _ _)
  map_smul' c f := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul _ _

lemma diag (i j : ℕ) : test j (P i) = if i = j then 2/(2*j+1:ℝ) else 0 :=
  integrals i j

lemma expand (k : ℕ) (f : ℝ[X]) (hf : f.degree < k) :
    f = ∑ j ∈ Finset.range k, (test j f / (2/(2*j+1:ℝ))) • P j := by
  induction k generalizing f with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    ext i
    rw [coeff_zero, (degree_lt_iff_coeff_zero _ _).mp hf i (Nat.zero_le i)]
  | succ k ih =>
    let a := f.coeff k / (P k).coeff k
    have d : f.natDegree ≤ k := by
      by_cases z : f = 0
      · simp [z]
      rw [degree_eq_natDegree z] at hf
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hf)
    have sub : (f-a • P k).degree < k := by rw [smul_eq_C_mul]; exact drop k f d
    have zero : test k (f-a • P k) = 0 := lower k _ sub
    rw [map_sub, map_smul, diag, ite_eq_left rfl, smul_eq_mul] at zero
    have ca : test k f / (2/(2*k+1:ℝ)) = a :=
      (div_eq_iff (by positivity)).mpr (sub_eq_zero.mp zero)
    rw [Finset.sum_range_succ, ca, ← sub_eq_iff_eq_add]
    refine (ih _ sub).trans (Finset.sum_congr rfl ?_)
    intro j hj
    have ne := (Finset.mem_range.mp hj).ne'
    rw [map_sub, map_smul, diag, ite_eq_right ne, smul_zero, sub_zero]

lemma parity (n : ℕ) : (P n).comp (-X) = C ((-1:ℝ)^n) * P n := by
  have aux (k : ℕ) : (derivative^[k] (base^n)).comp (-X) =
      C ((-1:ℝ)^k) * derivative^[k] (base^n) := by
    induction k with
    | zero => simp [base]
    | succ k ih =>
      have h := congrArg derivative ih
      rw [derivative_comp, map_neg, derivative_X, derivative_C_mul, neg_one_mul] at h
      rw [Function.iterate_succ_apply', pow_succ, map_mul, map_neg, map_one]
      rw [← neg_neg ((derivative (derivative^[k] (base^n))).comp (-X)), h]
      ring
  rw [P, mul_comp, C_comp, aux]
  ring

lemma three (k : ℕ) : ∃ a b c : ℝ, X * P (k+1) =
    C a * P (k+2) + C b * P (k+1) + C c * P k := by
  let f := X * P (k+1)
  have deg : f.degree < ↑(k+3) := by
    unfold f
    rw [mul_comm, degree_mul_X]
    have h : (P (k+1)).degree ≤ ↑(k+1 : ℕ) := degree_le_natDegree.trans (by rw [(leading _).1])
    exact (add_le_add_left h 1).trans_lt (by exact_mod_cast (show k+1+1 < k+3 by omega))
  have small : (∑ j ∈ Finset.range k, (test j f / (2/(2*j+1:ℝ))) • P j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have lt := Finset.mem_range.mp hj
    have z : test j f = 0 := by
      change (∫ x in (-1:ℝ)..1, (X * P (k+1)).eval x * (P j).eval x) = 0
      have l : (P j * X).degree < ↑(k+1:ℕ) := by
        rw [degree_mul_X]
        have h : (P j).degree ≤ ↑j := degree_le_natDegree.trans (by rw [(leading _).1])
        exact (add_le_add_left h 1).trans_lt (by exact_mod_cast Nat.succ_lt_succ lt)
      refine Eq.trans ?_ (lower _ _ l)
      apply integral_congr
      intro x _
      simp only [eval_mul]; ring
    rw [z, zero_div, zero_smul]
  let r := fun j : ℕ => test j f / (2/(2*j+1:ℝ))
  refine ⟨r (k+2), r (k+1), r k, ?_⟩
  have e := expand _ f deg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, small] at e
  change f = _
  rw [e]
  simp only [smul_eq_C_mul, r]
  ring

lemma ratio (n : ℕ) : (P n).coeff n * (2*n+1 : ℝ) =
    (n+1:ℝ) * (P (n+1)).coeff (n+1) := by
  rw [(leading _).2, (leading _).2, show 2*(n+1) = 2*n+1+1 by omega,
    Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ (2:ℝ) n]
  push_cast
  field_simp
  ring

/-- ana.approx.legendre.proof. Orthogonal expansion, parity, leading terms and evaluation at one. -/
theorem recurrence (n : ℕ) (hn : 0 < n) :
    C (n+1:ℝ) * P (n+1) = C (2*n+1:ℝ) * X * P n - C (n:ℝ) * P (n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,b,c,h⟩ := three k
  have minus (i : ℕ) : (P i).eval (-1) = (-1:ℝ)^i := by
    have e := congrArg (eval 1) (parity i)
    simpa [eval_comp, endpoint] using e
  have m := congrArg (eval (-1)) h
  simp only [eval_mul, eval_X, minus, eval_add, eval_C, pow_succ] at m
  have one := congrArg (eval 1) h
  simp only [eval_mul, eval_X, endpoint, eval_add, eval_C, mul_one] at one
  have bz : b = 0 := by
    apply (mul_eq_zero.mp (show b * (-1:ℝ)^k = 0 by nlinarith [congrArg (· * (-1:ℝ)^k) one])).resolve_right
    exact pow_ne_zero _ (by norm_num)
  subst b
  simp only [map_zero, zero_mul, add_zero] at h
  have lead := congrArg (fun p : ℝ[X] => p.coeff (k+2)) h
  simp only [coeff_X_mul, coeff_add, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (show (P k).natDegree < k+2 by rw [(leading k).1]; omega),
    mul_zero, add_zero] at lead
  have ra := ratio (k+1)
  rw [lead] at ra
  have ax : a * (2*((k:ℝ)+1)+1) = (k:ℝ)+1+1 := by
    push_cast at ra
    apply mul_right_cancel₀ (lc (k+2))
    linarith
  have cx : c * (2*((k:ℝ)+1)+1) = (k:ℝ)+1 := by nlinarith
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  rw [mul_assoc, h, ← ax, map_mul, mul_add (C _), mul_left_comm _ (C a),
    mul_left_comm _ (C c), ← mul_assoc (C c), ← map_mul C c, cx]
  change C a * C (2*((k:ℝ)+1)+1) * P (k+2) = _
  ring

/-- ana.approx.legendre.proof. All conclusions for Rodrigues polynomials. -/
theorem certificate (n : ℕ) :
    (P n).natDegree = n ∧ (P n).eval 1 = 1 ∧
    (∀ m, (∫ x in (-1:ℝ)..1, (P m).eval x * (P n).eval x) =
      if m = n then 2/(2*n+1:ℝ) else 0) ∧
    (0 < n → C (n+1:ℝ) * P (n+1) = C (2*n+1:ℝ) * X * P n - C (n:ℝ) * P (n-1)) :=
  ⟨(leading n).1, endpoint n, fun m => integrals m n, recurrence n⟩

end Arche.Lessons.Approximation.Legendre
