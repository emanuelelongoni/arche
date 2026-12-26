import Mathlib

/-! The proof that `e` is transcendental, without primes (`x.nt.irrational.no-prime.solution`). -/

namespace Arche.Lessons.Next.N5Irrational.NoPrime

open Finset Filter Topology Polynomial Nat

noncomputable section

/-- `(x - 1) ⋯ (x - n)`. -/
def W (n : ℕ) : ℤ[X] := ∏ i ∈ range n, (X - C ((i : ℤ) + 1))

/-- `f = x^(m-1) (x-1)^m ⋯ (x-n)^m / (m-1)!`. -/
def f (n m : ℕ) : ℝ[X] :=
  C (1 / ((m - 1)! : ℝ)) * (X ^ (m - 1) * ∏ i ∈ range n, (X - C ((i : ℝ) + 1)) ^ m)

/-- `F = f + f' + f'' + ⋯`. -/
def F (n m : ℕ) : ℝ[X] := sumIDeriv (f n m)

/-- `J = -∑ a_k F(k)`. -/
def J (n m : ℕ) (a : ℕ → ℤ) : ℝ := -∑ k ∈ range (n + 1), (a k : ℝ) * (F n m).eval (k : ℝ)

/-- The value of `f^(m-1)` at `0`. -/
def b (n m : ℕ) : ℤ := ((-1) ^ n * n !) ^ m

lemma f_eq (n m : ℕ) : f n m =
    C (1 / ((m - 1)! : ℝ)) * (X ^ (m - 1) * W n ^ m : ℤ[X]).map (Int.castRingHom ℝ) := by
  simp [f, W, Polynomial.map_prod, prod_pow]

lemma W_zero (n : ℕ) : (W n).eval 0 = (-1) ^ n * n ! := by
  rw [W, eval_prod, factorial_eq_prod_range_add_one]
  push_cast
  rw [show (-1 : ℤ) ^ n = ∏ _i ∈ range n, (-1 : ℤ) by simp, ← prod_mul_distrib]
  simp

/-- The derivatives at `k` are `j!/(m-1)!` times the coefficients of the powers of `x - k`. -/
lemma value (n m j : ℕ) (k : ℤ) : (derivative^[j] (f n m)).eval (k : ℝ) =
    (j ! : ℝ) * ((taylor k (X ^ (m - 1) * W n ^ m)).coeff j : ℤ) / ((m - 1)! : ℝ) := by
  have co : (derivative^[j] (X ^ (m - 1) * W n ^ m)).eval k =
      j ! * (taylor k (X ^ (m - 1) * W n ^ m)).coeff j := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff, nsmul_eq_mul]
  rw [f_eq, iterate_derivative_C_mul, eval_mul, eval_C, iterate_derivative_map,
    show (k : ℝ) = Int.castRingHom ℝ k from rfl, eval_map_apply, co]
  simp; ring

/-- If `(x-k)^e` divides the polynomial, the powers of `x - k` begin with the exponent `e`. -/
lemma begins {g : ℤ[X]} {k : ℤ} {e : ℕ} (h : (X - C k) ^ e ∣ g) {j : ℕ} (hj : j < e) :
    (taylor k g).coeff j = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [taylor_apply, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right,
    coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Step 1. All derivatives are integers that `m` divides, except for the one of order `m - 1` at `0`. -/
lemma derivs {n m : ℕ} (hm : 1 < m) (j : ℕ) {k : ℕ} (hk : k ≤ n) : ∃ w : ℤ,
    (derivative^[j] (f n m)).eval (k : ℝ) =
      (((if j = m - 1 ∧ k = 0 then b n m else 0) + m * w : ℤ) : ℝ) := by
  have v := value n m j k
  rw [Int.cast_natCast] at v
  rw [v]
  have f0 : ((m - 1)! : ℝ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge j m with hj | hj
  · by_cases c : j = m - 1 ∧ k = 0
    · -- the coefficient of `x^(m-1)`
      obtain ⟨rfl, rfl⟩ := c
      refine ⟨0, ?_⟩
      have : (taylor ((0 : ℕ) : ℤ) (X ^ (m - 1) * W n ^ m)).coeff (m - 1) = b n m := by
        rw [Nat.cast_zero, taylor_zero, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          coeff_zero_eq_eval_zero, eval_pow, W_zero, b]
      rw [this, ite_eq_left ⟨rfl, rfl⟩, mul_zero, add_zero]
      field_simp
    · refine ⟨0, ?_⟩
      have : (taylor (k : ℤ) (X ^ (m - 1) * W n ^ m)).coeff j = 0 := by
        rcases k with _ | i
        · exact begins (e := m - 1) (by simp) (by omega)
        · refine begins (e := m) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ?_ m) _) hj
          have := dvd_prod_of_mem (fun i : ℕ => (X - C ((i : ℤ) + 1))) (mem_range.mpr hk)
          simpa [W] using this
      rw [this, ite_eq_right c]; simp
  · -- `j! / (m-1)!` is a multiple of `m`
    obtain ⟨c, hc⟩ := factorial_dvd_factorial hj
    refine ⟨c * (taylor (k : ℤ) (X ^ (m - 1) * W n ^ m)).coeff j, ?_⟩
    have fm : m ! = m * (m - 1)! := (mul_factorial_pred (by omega)).symm
    rw [ite_eq_right (by omega), hc, fm]
    push_cast
    field_simp
    ring

/-- The values of `F`. -/
lemma F_value {n m : ℕ} (hm : 1 < m) {k : ℕ} (hk : k ≤ n) : ∃ w : ℤ,
    (F n m).eval (k : ℝ) = (((if k = 0 then b n m else 0) + m * w : ℤ) : ℝ) := by
  choose w hw using fun j => derivs hm j hk
  let N := max (f n m).natDegree m
  have hN : m - 1 ∈ range (N + 1) := mem_range.mpr (by have := le_max_right (f n m).natDegree m; omega)
  refine ⟨∑ j ∈ range (N + 1), w j, ?_⟩
  rw [F, sumIDeriv_apply_of_le (le_max_left _ m), eval_finsetSum, sum_congr rfl fun j _ => hw j,
    ← Int.cast_sum, sum_add_distrib, ← mul_sum]
  congr 2
  by_cases k0 : k = 0
  · simp only [k0, and_true, ite_true]
    rw [sum_ite_eq' , ite_eq_left hN]
  · simp [k0]

/-- Step 2: `J` is an integer, congruent to `-a₀ ((-1)^n n!)^m` modulo `m`. -/
lemma J_value {n m : ℕ} (hm : 1 < m) (a : ℕ → ℤ) : ∃ z : ℤ, J n m a = z ∧
    z ≡ -a 0 * ((-1) ^ n * n !) ^ m [ZMOD m] := by
  have H (k : ℕ) : ∃ w : ℤ, k ≤ n →
      (F n m).eval (k : ℝ) = (((if k = 0 then b n m else 0) + m * w : ℤ) : ℝ) := by
    by_cases hk : k ≤ n
    · obtain ⟨w, h⟩ := F_value hm hk; exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using H
  refine ⟨-a 0 * b n m + m * (-∑ k ∈ range (n + 1), a k * w k), ?_, ?_⟩
  · have e : ∑ k ∈ range (n + 1), (a k : ℝ) * (F n m).eval (k : ℝ) =
        ((∑ k ∈ range (n + 1), ((if k = 0 then a 0 * b n m else 0) + m * (a k * w k)) : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hw k (by have := mem_range.mp hk; omega)]
      split_ifs with h
      · subst h; push_cast; ring
      · push_cast; ring
    rw [J, e, sum_add_distrib, sum_ite_eq', ite_eq_left (by simp), ← mul_sum]
    push_cast; ring
  · exact (Int.modEq_iff_dvd.mpr ⟨-∑ k ∈ range (n + 1), a k * w k, by rw [b]; ring⟩).symm

/-- Step 2: this number is coprime to `m`, so `m` does not divide `J`. -/
lemma J_ne {n m : ℕ} (hm : 1 < m) {a : ℕ → ℤ} (co : Nat.Coprime m (n ! * (a 0).natAbs)) {z : ℤ}
    (h : z ≡ -a 0 * ((-1) ^ n * n !) ^ m [ZMOD m]) : ¬ (m : ℤ) ∣ z ∧ z ≠ 0 := by
  have c1 : Nat.Coprime m (n !) := co.coprime_mul_right_right
  have c0 : Nat.Coprime m (a 0).natAbs := co.coprime_mul_left_right
  have nd : ¬ (m : ℤ) ∣ z := by
    intro d
    have d' := (Int.ModEq.dvd_iff h).mp d
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at d'
    have := Nat.Coprime.eq_one_of_dvd (c0.mul_right (c1.pow_right m)) d'
    omega
  exact ⟨nd, fun h0 => nd (h0 ▸ dvd_zero _)⟩

/-- The integral: `∫₀^k e^(k-x) f(x) dx = e^k F(0) - F(k)`. -/
lemma integral (n m k : ℕ) : ∫ x in (0 : ℝ)..k, Real.exp (k - x) * (f n m).eval x =
    Real.exp k * (F n m).eval 0 - (F n m).eval (k : ℝ) := by
  have d (x : ℝ) : HasDerivAt (fun x => -(Real.exp (k - x) * (F n m).eval x))
      (Real.exp (k - x) * (f n m).eval x) x := by
    have e := ((hasDerivAt_id' x).const_sub (k : ℝ)).exp
    refine (e.mul ((F n m).hasDerivAt x)).neg.congr_deriv ?_
    have s := congrArg (eval x) (sumIDeriv_eq_self_add (f n m))
    rw [eval_add] at s
    rw [F]
    nth_rw 1 [s]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- On `[0, n]` the polynomial `f` is at most `(n^(n+1))^m / (m-1)!`. -/
lemma f_bound {n m : ℕ} (hn : 1 ≤ n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    |(f n m).eval x| ≤ ((n : ℝ) ^ (n + 1)) ^ m / (m - 1)! := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pr : |∏ i ∈ range n, (x - ((i : ℝ) + 1)) ^ m| ≤ ((n : ℝ) ^ n) ^ m := by
    rw [prod_pow, abs_pow, abs_prod]
    refine pow_le_pow_left₀ (prod_nonneg fun _ _ => abs_nonneg _) ?_ m
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => (n : ℝ)) fun i hi => ?_).trans_eq
      (by simp)
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
    exact abs_le.mpr ⟨by linarith, by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have xm : x ^ (m - 1) ≤ (n : ℝ) ^ m :=
    (pow_le_pow_left₀ h0 h1 _).trans (pow_le_pow_right₀ hn' (Nat.sub_le m 1))
  have e : (f n m).eval x = x ^ (m - 1) * (∏ i ∈ range n, (x - ((i : ℝ) + 1)) ^ m) / (m - 1)! := by
    simp [f, eval_prod]; ring
  rw [e, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)!), abs_mul,
    abs_of_nonneg (pow_nonneg h0 _)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [pow_succ, mul_pow, mul_comm (((n : ℝ) ^ n) ^ m)]
  exact mul_le_mul xm pr (abs_nonneg _) (by positivity)

/-- The third step of the proof for `e`: if the relation holds, then `|J| < 1` for large `m`. -/
lemma J_small {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℤ}
    (rel : ∑ k ∈ range (n + 1), (a k : ℝ) * Real.exp 1 ^ k = 0) :
    ∃ M : ℕ, ∀ m ≥ M, |J n m a| < 1 := by
  let A := ∑ k ∈ range (n + 1), |(a k : ℝ)| * (Real.exp k * k)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A ((n : ℝ) ^ (n + 1)) 1).eventually_lt_const
      zero_lt_one)
  refine ⟨M, fun m hm => lt_of_le_of_lt ?_ (hM m hm)⟩
  have e : J n m a = ∑ k ∈ range (n + 1), (a k : ℝ) *
      ∫ x in (0 : ℝ)..k, Real.exp (k - x) * (f n m).eval x := by
    have r : ∑ k ∈ range (n + 1), (a k : ℝ) * (Real.exp k * (F n m).eval 0) = 0 := by
      have : ∑ k ∈ range (n + 1), (a k : ℝ) * (Real.exp k * (F n m).eval 0) =
          (∑ k ∈ range (n + 1), (a k : ℝ) * Real.exp 1 ^ k) * (F n m).eval 0 := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ => by rw [← Real.exp_natCast_mul, mul_one, mul_assoc]
      rw [this, rel, zero_mul]
    simp_rw [integral, mul_sub]
    rw [sum_sub_distrib, r, zero_sub, J]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_div_assoc, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have kn : (k : ℝ) ≤ n := by exact_mod_cast (by have := mem_range.mp hk; omega : k ≤ n)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := k)
    (f := fun x => Real.exp (k - x) * (f n m).eval x)
    (C := Real.exp k * (((n : ℝ) ^ (n + 1)) ^ m / (m - 1)!)) (fun x hx => by
      rw [Set.uIoc_of_le (by positivity)] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.1]))
        (f_bound hn hx.1.le (hx.2.trans kn)) (abs_nonneg _) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at this
  exact this.trans_eq (by ring)

/-- Step 3. The numbers `t · n! |a₀| + 1` are possible. -/
lemma choices (n : ℕ) {a₀ : ℤ} (h : a₀ ≠ 0) (t : ℕ) :
    t < t * (n ! * a₀.natAbs) + 1 ∧
      Nat.Coprime (t * (n ! * a₀.natAbs) + 1) (n ! * a₀.natAbs) := by
  have p : 0 < n ! * a₀.natAbs := Nat.mul_pos (factorial_pos n) (Int.natAbs_pos.mpr h)
  exact ⟨Nat.lt_succ_of_le (Nat.le_mul_of_pos_right t p), by simp⟩

/-- `x.nt.irrational.no-prime.solution`. For `n ≥ 1` and integers `a₀ ≠ 0, a₁, …, aₙ`: (1) the
derivatives, for every `m > 1`; (2) if `m` is coprime to `n! a₀`, then `J` is an integer with the
stated remainder, `m` does not divide it, and `J ≠ 0`; (3) the relation gives `|J| < 1` for large `m`,
prime or not; (4) infinitely many such `m`; (5) so the relation is impossible. -/
theorem no_prime {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℤ) (h0 : a 0 ≠ 0) :
    (∀ m, 1 < m → (derivative^[m - 1] (f n m)).eval 0 = ((-1) ^ n * n !) ^ m ∧
      ∀ j k, k ≤ n → ¬ (j = m - 1 ∧ k = 0) →
        ∃ z : ℤ, (derivative^[j] (f n m)).eval (k : ℝ) = z ∧ (m : ℤ) ∣ z) ∧
    (∀ m, 1 < m → Nat.Coprime m (n ! * (a 0).natAbs) → ∃ z : ℤ, J n m a = z ∧
      z ≡ -a 0 * ((-1) ^ n * n !) ^ m [ZMOD m] ∧ ¬ (m : ℤ) ∣ z ∧ J n m a ≠ 0) ∧
    (∑ k ∈ range (n + 1), (a k : ℝ) * Real.exp 1 ^ k = 0 → ∃ M : ℕ, ∀ m ≥ M, |J n m a| < 1) ∧
    ((∀ t, 1 ≤ t → 1 < t * (n ! * (a 0).natAbs) + 1 ∧
        Nat.Coprime (t * (n ! * (a 0).natAbs) + 1) (n ! * (a 0).natAbs)) ∧
      StrictMono fun t => t * (n ! * (a 0).natAbs) + 1) ∧
    ∑ k ∈ range (n + 1), (a k : ℝ) * Real.exp 1 ^ k ≠ 0 := by
  have two (m : ℕ) (hm : 1 < m) (co : Nat.Coprime m (n ! * (a 0).natAbs)) : ∃ z : ℤ, J n m a = z ∧
      z ≡ -a 0 * ((-1) ^ n * n !) ^ m [ZMOD m] ∧ ¬ (m : ℤ) ∣ z ∧ J n m a ≠ 0 := by
    obtain ⟨z, e, c⟩ := J_value (n := n) hm a
    obtain ⟨nd, ne⟩ := J_ne hm co c
    exact ⟨z, e, c, nd, by rw [e]; exact_mod_cast ne⟩
  refine ⟨fun m hm => ⟨?_, fun j k hk c => ?_⟩, two, J_small hn,
    ⟨fun t ht => ⟨by have := (choices n h0 t).1; omega, (choices n h0 t).2⟩, fun s t h => ?_⟩,
    fun rel => ?_⟩
  · have v := value n m (m - 1) 0
    have : (taylor 0 (X ^ (m - 1) * W n ^ m)).coeff (m - 1) = b n m := by
      rw [taylor_zero, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_eval_zero, eval_pow, W_zero, b]
    rw [this, Int.cast_zero] at v
    rw [v, b]
    push_cast
    field_simp
  · obtain ⟨w, hw⟩ := derivs hm j hk
    rw [ite_eq_right c, zero_add] at hw
    exact ⟨_, hw, dvd_mul_right _ _⟩
  · have p : 0 < n ! * (a 0).natAbs := Nat.mul_pos (factorial_pos n) (Int.natAbs_pos.mpr h0)
    exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_right h p)
  · obtain ⟨M, hM⟩ := J_small hn rel
    obtain ⟨h1, h2⟩ := choices n h0 (M + 1)
    obtain ⟨z, e, -, -, ne⟩ := two _ (by omega) h2
    have s := hM _ (by omega : (M + 1) * (n ! * (a 0).natAbs) + 1 ≥ M)
    rw [e] at s ne
    have s' : |z| < 1 := by exact_mod_cast s
    have ne' : z ≠ 0 := by exact_mod_cast ne
    have := abs_pos.mpr ne'
    omega

end
end Arche.Lessons.Next.N5Irrational.NoPrime
