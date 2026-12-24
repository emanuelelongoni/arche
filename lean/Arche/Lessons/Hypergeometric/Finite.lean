import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Apery

namespace Arche.Lessons.Hypergeometric.Finite
open Finset Filter Topology Apery
noncomputable section

/-- The limit `λ = 17 + 12 √2`. -/
def lam : ℝ := 17 + 12 * √2

lemma lam_eq : lam = (1 + √2) ^ 4 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [lam]; linear_combination (-(√2 ^ 2) - 4 * √2 - 8) * h

/-- `1/λ = 17 - 12√2`, so `λ + 1/λ = 34`. -/
lemma lam_quad : lam * (34 - lam) = 1 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [lam]; linear_combination (-144) * h

lemma lam_bounds : 33 < lam ∧ lam < 34 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  constructor <;> rw [lam] <;> nlinarith

lemma A_pos (n : ℕ) : 0 < (A n : ℝ) := by
  have : 0 < A n := by
    refine sum_pos (fun k hk => ?_) (by simp)
    have h1 : 0 < n.choose k := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)
    have h2 : 0 < (n + k).choose k := Nat.choose_pos (by omega)
    positivity
  exact_mod_cast this

/-- The binomial coefficients in the sum increase with `n`. -/
lemma A_mono (n : ℕ) : (A n : ℝ) ≤ A (n + 1) := by
  have : A n ≤ A (n + 1) := by
    refine le_trans (sum_le_sum fun k _ => ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n + 1 ≤ n + 1 + 1))
        fun k _ _ => by positivity)
    have h1 : (n.choose k : ℤ) ≤ (n + 1).choose k := by
      exact_mod_cast Nat.choose_le_choose k (by omega)
    have h2 : ((n + k).choose k : ℤ) ≤ (n + 1 + k).choose k := by
      exact_mod_cast Nat.choose_le_choose k (by omega)
    gcongr
  exact_mod_cast this

def rho (n : ℕ) : ℝ := A (n + 1) / A n
def P (n : ℝ) : ℝ := (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) / (n + 1) ^ 3
def Q (n : ℝ) : ℝ := n ^ 3 / (n + 1) ^ 3
def sigma (n : ℝ) : ℝ := lam * (1 - 3 / (2 * n))

lemma rho_ge (n : ℕ) : 1 ≤ rho n := (one_le_div (A_pos n)).mpr (A_mono n)

/-- The recurrence for the quotients. -/
lemma rho_rec {n : ℕ} (hn : 1 ≤ n) : rho n = P n - Q n / rho (n - 1) := by
  have h := recurrence hn
  have h' : ((n : ℝ) + 1) ^ 3 * A (n + 1) - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * A n
      + n ^ 3 * A (n - 1) = 0 := by exact_mod_cast h
  have e : n - 1 + 1 = n := by omega
  have p1 := (A_pos n).ne'
  have p2 := (A_pos (n - 1)).ne'
  have p3 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [rho, rho, P, Q, e]
  field_simp
  linear_combination h'

/-- Step 1. `σ_n` satisfies the recurrence up to `O(1/n²)`. -/
theorem approximate {n : ℝ} (hn : 3 ≤ n) :
    |P n - Q n / sigma (n - 1) - sigma n| ≤ 900 / n ^ 2 := by
  obtain ⟨b1, b2⟩ := lam_bounds
  have hx : lam ≠ 0 := by linarith
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : 0 < 2 * n - 5 := by linarith
  have h3 : 0 < n := by linarith
  have hs : sigma (n - 1) = lam * (2 * n - 5) / (2 * (n - 1)) := by
    rw [sigma]; field_simp; ring
  have inv : Q n / sigma (n - 1) =
      n ^ 3 * (34 - lam) * (2 * (n - 1)) / ((n + 1) ^ 3 * (2 * n - 5)) := by
    have h2' := h2.ne'
    have h4 : (n + 1) ^ 3 ≠ 0 := by positivity
    rw [hs, Q, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(n ^ 3 * (2 * (n - 1)) * (n + 1) ^ 3 * (2 * n - 5))) * lam_quad
  have eq : P n - Q n / sigma (n - 1) - sigma n =
      (n ^ 3 * (21 * lam - 402) - n ^ 2 * (lam + 250) - n * (29 * lam + 50) - 15 * lam) /
        ((2 * n - 5) * (2 * n) * (n + 1) ^ 3) := by
    have h2' := h2.ne'
    have h4 : (n + 1) ^ 3 ≠ 0 := by positivity
    have s2 : sigma n = lam * (2 * n - 3) / (2 * n) := by rw [sigma]; field_simp
    rw [inv, P, s2, div_sub_div _ _ h4 (by positivity), div_sub_div _ _ (by positivity)
      (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have den : 2 / 3 * n ^ 5 ≤ (2 * n - 5) * (2 * n) * (n + 1) ^ 3 := by
    have t1 : n / 3 ≤ 2 * n - 5 := by linarith
    have t2 : n ^ 3 ≤ (n + 1) ^ 3 := by gcongr; linarith
    calc 2 / 3 * n ^ 5 = n / 3 * (2 * n) * n ^ 3 := by ring
      _ ≤ _ := by gcongr
  have n1 : n ^ 2 * 3 ≤ n ^ 3 := by nlinarith [sq_nonneg n]
  have n2 : n * 9 ≤ n ^ 3 := by nlinarith [sq_nonneg n]
  have n3 : 27 ≤ n ^ 3 := by nlinarith [sq_nonneg n]
  have num : |n ^ 3 * (21 * lam - 402) - n ^ 2 * (lam + 250) - n * (29 * lam + 50) - 15 * lam|
      ≤ 600 * n ^ 3 := by
    have q3 : 0 ≤ n ^ 3 := by positivity
    have q2 : 0 ≤ n ^ 2 := by positivity
    have u3 := mul_nonneg q3 (by linarith : 0 ≤ 34 - lam)
    have l3 := mul_nonneg q3 (by linarith : 0 ≤ lam - 33)
    have u2 := mul_nonneg q2 (by linarith : 0 ≤ 34 - lam)
    have l2 := mul_nonneg q2 (by linarith : 0 ≤ lam - 33)
    have u1 := mul_nonneg h3.le (by linarith : 0 ≤ 34 - lam)
    have l1 := mul_nonneg h3.le (by linarith : 0 ≤ lam - 33)
    rw [abs_le]; constructor <;> nlinarith
  rw [eq, abs_div, abs_of_pos (a := (2 * n - 5) * (2 * n) * (n + 1) ^ 3) (by positivity)]
  calc _ ≤ 600 * n ^ 3 / (2 / 3 * n ^ 5) := by gcongr
    _ = 900 / n ^ 2 := by field_simp; norm_num

/-- Step 2, first half: the error is halved in each step, up to `900/n²`. -/
lemma error_step {n : ℕ} (hn : 3 ≤ n) :
    |rho n - sigma n| ≤ 1 / 2 * |rho (n - 1) - sigma (n - 1 : ℕ)| + 900 / n ^ 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have c : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c]
  obtain ⟨b1, _⟩ := lam_bounds
  have r1 := rho_ge (n - 1)
  have s1 : 2 ≤ sigma (n - 1) := by
    have : 3 / (2 * ((n : ℝ) - 1)) ≤ 3 / 4 := by
      apply div_le_div_of_nonneg_left <;> linarith
    rw [sigma]; nlinarith
  have q0 : 0 ≤ Q n := by unfold Q; positivity
  have q1 : Q n ≤ 1 := by
    unfold Q; rw [div_le_one (by positivity)]; gcongr; linarith
  have split : rho n - sigma n = Q n / (rho (n - 1) * sigma (n - 1)) *
      (rho (n - 1) - sigma (n - 1)) + (P n - Q n / sigma (n - 1) - sigma n) := by
    rw [rho_rec (by omega : 1 ≤ n)]
    have h1 : rho (n - 1) ≠ 0 := by linarith
    have h2 : sigma (n - 1) ≠ 0 := by linarith
    field_simp; ring
  have factor : |Q n / (rho (n - 1) * sigma (n - 1))| ≤ 1 / 2 := by
    have : 2 ≤ rho (n - 1) * sigma (n - 1) := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by norm_num) q1 (by norm_num) this
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ (approximate hn'))
  rw [abs_mul]; gcongr

/-- Step 2. Part (a) as a bound for all `n ≥ 1`. -/
theorem quotients : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |rho n - lam * (1 - 3 / (2 * n))| ≤ C / n ^ 2 := by
  set c' : ℝ := 3600 + 25 * |rho 5 - sigma (5 : ℕ)|
  have c1 : 3600 ≤ c' := by simp only [c']; linarith [abs_nonneg (rho 5 - sigma (5 : ℕ))]
  have large : ∀ n : ℕ, 5 ≤ n → |rho n - sigma n| ≤ c' / n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [le_div_iff₀ (by norm_num)]; push_cast; simp only [c']; push_cast; linarith
    | succ n hn ih =>
      have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have e := error_step (n := n + 1) (by omega)
      rw [Nat.add_sub_cancel] at e
      have grow : 1 / (n : ℝ) ^ 2 ≤ 3 / 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc _ ≤ 1 / 2 * (c' / n ^ 2) + 900 / ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
        _ = 1 / 2 * c' * (1 / (n : ℝ) ^ 2) + 900 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ 1 / 2 * c' * (3 / 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) +
            900 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = (3 / 4 * c' + 900) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ c' * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr; linarith
        _ = _ := by ring
  -- the finitely many small `n` only make the constant larger
  set s : ℝ := ∑ n ∈ range 5, |rho n - sigma n| * n ^ 2
  have s0 : 0 ≤ s := sum_nonneg fun n _ => by positivity
  refine ⟨c' + s, by linarith, fun n hn => ?_⟩
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt 5 n with h | h
  · exact (large n h).trans (by gcongr; linarith)
  · rw [le_div_iff₀ (by positivity)]
    have := single_le_sum (f := fun n : ℕ => |rho n - sigma n| * (n : ℝ) ^ 2)
      (fun n _ => by positivity) (mem_range.mpr h)
    exact this.trans (by linarith)

theorem quotient_limit : Tendsto rho atTop (𝓝 lam) := by
  obtain ⟨C, _, hC⟩ := quotients
  have i1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have i2 : Tendsto (fun n : ℕ => C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (i1.pow 2).const_mul C
  have d : Tendsto (fun n : ℕ => rho n - lam * (1 - 3 / (2 * n))) atTop (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop 1] with n hn using hC n hn) i2
  have m : Tendsto (fun n : ℕ => lam * (1 - 3 / 2 * (1 / (n : ℝ)))) atTop (𝓝 lam) := by
    simpa using ((i1.const_mul (3 / 2)).const_sub 1).const_mul lam
  have := d.add m
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [show lam * (1 - 3 / (2 * (n : ℝ))) = lam * (1 - 3 / 2 * (1 / (n : ℝ))) by
    rw [mul_one_div, div_div]]
  ring

/-- `ln(1+x) = x + O(x²)`. -/
lemma log_near {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have p : 0 < 1 + x := by linarith
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have : x - 2 * x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ p]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 + 2 * x)]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

def l (n : ℕ) : ℝ := Real.log (A n) - n * Real.log lam + 3 / 2 * Real.log n

lemma l_step {n : ℕ} (hn : 1 ≤ n) :
    l (n + 1) - l n = Real.log (rho n / lam) + 3 / 2 * Real.log (1 + 1 / n) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have pl : lam ≠ 0 := by linarith [lam_bounds.1]
  rw [rho, Real.log_div (div_pos (A_pos _) (A_pos _)).ne' pl,
    Real.log_div (A_pos _).ne' (A_pos _).ne',
    show 1 + 1 / (n : ℝ) = (n + 1) / n by field_simp, Real.log_div (by positivity) pn.ne', l, l]
  push_cast; ring

/-- Step 3. The differences of `l` are `O(1/n²)`, so `l` converges. -/
theorem l_limit : ∃ s, Tendsto l atTop (𝓝 s) := by
  obtain ⟨C, C0, hC⟩ := quotients
  have pl : 33 < lam := lam_bounds.1
  set M : ℝ := 2 + C
  have bound : ∀ᶠ n : ℕ in atTop, ‖l (n + 1) - l n‖ ≤ (C + 2 * M ^ 2 + 3) * (1 / (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (Nat.ceil (2 * M))] with n h2 hM
    have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have pn : (0 : ℝ) < n := by linarith
    have hM' : 2 * M ≤ n := Nat.ceil_le.mp hM
    set d : ℝ := rho n / lam - (1 - 3 / (2 * n)) with hd
    have d1 : |d| ≤ C / n ^ 2 := by
      have e : d = (rho n - lam * (1 - 3 / (2 * n))) / lam := by
        rw [hd, sub_div, mul_div_cancel_left₀ _ (by linarith : lam ≠ 0)]
      rw [e, abs_div, abs_of_pos (by linarith : 0 < lam)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hC n (by omega))
    have d2 : C / (n : ℝ) ^ 2 ≤ C / n := by
      apply div_le_div_of_nonneg_left C0.le pn; nlinarith
    set x : ℝ := -(3 / (2 * n)) + d with hx
    have x1 : |x| ≤ M / n := by
      have : |-(3 / (2 * (n : ℝ)))| ≤ 2 / n := by
        rw [abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) pn]; linarith
      calc |x| ≤ 2 / n + C / n := (abs_add_le _ _).trans (by linarith)
        _ = M / n := by simp only [M]; ring
    have x2 : |x| ≤ 1 / 2 := x1.trans (by rw [div_le_div_iff₀ pn (by norm_num)]; linarith)
    have lx := log_near x2
    have ly := log_near (x := 1 / (n : ℝ)) (by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) h2')
    have xx : x ^ 2 ≤ M ^ 2 * (1 / (n : ℝ) ^ 2) := by
      have := pow_le_pow_left₀ (abs_nonneg x) x1 2
      rw [sq_abs] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    have e : l (n + 1) - l n = (Real.log (1 + x) - x) +
        3 / 2 * (Real.log (1 + 1 / n) - 1 / n) + d := by
      rw [l_step (by omega), show rho n / lam = 1 + x by rw [hx, hd]; ring, hx]
      field_simp; ring
    rw [e, Real.norm_eq_abs]
    have t1 := abs_add_le (Real.log (1 + x) - x + 3 / 2 * (Real.log (1 + 1 / n) - 1 / n)) d
    have t2 := abs_add_le (Real.log (1 + x) - x) (3 / 2 * (Real.log (1 + 1 / n) - 1 / n))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at t2
    have y : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by ring
    rw [y] at ly
    have d3 : C / (n : ℝ) ^ 2 = C * (1 / (n : ℝ) ^ 2) := by ring
    rw [d3] at d1
    linarith
  have sq : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have sum : Summable fun n => l (n + 1) - l n :=
    Summable.of_norm_bounded_eventually_nat (sq.mul_left _) bound
  refine ⟨_, ((sum.hasSum.tendsto_sum_nat).add_const (l 0)).congr fun n => ?_⟩
  rw [sum_range_sub]; ring

/-- comb.hypergeometric.finite.proof. Part (a) with an explicit constant for all `n ≥ 1`, the limit
of the quotients, and part (b). -/
theorem certificate :
    lam = (1 + √2) ^ 4 ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(A (n + 1) : ℝ) / A n - lam * (1 - 3 / (2 * n))| ≤ C / n ^ 2) ∧
    Tendsto (fun n => (A (n + 1) : ℝ) / A n) atTop (𝓝 lam) ∧
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ => (A n : ℝ) * (lam ^ n)⁻¹ * (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 C) := by
  refine ⟨lam_eq, ?_, quotient_limit, ?_⟩
  · obtain ⟨C, _, h⟩ := quotients
    exact ⟨C, h⟩
  · obtain ⟨s, hs⟩ := l_limit
    refine ⟨Real.exp s, Real.exp_pos s, ((Real.continuous_exp.tendsto s).comp hs).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pn : (0 : ℝ) < n := by exact_mod_cast hn
    have pl : 0 < lam := by linarith [lam_bounds.1]
    simp only [Function.comp, l]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log (A_pos n), Real.exp_natCast_mul, Real.exp_log pl,
      Real.rpow_def_of_pos pn, div_eq_mul_inv, mul_comm (3 / 2 : ℝ)]

end
end Arche.Lessons.Hypergeometric.Finite
