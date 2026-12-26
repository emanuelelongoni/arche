import Mathlib

/-! Sums of unit fractions with rapidly growing denominators (`nt.irrational.unit-fractions`).

The sequence is indexed from `0`: `a 0, a 1, …` stands for `a_1, a_2, …`. -/

namespace Arche.Lessons.Next.N5Irrational.UnitFractions
open Finset Filter Topology

/-- The hypothesis: integers `≥ 2` with `a_(n+1) ≥ a_n² - a_n + 1`. -/
structure Fast (a : ℕ → ℤ) : Prop where
  two_le : ∀ n, 2 ≤ a n
  grow : ∀ n, a n ^ 2 - a n + 1 ≤ a (n + 1)

/-- The rest `R_n` of the series. -/
noncomputable def R (a : ℕ → ℤ) (n : ℕ) : ℝ := ∑' k, 1 / (a (k + n) : ℝ)

variable {a : ℕ → ℤ}

private lemma real2 (h : Fast a) (n : ℕ) : (2 : ℝ) ≤ a n := by exact_mod_cast h.two_le n

/-- The denominators tend to infinity: each step adds at least `(a_n - 1)² ≥ 1`. -/
private lemma large (h : Fast a) (n k : ℕ) : (k : ℝ) + 1 ≤ (a (k + n) : ℝ) - 1 := by
  induction k with
  | zero => have := real2 h n; simp; linarith
  | succ k ih =>
    have g : (a (k + n) : ℝ) ^ 2 - a (k + n) + 1 ≤ a (k + n + 1) := by
      exact_mod_cast h.grow (k + n)
    have := real2 h (k + n)
    rw [show k + 1 + n = k + n + 1 by ring]; push_cast; nlinarith

private lemma tail_zero (h : Fast a) (n : ℕ) :
    Tendsto (fun K => 1 / ((a (K + n) : ℝ) - 1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun K => ?_) (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  · have := real2 h (K + n); exact one_div_nonneg.mpr (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (large h n K)

/-- `1/a_k = 1/(a_k-1) - 1/(a_k(a_k-1)) ≤ 1/(a_k-1) - 1/(a_(k+1)-1)`. -/
private lemma one_step (h : Fast a) (k : ℕ) :
    1 / (a k : ℝ) ≤ 1 / ((a k : ℝ) - 1) - 1 / ((a (k + 1) : ℝ) - 1) := by
  have h2 := real2 h k
  have g : (a k : ℝ) ^ 2 - a k + 1 ≤ a (k + 1) := by exact_mod_cast h.grow k
  have e : 1 / (a k : ℝ) = 1 / ((a k : ℝ) - 1) - 1 / (a k * ((a k : ℝ) - 1)) := by
    have : (a k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have p : (0 : ℝ) < a k * ((a k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [e]
  have := one_div_le_one_div_of_le p (show (a k : ℝ) * (a k - 1) ≤ a (k + 1) - 1 by nlinarith)
  linarith

private lemma one_step_eq (h : Fast a) {k : ℕ} (e : a (k + 1) = a k ^ 2 - a k + 1) :
    1 / (a k : ℝ) = 1 / ((a k : ℝ) - 1) - 1 / ((a (k + 1) : ℝ) - 1) := by
  have h2 := real2 h k
  have n1 : (a k : ℝ) - 1 ≠ 0 := by linarith
  have n0 : (a k : ℝ) ≠ 0 := by linarith
  have : (a (k + 1) : ℝ) - 1 = a k * (a k - 1) := by rw [e]; push_cast; ring
  rw [this]; field_simp

/-- Step 1: the rests exist and `R_n ≤ 1/(a_n - 1)`. -/
lemma rest (h : Fast a) (n : ℕ) : Summable (fun k => 1 / (a (k + n) : ℝ)) ∧
    R a n ≤ 1 / ((a n : ℝ) - 1) := by
  have nn (k) : 0 ≤ 1 / (a (k + n) : ℝ) := one_div_nonneg.mpr (by linarith [real2 h (k + n)])
  have part (K : ℕ) : ∑ k ∈ range K, 1 / (a (k + n) : ℝ) ≤ 1 / ((a n : ℝ) - 1) := by
    have t : ∑ k ∈ range K, 1 / (a (k + n) : ℝ)
        ≤ 1 / ((a n : ℝ) - 1) - 1 / ((a (K + n) : ℝ) - 1) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ, show K + 1 + n = K + n + 1 by ring]
        linarith [one_step h (K + n)]
    have : 0 ≤ 1 / ((a (K + n) : ℝ) - 1) := one_div_nonneg.mpr (by linarith [real2 h (K + n)])
    linarith
  exact ⟨summable_of_sum_range_le nn part, Real.tsum_le_of_sum_range_le nn part⟩

/-- Step 1, the case of equality. -/
lemma rest_eq (h : Fast a) {n : ℕ} (e : ∀ k, n ≤ k → a (k + 1) = a k ^ 2 - a k + 1) :
    R a n = 1 / ((a n : ℝ) - 1) := by
  have t (K : ℕ) : ∑ k ∈ range K, 1 / (a (k + n) : ℝ)
      = 1 / ((a n : ℝ) - 1) - 1 / ((a (K + n) : ℝ) - 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, show K + 1 + n = K + n + 1 by ring, ih,
        one_step_eq h (e (K + n) (by omega))]
      ring
  refine tendsto_nhds_unique (rest h n).1.hasSum.tendsto_sum_nat ?_
  simp_rw [t]
  simpa using tendsto_const_nhds.sub (tail_zero h n)

private lemma rest_succ (h : Fast a) (n : ℕ) : R a (n + 1) = R a n - 1 / (a n : ℝ) := by
  have := (rest h n).1.tsum_eq_zero_add
  simp only [zero_add] at this
  unfold R
  rw [this]
  simp only [show ∀ k, k + 1 + n = k + (n + 1) from fun k => by ring]
  ring

private lemma rest_pos (h : Fast a) (n : ℕ) : 0 < R a n :=
  (rest h n).1.tsum_pos (fun k => one_div_nonneg.mpr (by linarith [real2 h (k + n)])) 0
    (one_div_pos.mpr (by linarith [real2 h (0 + n)]))

/-- Step 2: if the sum is `p/q`, then `q a_1 ⋯ a_(n-1) R_n` is an integer. -/
private lemma whole (h : Fast a) {p q : ℤ} (hq : 1 ≤ q) (e : R a 0 = p / q) (n : ℕ) :
    ∃ z : ℤ, (z : ℝ) = q * (∏ i ∈ range n, (a i : ℝ)) * R a n := by
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  induction n with
  | zero => exact ⟨p, by rw [e]; simp; field_simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨a n * z - q * ∏ i ∈ range n, a i, ?_⟩
    have : (a n : ℝ) ≠ 0 := by linarith [real2 h n]
    push_cast
    rw [hz, prod_range_succ, rest_succ h]
    field_simp

/-- Steps 2 and 3: a rational sum forces the rule from some place on. -/
lemma forces (h : Fast a) (hr : ¬ Irrational (R a 0)) :
    ∃ m, ∀ n, m ≤ n → a (n + 1) = a n ^ 2 - a n + 1 := by
  obtain ⟨r, hr⟩ := not_not.mp hr
  have hd : (1 : ℤ) ≤ r.den := by exact_mod_cast r.den_pos
  have e : R a 0 = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
    rw [← hr]; exact_mod_cast (Rat.num_div_den r).symm
  choose N hN using whole h hd e
  set q : ℝ := ((r.den : ℤ) : ℝ)
  have q0 : 0 < q := by simp only [q]; exact_mod_cast r.den_pos
  have P0 (n) : 0 < q * ∏ i ∈ range n, (a i : ℝ) :=
    mul_pos q0 (prod_pos fun i _ => by linarith [real2 h i])
  have pos (n) : 0 < N n := by
    have : (0 : ℝ) < N n := by rw [hN]; exact mul_pos (P0 n) (rest_pos h n)
    exact_mod_cast this
  have diff (n) : (N (n + 1) : ℝ) - N n
      = (q * ∏ i ∈ range n, (a i : ℝ)) * (((a n : ℝ) - 1) * R a n - 1) := by
    have : (a n : ℝ) ≠ 0 := by linarith [real2 h n]
    rw [hN, hN, prod_range_succ, rest_succ h]; field_simp; ring
  have step (n) : N (n + 1) ≤ N n := by
    have a1 : 0 < (a n : ℝ) - 1 := by linarith [real2 h n]
    have b := (le_div_iff₀' a1).mp (rest h n).2
    have : (N (n + 1) : ℝ) - N n ≤ 0 := by
      rw [diff]; exact mul_nonpos_of_nonneg_of_nonpos (P0 n).le (by linarith)
    exact_mod_cast sub_nonpos.mp this
  -- positive integers cannot decrease infinitely often
  have anti : Antitone fun n => (N n).toNat :=
    antitone_nat_of_succ_le fun n => Int.toNat_le_toNat (step n)
  obtain ⟨m, hm⟩ := Nat.sInf_mem (Set.range_nonempty fun n => (N n).toNat)
  have const (n) (hn : m ≤ n) : N n = N m := by
    have h1 : (N n).toNat ≤ (N m).toNat := anti hn
    have h2 : (N m).toNat ≤ (N n).toNat := by
      have := Nat.sInf_le (Set.mem_range_self (f := fun n => (N n).toNat) n)
      rw [← hm] at this; exact this
    have := pos n; have := pos m; omega
  have rests (n) (hn : m ≤ n) : R a n = 1 / ((a n : ℝ) - 1) := by
    have d := diff n
    rw [const n hn, const (n + 1) (by omega), sub_self] at d
    have := (mul_eq_zero.mp d.symm).resolve_left (P0 n).ne'
    rw [eq_div_iff (by linarith [real2 h n])]; linarith
  refine ⟨m, fun n hn => ?_⟩
  have s := rest_succ h n
  rw [rests n hn, rests (n + 1) (by omega)] at s
  have a0 := real2 h n
  have n1 : (a n : ℝ) - 1 ≠ 0 := by linarith
  have n0 : (a n : ℝ) ≠ 0 := by linarith
  have s' : 1 / ((a (n + 1) : ℝ) - 1) = 1 / (a n * ((a n : ℝ) - 1)) := by
    rw [s]; field_simp; ring
  have s'' : (a (n + 1) : ℝ) - 1 = a n * ((a n : ℝ) - 1) := by
    rw [one_div, one_div] at s'; exact inv_injective s'
  have : (a (n + 1) : ℝ) = a n ^ 2 - a n + 1 := by linarith
  exact_mod_cast this

/-- Step 4: the converse, with the value of the sum. -/
lemma converse (h : Fast a) {m : ℕ} (e : ∀ n, m ≤ n → a (n + 1) = a n ^ 2 - a n + 1) :
    ∑' n, 1 / (a n : ℝ) = ∑ k ∈ range m, 1 / (a k : ℝ) + 1 / ((a m : ℝ) - 1) := by
  rw [← rest_eq h e]
  exact ((rest h 0).1.sum_add_tsum_nat_add m).symm

/-- `nt.irrational.unit-fractions.proof`. The sum is finite, and it is rational exactly if
`a_(n+1) = a_n² - a_n + 1` from some place on. -/
theorem unitFractions (a : ℕ → ℤ) (h2 : ∀ n, 2 ≤ a n)
    (hg : ∀ n, a n ^ 2 - a n + 1 ≤ a (n + 1)) :
    Summable (fun n => 1 / (a n : ℝ)) ∧
    ((∃ r : ℚ, ∑' n, 1 / (a n : ℝ) = r) ↔
      ∃ m, ∀ n, m ≤ n → a (n + 1) = a n ^ 2 - a n + 1) := by
  have h : Fast a := ⟨h2, hg⟩
  refine ⟨(rest h 0).1, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact forces h fun hi => hi ⟨r, hr.symm⟩
  · rintro ⟨m, e⟩
    exact ⟨∑ k ∈ range m, 1 / (a k : ℚ) + 1 / ((a m : ℚ) - 1), by
      rw [converse h e]; push_cast; rfl⟩

/-- The example of the statement: `∑ 1 / 2^(2^n)` is irrational. -/
theorem towers : Irrational (∑' n : ℕ, 1 / (2 : ℝ) ^ 2 ^ n) := by
  have sq (n : ℕ) : (2 : ℤ) ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]
  have two (n : ℕ) : (2 : ℤ) ≤ 2 ^ 2 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.one_le_two_pow (n := n))
  have key := (unitFractions (fun n => 2 ^ 2 ^ n) two
    (fun n => by simp only [sq]; linarith [two n])).2
  push_cast at key
  rintro ⟨r, hr⟩
  obtain ⟨m, hm⟩ := key.mp ⟨r, hr.symm⟩
  have := hm m le_rfl
  rw [sq] at this
  linarith [two m]

end Arche.Lessons.Next.N5Irrational.UnitFractions
