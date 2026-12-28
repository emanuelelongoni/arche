import Mathlib

/-! The sequence `2, 3, 7, 43, 1807, …` (`nt.irrational.eg-two-to-one`).

The sequence is indexed from `0`: `s 0, s 1, …` stands for `s_1, s_2, …`. -/

namespace Arche.Lessons.Next.N5Irrational.TwoToOne
open Finset Filter Topology

/-- `s_1 = 2` and `s_(n+1) = s_n² - s_n + 1`. -/
def s : ℕ → ℤ
  | 0 => 2
  | n + 1 => s n ^ 2 - s n + 1

/-- `s_(n+1) = s_1 ⋯ s_n + 1`. -/
lemma product (n : ℕ) : s (n + 1) = ∏ i ∈ range (n + 1), s i + 1 := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    have e : ∏ i ∈ range (n + 1), s i = s (n + 1) - 1 := by linarith
    rw [prod_range_succ, e, s]; ring

lemma two_le (n : ℕ) : 2 ≤ s n := by
  induction n with
  | zero => simp [s]
  | succ n ih => rw [s]; nlinarith

private lemma prod_pos' (n : ℕ) : (0 : ℝ) < ∏ i ∈ range n, (s i : ℝ) :=
  prod_pos fun i _ => by have : (2 : ℝ) ≤ s i := by exact_mod_cast two_le i
                         linarith

/-- `1/s_1 + ⋯ + 1/s_n = 1 - 1/(s_1 ⋯ s_n)`. -/
lemma partialSum (n : ℕ) :
    ∑ i ∈ range (n + 1), 1 / (s i : ℝ) = 1 - 1 / ∏ i ∈ range (n + 1), (s i : ℝ) := by
  induction n with
  | zero => norm_num [s]
  | succ n ih =>
    -- `1/(s_(n+1) - 1) - 1/s_(n+1) = 1/((s_(n+1) - 1) s_(n+1))`
    have e : ∏ i ∈ range (n + 1), (s i : ℝ) = s (n + 1) - 1 := by
      have := product n
      have h : (s (n + 1) : ℝ) = ∏ i ∈ range (n + 1), (s i : ℝ) + 1 := by exact_mod_cast this
      linarith
    have p := prod_pos' (n + 1)
    rw [e] at p
    have s0 : (s (n + 1) : ℝ) ≠ 0 := by linarith
    rw [sum_range_succ, ih, prod_range_succ _ (n + 1), e]
    field_simp; ring

private lemma pow_le_prod (n : ℕ) : (2 : ℝ) ^ n ≤ ∏ i ∈ range n, (s i : ℝ) := by
  have : ∏ _i ∈ range n, (2 : ℝ) ≤ ∏ i ∈ range n, (s i : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by exact_mod_cast two_le i
  simpa using this

/-- The sum of all `1/s_n` is `1`. -/
lemma sum_one : HasSum (fun n => 1 / (s n : ℝ)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => one_div_nonneg.mpr (by
    have : (2 : ℝ) ≤ s n := by exact_mod_cast two_le n
    linarith), ← tendsto_add_atTop_iff_nat 1]
  simp_rw [partialSum]
  have : Tendsto (fun n => 1 / ∏ i ∈ range (n + 1), (s i : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => one_div_nonneg.mpr (prod_pos' _).le) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_prod _)
  simpa using tendsto_const_nhds.sub this

/-- A later number leaves the remainder `1` on division by an earlier one. -/
lemma remainder {i j : ℕ} (h : i < j) : s j % s i = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have d : s i ∣ ∏ i ∈ range (n + 1), s i := dvd_prod_of_mem _ (mem_range.mpr h)
  rw [product, Int.add_emod, Int.emod_eq_zero_of_dvd d, zero_add, Int.emod_emod_of_dvd _ dvd_rfl]
  exact Int.emod_eq_of_lt (by norm_num) (by linarith [two_le i])

/-- Two different members have no common prime factor. -/
lemma noCommon {i j : ℕ} (h : i ≠ j) {p : ℕ} (hp : p.Prime) (h1 : (p : ℤ) ∣ s i)
    (h2 : (p : ℤ) ∣ s j) : False := by
  wlog hij : i < j generalizing i j
  · exact this h.symm h2 h1 (by omega)
  have e := Int.emod_add_mul_ediv (s j) (s i)
  rw [remainder hij] at e
  have : (p : ℤ) ∣ 1 := by
    rw [← e] at h2; exact (Int.dvd_add_left (h1.mul_right _)).mp h2
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

/-- The prime factors of the members give infinitely many primes. -/
lemma infinitelyMany : {p : ℕ | p.Prime ∧ ∃ n, (p : ℤ) ∣ s n}.Infinite := by
  have pr (n : ℕ) : (s n).natAbs.minFac.Prime :=
    Nat.minFac_prime (by have := two_le n; omega)
  have dv (n : ℕ) : ((s n).natAbs.minFac : ℤ) ∣ s n := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  refine Set.infinite_of_injective_forall_mem (f := fun n => (s n).natAbs.minFac) ?_
    fun n => ⟨pr n, n, dv n⟩
  intro i j hij
  by_contra h
  exact noCommon h (pr i) (dv i) (by simp only at hij; rw [hij]; exact dv j)

/-- `nt.irrational.eg-two-to-one`. The first members; the product formula and the partial sums;
the sum is `1`; the comparison with seven terms of the series of `e`; and the prime factors. -/
theorem twoToOne :
    (s 0 = 2 ∧ s 1 = 3 ∧ s 2 = 7 ∧ s 3 = 43 ∧ s 4 = 1807 ∧ s 5 = 3263443) ∧
    (∀ n, s (n + 1) = ∏ i ∈ range (n + 1), s i + 1) ∧
    (∀ n, ∑ i ∈ range (n + 1), 1 / (s i : ℝ) = 1 - 1 / ∏ i ∈ range (n + 1), (s i : ℝ)) ∧
    HasSum (fun n => 1 / (s n : ℝ)) 1 ∧
    (0 < 1 - ∑ i ∈ range 6, 1 / (s i : ℝ) ∧ 1 - ∑ i ∈ range 6, 1 / (s i : ℝ) < 1 / 10 ^ 13) ∧
    (∑ k ∈ range 7, 1 / (k.factorial : ℝ) = 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720 ∧
      2 / 10 ^ 4 < |Real.exp 1 - ∑ k ∈ range 7, 1 / (k.factorial : ℝ)|) ∧
    (∀ i j, i < j → s j % s i = 1) ∧
    (∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ s i → ¬ (p : ℤ) ∣ s j) ∧
    {p : ℕ | p.Prime ∧ ∃ n, (p : ℤ) ∣ s n}.Infinite ∧
    ((1807 : ℕ) = 13 * 139 ∧ Nat.Prime 13 ∧ Nat.Prime 139) := by
  refine ⟨by norm_num [s], product, partialSum, sum_one, ?_, ?_, fun i j => remainder,
    fun i j h p hp h1 h2 => noCommon h hp h1 h2, infinitelyMany, by norm_num⟩
  · rw [partialSum 5]; norm_num [prod_range_succ, s]
  · have e : ∑ k ∈ range 7, 1 / (k.factorial : ℝ)
        = 1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 + 1 / 120 + 1 / 720 := by
      norm_num [sum_range_succ, Nat.factorial]
    refine ⟨e, ?_⟩
    rw [e]
    have := Real.exp_one_gt_d9
    exact lt_of_lt_of_le (by norm_num at this ⊢; linarith) (le_abs_self _)

end Arche.Lessons.Next.N5Irrational.TwoToOne
