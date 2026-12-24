import Mathlib
import Arche.Lessons.Approximation.ZetaThreeIntegrals

/-! The irrationality of `ζ(3)`. -/

namespace Arche.Lessons.Approximation.ZetaThree
open Filter Topology Finset ZetaThreeIntegrals

/-- For a prime `p` the highest power that divides `d_n` is at most `n`, so `d_n ≤ n^{π(n)}`. -/
lemma lcm_le (n : ℕ) (hn : n ≠ 0) : d n ≤ n ^ n.primeCounting := by
  change Nat.lcmUpto n ≤ _
  rw [Nat.lcmUpto_eq_prod]
  calc _ ≤ ∏ p ∈ Nat.primesLE n, n := Finset.prod_le_prod fun p hp => by
        rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp)]
        exact Nat.pow_log_le_self p hn
    _ = _ := by rw [Finset.prod_const, Nat.primesLE_card_eq_primeCounting]

/-- Step 1. -/
lemma first : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ Real.exp (1.05 * n) := by
  have pnt : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    exact (div_pos (by linarith) this).ne'
  have pn := pnt.comp tendsto_natCast_atTop_atTop
  filter_upwards [pn.eventually_lt_const (by norm_num : (1 : ℝ) < 1.05), eventually_gt_atTop 1]
    with n h hn
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have lp := Real.log_pos h1
  simp only [Function.comp, Nat.floor_natCast] at h
  rw [div_lt_iff₀ (by positivity)] at h
  calc (d n : ℝ) ≤ (n : ℝ) ^ n.primeCounting := by exact_mod_cast lcm_le n (by omega)
    _ = Real.exp (n.primeCounting * Real.log n) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right h.le lp.le
        calc _ ≤ _ := this
          _ = _ := by field_simp

lemma exp_lt : Real.exp 3.15 < 24 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 0.15 ≤ 1 / 0.85 := by
    have := Real.add_one_le_exp (-0.15 : ℝ)
    rw [Real.exp_neg] at this
    rw [le_div_iff₀ (by norm_num)]
    have p := Real.exp_pos 0.15
    have := mul_le_mul_of_nonneg_left this p.le
    rw [mul_inv_cancel₀ p.ne'] at this
    linarith
  have e : Real.exp 3.15 = Real.exp 1 ^ 3 * Real.exp 0.15 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  rw [e]
  calc _ ≤ (2.7182818286 : ℝ) ^ 3 * (1 / 0.85) := by gcongr
    _ < 24 := by norm_num

/-- nt.approx.zeta-three.proof. -/
theorem irrational : Irrational (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3) := by
  change Irrational zeta3
  rintro ⟨q, hq⟩
  -- `ζ(3) = A/B` with integers `A` and `B ≥ 1`
  let A : ℤ := q.num
  let B : ℕ := q.den
  have hB : 0 < B := q.den_pos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hz : (B : ℝ) * zeta3 = A := by
    rw [← hq]; exact_mod_cast Rat.den_mul_eq_num q
  let N (n : ℕ) : ℝ := B * (d n : ℝ) ^ 3 * I n
  -- `N_n` is a positive integer
  have int (n : ℕ) : ∃ m : ℤ, N n = m := by
    obtain ⟨m, hm⟩ := denominators n
    have hm' : (d n : ℝ) ^ 3 * b n = m := by exact_mod_cast hm
    refine ⟨a n * d n ^ 3 * A - B * m, ?_⟩
    push_cast
    rw [← hm', ← hz]
    simp only [N, value]; ring
  have dpos (n : ℕ) : (0 : ℝ) < d n := by exact_mod_cast Nat.lcmUpto_pos n
  have one (n : ℕ) : 1 ≤ N n := by
    obtain ⟨m, hm⟩ := int n
    have pos : 0 < N n := mul_pos (mul_pos hBr (pow_pos (dpos n) 3)) (size n).1
    rw [hm] at pos ⊢
    exact_mod_cast (by exact_mod_cast pos : 0 < m)
  -- the upper bound for large `n`
  have upper : ∀ᶠ n : ℕ in atTop, N n ≤ 2 * B * zeta3 * (Real.exp 3.15 / 27) ^ n := by
    filter_upwards [first] with n hn
    have cube : (d n : ℝ) ^ 3 ≤ Real.exp 3.15 ^ n := by
      calc _ ≤ Real.exp (1.05 * n) ^ 3 := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc N n ≤ B * Real.exp 3.15 ^ n * (2 * zeta3 / 27 ^ n) :=
          mul_le_mul (by gcongr) (size n).2 (size n).1.le (by positivity)
      _ = _ := by rw [div_pow]; ring
  have zero : Tendsto (fun n : ℕ => 2 * B * zeta3 * (Real.exp 3.15 / 27) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.exp 3.15 / 27) (by positivity)
      (by rw [div_lt_one (by norm_num)]; linarith [exp_lt])).const_mul (2 * B * zeta3)
    simpa using this
  obtain ⟨n, h1, h2⟩ := (upper.and (zero.eventually_lt_const one_pos)).exists
  linarith [one n]

end Arche.Lessons.Approximation.ZetaThree

