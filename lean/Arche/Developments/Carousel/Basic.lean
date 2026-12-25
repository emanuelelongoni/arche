import Arche.Lessons.First.W5Operators.Exponential

set_option autoImplicit false

/-!
# Lemmas for the claims of `dev.ana.operators.exponential.carousel`

The exponential `exp A` of a bounded linear map is the sum of the series `∑ Aᵏ/k!`, as defined in the
certificate of the atom `ana.operators.exponential`. Here are the estimates of the problem
"A little of each".
-/

namespace Arche.Developments.Carousel.Basic

open Finset
open scoped Nat
open Arche.Lessons.First.W5Operators.Exponential

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The identity has at most the norm `1` (it is `0` on the space with one point). -/
theorem norm_one_le : ‖(1 : V →L[𝕜] V)‖ ≤ 1 := by
  simpa using norm_pow_le_pow (1 : V →L[𝕜] V) 0

/-- Powers of a map with `‖S‖ ≤ q`. -/
theorem norm_pow_le_of_le {S : V →L[𝕜] V} {q : ℝ} (h : ‖S‖ ≤ q) (k : ℕ) : ‖S ^ k‖ ≤ q ^ k :=
  (norm_pow_le_pow S k).trans (pow_le_pow_left₀ (norm_nonneg S) h k)

/-- Exchange one factor at a time: neighbours cancel. -/
theorem telescope (S T : V →L[𝕜] V) (n : ℕ) :
    ∑ k ∈ range n, S ^ k * (S - T) * T ^ (n - 1 - k) = S ^ n - T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ k ∈ range n, S ^ k * (S - T) * T ^ (n + 1 - 1 - k)
        = (∑ k ∈ range n, S ^ k * (S - T) * T ^ (n - 1 - k)) * T := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have : n + 1 - 1 - k = (n - 1 - k) + 1 := by have := mem_range.1 hk; omega
      rw [this, pow_succ, mul_assoc _ _ T]
    rw [sum_range_succ, h, ih, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ,
      pow_succ]
    noncomm_ring

/-- If `‖S‖, ‖T‖ ≤ e^(c/n)`, then `‖Sⁿ - Tⁿ‖ ≤ n e^c ‖S - T‖`. -/
theorem norm_pow_sub_pow_le {S T : V →L[𝕜] V} {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hS : ‖S‖ ≤ Real.exp (c / n)) (hT : ‖T‖ ≤ Real.exp (c / n)) :
    ‖S ^ n - T ^ n‖ ≤ n * Real.exp c * ‖S - T‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have term : ∀ k ∈ range n,
      ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖ ≤ Real.exp c * ‖S - T‖ := fun k hk => by
    have hk' := mem_range.1 hk
    calc ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖
        ≤ ‖S ^ k‖ * ‖S - T‖ * ‖T ^ (n - 1 - k)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (c / n) ^ k * ‖S - T‖ * Real.exp (c / n) ^ (n - 1 - k) := by
          gcongr
          · exact norm_pow_le_of_le hS k
          · exact norm_pow_le_of_le hT _
      _ = Real.exp (c / n) ^ (n - 1) * ‖S - T‖ := by
          rw [mul_right_comm, ← pow_add]
          congr 3
          omega
      _ ≤ Real.exp (c / n) ^ n * ‖S - T‖ := by
          gcongr
          · exact Real.one_le_exp (by positivity)
          · omega
      _ = Real.exp c * ‖S - T‖ := by
          rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn'.ne']
  rw [← telescope]
  calc _ ≤ ∑ _k ∈ range n, Real.exp c * ‖S - T‖ := norm_sum_le_of_le _ term
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- `0 ≤ e^s - 1 - s ≤ s² e^s` for `s ≥ 0`. -/
theorem exp_rest {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp s - 1 - s ∧ Real.exp s - 1 - s ≤ s ^ 2 * Real.exp s := by
  refine ⟨by linarith [Real.add_one_le_exp s], ?_⟩
  have h : Real.exp s - 1 ≤ s * Real.exp s := by
    have h1 := Real.add_one_le_exp (-s)
    have h2 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos s]
  nlinarith [mul_le_mul_of_nonneg_left h hs]

/-- With `s = c/n`, `n ≥ 1`, the rest is at most `c²/n² e^c`. -/
theorem exp_rest_div {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (c / n) - 1 - c / n ≤ c ^ 2 / n ^ 2 * Real.exp c := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (exp_rest (s := c / n) (by positivity)).2.trans ?_
  rw [div_pow]
  gcongr
  exact div_le_self hc hn'

/-- Two maps with `‖S‖, ‖T‖ ≤ e^(c/n)` that differ by at most `m c²/n² e^c`: their `n`-th powers
differ by at most `m c² e^(2c)/n`. -/
theorem powers_close {S T : V →L[𝕜] V} {c m : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hS : ‖S‖ ≤ Real.exp (c / n)) (hT : ‖T‖ ≤ Real.exp (c / n))
    (h : ‖S - T‖ ≤ m * (c ^ 2 / n ^ 2 * Real.exp c)) :
    ‖S ^ n - T ^ n‖ ≤ m * c ^ 2 * Real.exp (2 * c) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc ‖S ^ n - T ^ n‖ ≤ n * Real.exp c * ‖S - T‖ := norm_pow_sub_pow_le hc hn hS hT
    _ ≤ n * Real.exp c * (m * (c ^ 2 / n ^ 2 * Real.exp c)) := by gcongr
    _ = _ := by rw [two_mul, Real.exp_add]; field_simp

/-- A distance of at most `K/n` goes to `0`. -/
theorem tendsto_of_le_div {F : ℕ → V →L[𝕜] V} {L : V →L[𝕜] V} {K : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ‖F n - L‖ ≤ K / n) : Filter.Tendsto F Filter.atTop (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat K)
  exact (Filter.eventually_ge_atTop 1).mono h

/-- `‖A/n‖ = ‖A‖/n`. -/
theorem norm_inv_smul (A : V →L[𝕜] V) (n : ℕ) : ‖((n : 𝕜)⁻¹) • A‖ = ‖A‖ / n := by
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]

variable [CompleteSpace V]

/-- The terms from the third on: `‖e^A - 1 - A‖ ≤ e^a - 1 - a` with `a = ‖A‖`. -/
theorem norm_exp_sub_le (A : V →L[𝕜] V) :
    ‖exp A - 1 - A‖ ≤ Real.exp ‖A‖ - 1 - ‖A‖ := by
  have h1 : HasSum (fun k => term A (k + 2)) (exp A - 1 - A) := by
    have := (hasSum_nat_add_iff' 2).2 (hasSum_exp A)
    simpa [sum_range_succ, term, sub_sub] using this
  have h2 : HasSum (fun k : ℕ => ‖A‖ ^ (k + 2) / (k + 2)!) (Real.exp ‖A‖ - 1 - ‖A‖) := by
    have := (hasSum_nat_add_iff' 2).2 (hasSum_real ‖A‖)
    simpa [sum_range_succ, sub_sub] using this
  exact h1.norm_le_of_bounded h2 fun k => norm_term_le A (k + 2)

/-- All terms of the product `e^A e^B` but `1 + A + B` together have at most the length
`e^s - 1 - s`, with `s = ‖A‖ + ‖B‖`. -/
theorem norm_exp_mul_exp_sub_le (A B : V →L[𝕜] V) :
    ‖exp A * exp B - (1 + (A + B))‖ ≤ Real.exp (‖A‖ + ‖B‖) - 1 - (‖A‖ + ‖B‖) := by
  have split : exp A * exp B - (1 + (A + B))
      = (exp A - 1 - A) * exp B + (1 + A) * (exp B - 1 - B) + A * B := by noncomm_ring
  have h1 : ‖(1 : V →L[𝕜] V) + A‖ ≤ 1 + ‖A‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_one_le)
  have ha := norm_exp_sub_le A
  have hb := norm_exp_sub_le B
  have ha0 := (norm_nonneg _).trans ha
  rw [split]
  calc _ ≤ ‖exp A - 1 - A‖ * ‖exp B‖ + ‖1 + A‖ * ‖exp B - 1 - B‖ + ‖A‖ * ‖B‖ :=
        (norm_add₃_le).trans (by gcongr <;> exact norm_mul_le _ _)
    _ ≤ (Real.exp ‖A‖ - 1 - ‖A‖) * Real.exp ‖B‖ + (1 + ‖A‖) * (Real.exp ‖B‖ - 1 - ‖B‖)
        + ‖A‖ * ‖B‖ := by
        gcongr
        exact norm_exp_le B
    _ = _ := by rw [Real.exp_add]; ring

/-- `e^(kA) = (e^A)^k`, since `A` commutes with itself. -/
theorem exp_natCast_smul (A : V →L[𝕜] V) (k : ℕ) : exp ((k : 𝕜) • A) = exp A ^ k := by
  induction k with
  | zero => simp [exp_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_smul, one_smul, exp_add, ih, pow_succ]
    rw [smul_mul_assoc, mul_smul_comm]

/-- `(e^(A/n))ⁿ = e^A` for `n ≥ 1`. -/
theorem exp_div_pow (A : V →L[𝕜] V) {n : ℕ} (hn : 1 ≤ n) :
    exp (((n : 𝕜)⁻¹) • A) ^ n = exp A := by
  have h : (n : 𝕜) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← exp_natCast_smul, smul_inv_smul₀ h]

end Arche.Developments.Carousel.Basic
