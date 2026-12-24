import Mathlib
import Arche.Lessons.AnalyticPrimes.BlockSums
import Arche.Lessons.AnalyticPrimes.NaturalDensity

namespace Arche.Lessons.AnalyticPrimes.BlockCounts
open Real Chebyshev Finset Filter Topology
open NaturalDensity (primes total part)
open BlockSums (count)
noncomputable section

/-- The primes with `4^k ≤ p < 2·4^k` for some `k`. -/
def selected (p : ℕ) := p.Prime ∧ ∃ k : ℕ, 4^k ≤ p ∧ p < 2*4^k

open scoped Classical in
/-- nt.analytic.false-density.witness, unchanged count across the gap and scaling of the model integrals. -/
theorem blocks (k : ℕ) (s : ℝ) :
    (range (4^(k+1))).filter selected = (range (2*4^k)).filter selected ∧
    (∫ t in (2:ℝ)*4^k..4^(k+1), t ^ (-s)) =
      (2:ℝ)^(1-s) * ∫ t in (4:ℝ)^k..2*4^k, t ^ (-s) := by
  constructor
  · ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hp,h⟩
      obtain ⟨j,hj,hp'⟩ := h.2
      have hj' : j ≤ k := by
        by_contra! hlt
        exact hp.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 4) hlt).trans hj)
      exact ⟨hp'.trans_le (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide) hj')),h⟩
    · rintro ⟨hp,h⟩
      rw [pow_succ]
      exact ⟨by omega,h⟩
  · have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (4:ℝ)^k) (b := 2*4^k) (f := fun t => 2*t) (f' := fun _ => 2)
      (g := fun t => t ^ (-s)) (by fun_prop)
      (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2:ℝ))
      (fun _ _ => by norm_num)
    rw [show (4:ℝ)^(k+1) = 2*(2*4^k) by ring, ← intervalIntegral.integral_const_mul,
      ← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith [show (0:ℝ) < 4^k by positivity])] at ht
    have ht' : 0 ≤ t := le_trans (by positivity) ht.1
    simp only [Function.comp_apply, mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht',
      sub_eq_add_neg, rpow_add (by norm_num : (0:ℝ) < 2), rpow_one]
    ring

/-- The set `A` of the witness. -/
def A : Set ℕ := {p | selected p}

/-- The set `B` of the other primes. -/
def B : Set ℕ := {p | p.Prime ∧ ¬ selected p}

lemma composite {k : ℕ} (hk : 1 ≤ k) : ¬ (4^k).Prime ∧ ¬ (2*4^k).Prime := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h : 1 ≤ 4^j := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · rw [show 4^(j+1) = 2*(2*4^j) by ring]
    exact Nat.not_prime_mul (by norm_num) (by omega)
  · exact Nat.not_prime_mul (by norm_num) (by rw [pow_succ]; omega)

lemma gap {k n : ℕ} (h : n ∈ Ico (2*4^k) (4^(k+1))) : ¬ selected n := fun hs => by
  classical
  have m := (blocks k 0).1.subset (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp h).2, hs⟩)
  exact (mem_Ico.mp h).1.not_gt (mem_range.mp (mem_filter.mp m).1)

lemma within {k n : ℕ} (h : n ∈ Ico (4^k) (2*4^k)) : selected n ↔ n.Prime :=
  ⟨fun h => h.1, fun hp => ⟨hp, k, mem_Ico.mp h⟩⟩

/-! ### Counting -/

/-- The number of primes in `[4^k, 2·4^k)`. -/
def size (k : ℕ) : ℕ := #{p ∈ Ico (4^k) (2*4^k) | p.Prime}

private lemma atOrBelow {n : ℕ} (hn : ¬ n.Prime) : count n = #{p ∈ range n | p.Prime} := by
  rw [count, Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_range, range_add_one, filter_insert, ite_eq_right hn]

private lemma size_zero : size 0 = 0 := by decide

private lemma size_eq {k : ℕ} (hk : 1 ≤ k) : (size k : ℝ) = count (2*4^k) - count (4^k) := by
  have a := atOrBelow (composite hk).1
  have b := atOrBelow (composite hk).2
  push_cast at a b
  rw [a, b, size, card_filter, card_filter, card_filter,
    ← sum_range_add_sum_Ico _ (by omega : 4^k ≤ 2*4^k)]
  push_cast
  ring

/-- `4^k` tends to infinity. -/
lemma grows : Tendsto (fun k : ℕ => (4:ℝ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The number of primes in `[N, 2N)`, for `N = 4^k`, is `N / ln N` up to a factor tending to 1. -/
theorem blockCount : Tendsto (fun k : ℕ => size k * log (4^k) / 4^k) atTop (𝓝 1) := by
  have h := ((BlockSums.scaled two_pos).comp grows).sub ((BlockSums.scaled one_pos).comp grows)
  rw [show (2:ℝ) - 1 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  rw [size_eq hk, one_mul]
  ring

/-- The blocks up to the `k`-th add up as the geometric series `1 + 1/4 + 1/16 + ⋯ = 4/3`. -/
theorem geometric :
    Tendsto (fun k : ℕ => (∑ j ∈ range (k+1), (size j : ℝ)) * log (4^k) / 4^k) atTop
      (𝓝 (4/3)) := by
  let u : ℕ → ℝ := fun k => size k * log (4^k) / 4^k
  have u0 (k : ℕ) : 0 ≤ u k := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (one_le_pow₀ (by norm_num)))) (by positivity)
  obtain ⟨M, hM⟩ := blockCount.bddAbove_range
  have uM (k : ℕ) : u k ≤ M := hM ⟨k, rfl⟩
  let f : ℕ → ℕ → ℝ := fun k i => if i ≤ k then size (k-i) * log (4^k) / 4^k else 0
  have form (j i : ℕ) (hj : 1 ≤ j) : f (j+i) i = u j * (1 + i/j) * (1/4)^i := by
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    simp only [f, u, Nat.le_add_left, ite_true, Nat.add_sub_cancel, log_pow, Nat.cast_add,
      pow_add, one_div, inv_pow]
    field_simp
  have point (i : ℕ) : Tendsto (fun k => f k i) atTop (𝓝 ((1/4)^i)) := by
    rw [← tendsto_add_atTop_iff_nat i]
    have h := (blockCount.mul ((tendsto_const_div_atTop_nhds_zero_nat (i:ℝ)).const_add 1)).mul_const
      ((1/4:ℝ)^i)
    simp only [add_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj using (form j i hj).symm
  have bound (k i : ℕ) : ‖f k i‖ ≤ M * ((i:ℝ)^1 * (1/4)^i + (1/4)^i) := by
    have M0 : 0 ≤ M := (u0 0).trans (uM 0)
    have R : 0 ≤ M * ((i:ℝ)^1 * (1/4)^i + (1/4)^i) := by positivity
    rcases lt_or_ge k i with h | h
    · simpa [f, h.not_ge] using R
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [f, size_zero] using R
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [form j i hj, norm_eq_abs, abs_of_nonneg (by have := u0 j; positivity)]
    have q : (i:ℝ)/j ≤ i := div_le_self (Nat.cast_nonneg _) hj'
    calc _ ≤ M * (1 + i) * (1/4)^i := by gcongr; exact uM j
      _ = _ := by ring
  have sm : Summable fun i : ℕ => M * ((i:ℝ)^1 * (1/4)^i + (1/4)^i) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left M
  have h := tendsto_tsum_of_dominated_convergence sm point (Eventually.of_forall bound)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show (1 - 1/4 : ℝ)⁻¹ = 4/3 by norm_num] at h
  refine h.congr fun k => ?_
  rw [tsum_eq_sum (s := range (k+1)) fun i hi => ite_eq_right fun h =>
    hi (mem_range.mpr (Nat.lt_succ_of_le h)), ← sum_range_reflect (fun j => (size j : ℝ)),
    sum_mul, sum_div]
  refine sum_congr rfl fun i hi => ?_
  simp only [Nat.le_of_lt_succ (mem_range.mp hi), ite_true, Nat.add_sub_cancel]

open scoped Classical in
private lemma upToBlock (k : ℕ) : #{p ∈ range (2*4^k) | selected p} = ∑ j ∈ range (k+1), size j := by
  have step (k : ℕ) : #{p ∈ range (2*4^k) | selected p} = #{p ∈ range (4^k) | selected p} + size k := by
    rw [card_filter, card_filter, size, ← sum_range_add_sum_Ico _ (by omega : 4^k ≤ 2*4^k),
      ← card_filter, ← card_filter]
    congr 2
    exact filter_congr fun n hn => within hn
  induction k with
  | zero =>
    have : #{p ∈ range (4^0) | selected p} = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n hn hs => ?_)
      have : n < 1 := by simpa using hn
      exact absurd hs.1.two_le (by omega)
    rw [step, this, sum_range_one, zero_add]
  | succ k ih => rw [step, (blocks k 0).1, ih, sum_range_succ _ (k+1)]

open scoped Classical in
private lemma part_eq {n : ℕ} (hn : ¬ selected n) :
    part A n = #{p ∈ range n | selected p} / count n := by
  rw [part, count, Nat.floor_natCast]
  congr 3
  ext p
  simp only [mem_filter, Nat.mem_primesLE, mem_range]
  exact ⟨fun h => ⟨h.1.1.lt_of_ne fun e => hn (e ▸ h.2), h.2⟩, fun h => ⟨⟨h.1.le, h.2.1⟩, h.2⟩⟩

private lemma quotient {d : ℝ} (hd : 0 < d) :
    Tendsto (fun k : ℕ => (∑ j ∈ range (k+1), (size j : ℝ)) / count (d*4^k)) atTop
      (𝓝 (4/3/d)) := by
  refine (geometric.div ((BlockSums.scaled hd).comp grows) hd.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have L : 0 < log ((4:ℝ)^k) := log_pos (one_lt_pow₀ (by norm_num) (by omega))
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_right _ _ L.ne']

/-- Along `2·4^k` the part of `A` tends to `2/3`. -/
theorem twoThirds : Tendsto (fun k : ℕ => part A (2*4^k)) atTop (𝓝 (2/3)) := by
  have h := quotient two_pos
  rw [show (4/3/2 : ℝ) = 2/3 by norm_num] at h
  refine h.congr fun k => ?_
  have e := part_eq (gap (mem_Ico.mpr ⟨le_rfl, by
    rw [pow_succ]
    have : 0 < 4^k := by positivity
    omega⟩ : 2*4^k ∈ Ico (2*4^k) (4^(k+1))))
  rw [upToBlock] at e
  push_cast at e
  exact e.symm

/-- Along `4^(k+1)` the part of `A` tends to `1/3`. -/
theorem oneThird : Tendsto (fun k : ℕ => part A (4^(k+1))) atTop (𝓝 (1/3)) := by
  have h := quotient (by norm_num : (0:ℝ) < 4)
  rw [show (4/3/4 : ℝ) = 1/3 by norm_num] at h
  refine h.congr fun k => ?_
  have e := part_eq (fun hs : selected (4^(k+1)) => (composite k.succ_pos).1 hs.1)
  rw [(blocks k 0).1, upToBlock] at e
  push_cast at e
  rw [e, pow_succ']

/-- The part of the primes up to `x` that lies in `A` has no limit. -/
theorem noLimit : ¬ ∃ d : ℝ, Tendsto (part A) atTop (𝓝 d) := by
  rintro ⟨d, h⟩
  have a := tendsto_nhds_unique twoThirds (h.comp (grows.const_mul_atTop two_pos))
  have b := tendsto_nhds_unique oneThird (h.comp (grows.comp (tendsto_add_atTop_nat 1)))
  norm_num [← a] at b

end
end Arche.Lessons.AnalyticPrimes.BlockCounts
