import Mathlib
import Arche.Lessons.AnalyticPrimes.BlockCounts

namespace Arche.Lessons.AnalyticPrimes.FalseDensity
open Real Chebyshev Finset Filter Topology
open NaturalDensity (primes total part)
open BlockSums (block model)
open BlockCounts
noncomputable section

private lemma block_eq {N : ℕ} (h1 : ¬ N.Prime) (h2 : ¬ (2*N).Prime) (s : ℝ) :
    block N s = ∑ n ∈ Ico N (2*N), primes.indicator (fun n : ℕ => (n:ℝ)^(-s)) n := by
  have e : block N s = ∑ n ∈ Ioc N (2*N), primes.indicator (fun n : ℕ => (n:ℝ)^(-s)) n := by
    rw [block, Nat.floor_natCast, show (2*(N:ℝ)) = ((2*N : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime <;> simp [Set.indicator, primes, hn]
  have a := sum_Ico_add_eq_sum_Icc (f := primes.indicator (fun n : ℕ => (n:ℝ)^(-s)))
    (by omega : N ≤ 2*N)
  have b := sum_Ioc_add_eq_sum_Icc (f := primes.indicator (fun n : ℕ => (n:ℝ)^(-s)))
    (by omega : N ≤ 2*N)
  rw [Set.indicator_of_notMem (show 2*N ∉ primes from h2), add_zero] at a
  rw [Set.indicator_of_notMem (show N ∉ primes from h1), add_zero] at b
  rw [e, a, b]

/-- `B_k(s) = 2^(1-s) A_k(s) (1 + η_k(s))`, with `η_k → 0` uniformly for `1 < s ≤ 2`. -/
theorem neighbours {e : ℝ} (he : 0 < e) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ∀ s : ℝ, 1 < s → s ≤ 2 →
      |block (2*4^k) s - 2^(1-s) * block (4^k) s| ≤ e * block (4^k) s := by
  let η := min (e/6) (1/2)
  have η0 : 0 < η := lt_min (by positivity) (by norm_num)
  have ηe : η ≤ e/6 := min_le_left _ _
  have ηh : η ≤ 1/2 := min_le_right _ _
  have U := BlockSums.uniform η0
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((grows.eventually U).and (((grows.const_mul_atTop two_pos).eventually U).and
      ((tendsto_log_atTop.comp grows).eventually_ge_atTop (log 2 / η))))
  refine ⟨max K 1, le_max_right _ _, fun k hk s hs hs2 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK k ((le_max_left _ _).trans hk)
  replace h1 := h1 s hs hs2
  replace h2 := h2 s hs hs2
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have scaling : model (2*4^k) s = 2^(1-s) * model (4^k) s := by
    rw [model, model, ← (blocks k s).2]
    congr 1
    ring
  have L : 0 < log ((4:ℝ)^k) := log_pos (one_lt_pow₀ (by norm_num) (by omega))
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have L2 : log (2*(4:ℝ)^k) = log 2 + log (4^k) := log_mul two_ne_zero (by positivity)
  have m0 : 0 ≤ model (4^k) s := intervalIntegral.integral_nonneg
    (by linarith [show (0:ℝ) < 4^k by positivity]) fun t ht =>
      rpow_nonneg (le_trans (by positivity) ht.1) _
  have q0 : (0:ℝ) < 2^(1-s) := by positivity
  have q1 : (2:ℝ)^(1-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set q := (2:ℝ)^(1-s)
  set M := model (4^k) s / log (4^k) with hM
  have M0 : 0 ≤ M := div_nonneg m0 L.le
  have hr : model (2*4^k) s / log (2*4^k) = q * M * (1 - log 2 / (log 2 + log (4^k))) := by
    rw [scaling, L2, hM]
    field_simp
    ring
  have r0 : 0 ≤ log 2 / (log 2 + log ((4:ℝ)^k)) := by positivity
  have r1 : log 2 / (log 2 + log ((4:ℝ)^k)) ≤ η := by
    simp only [Function.comp_apply] at h3
    rw [div_le_iff₀ η0] at h3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set r := log 2 / (log 2 + log ((4:ℝ)^k))
  rw [hr] at h2
  have qM : q * M ≤ M := mul_le_of_le_one_left M0 q1
  have qM0 : 0 ≤ q * M := by positivity
  have b1 : q * M * (1 - r) ≤ M := (mul_le_of_le_one_right qM0 (by linarith)).trans qM
  have b2 : q * M * r ≤ η * M := by
    calc q * M * r ≤ M * η := mul_le_mul qM r1 r0 M0
      _ = _ := mul_comm _ _
  have b3 : 0 ≤ q * M * r := by positivity
  have b4 : η * (q * M * (1 - r)) ≤ η * M := mul_le_mul_of_nonneg_left b1 η0.le
  rw [abs_le] at h1 h2
  have c1 : q * (block (4^k) s - M) ≤ η * M :=
    (mul_le_mul_of_nonneg_left h1.2 q0.le).trans (mul_le_of_le_one_left (by positivity) q1)
  have c2 : -(η * M) ≤ q * (block (4^k) s - M) := by
    have a := mul_le_mul_of_nonneg_left h1.1 q0.le
    have b : q * (η * M) ≤ η * M := mul_le_of_le_one_left (by positivity) q1
    linarith
  have half : M ≤ 2 * block (4^k) s := by
    have := mul_le_mul_of_nonneg_right ηh M0
    linarith [h1.1]
  have fin : 3 * (η * M) ≤ e * block (4^k) s := by
    have a := mul_le_mul_of_nonneg_right ηe M0
    have b := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ e/2)
    linarith
  rw [abs_le]
  constructor <;> nlinarith [h2.1, h2.2]

private lemma B_primes : B ⊆ primes := fun _ h => h.1

/-- Finitely many blocks do not matter: summation over all blocks. -/
theorem compare {e : ℝ} (he : 0 < e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
    |total B s - 2^(1-s) * total A s| ≤ e * total A s + C := by
  obtain ⟨K, hK1, hK⟩ := neighbours he
  refine ⟨4^K, by positivity, fun s hs hs2 => ?_⟩
  let w : ℕ → ℝ := fun n => (n:ℝ)^(-s)
  have q0 : (0:ℝ) < 2^(1-s) := by positivity
  have q1 : (2:ℝ)^(1-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  let F : Set ℕ → ℕ → ℝ := fun S n => ∑ i ∈ range (4^n), S.indicator w i
  have split (S : Set ℕ) (k : ℕ) : F S (k+1) = F S k +
      ∑ i ∈ Ico (4^k) (2*4^k), S.indicator w i + ∑ i ∈ Ico (2*4^k) (4^(k+1)), S.indicator w i := by
    simp only [F]
    rw [sum_range_add_sum_Ico _ (by omega : 4^k ≤ 2*4^k),
      sum_range_add_sum_Ico _ (by rw [pow_succ]; omega)]
  have stepA (k : ℕ) (hk : 1 ≤ k) : F A (k+1) = F A k + block (4^k) s := by
    have c := composite hk
    have b := block_eq c.1 c.2 s
    push_cast at b
    rw [split, b, sum_eq_zero (s := Ico (2*4^k) (4^(k+1))) fun i hi =>
      Set.indicator_of_notMem (show i ∉ A from gap hi) _, add_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    by_cases hp : i.Prime
    · rw [Set.indicator_of_mem (show i ∈ A from (within hi).mpr hp),
        Set.indicator_of_mem (show i ∈ primes from hp)]
    · rw [Set.indicator_of_notMem (show i ∉ A from fun h => hp h.1),
        Set.indicator_of_notMem (show i ∉ primes from hp)]
  have stepB (k : ℕ) (hk : 1 ≤ k) : F B (k+1) = F B k + block (2*4^k) s := by
    have c := composite hk
    have b := block_eq c.2 (show ¬ (2*(2*4^k)).Prime from Nat.not_prime_mul (by norm_num)
      (by omega)) s
    push_cast at b
    rw [split, b, sum_eq_zero (s := Ico (4^k) (2*4^k)) fun i hi =>
      Set.indicator_of_notMem (show i ∉ B from fun h => h.2 ((within hi).mpr h.1)) _, add_zero,
      show 2*(2*4^k) = 4^(k+1) by ring]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    by_cases hp : i.Prime
    · rw [Set.indicator_of_mem (show i ∈ B from ⟨hp, gap hi⟩),
        Set.indicator_of_mem (show i ∈ primes from hp)]
    · rw [Set.indicator_of_notMem (show i ∉ B from fun h => hp h.1),
        Set.indicator_of_notMem (show i ∉ primes from hp)]
  have start (S : Set ℕ) (hS : S ⊆ primes) : 0 ≤ F S K ∧ F S K ≤ 4^K := by
    constructor
    · exact sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    · calc F S K ≤ ∑ _i ∈ range (4^K), (1:ℝ) := sum_le_sum fun i _ => by
            by_cases hi : i ∈ S
            · rw [Set.indicator_of_mem hi]
              exact rpow_le_one_of_one_le_of_nonpos
                (by exact_mod_cast (hS hi : i.Prime).one_lt.le) (by linarith)
            · rw [Set.indicator_of_notMem hi]; norm_num
        _ = _ := by simp
  have finite (n : ℕ) (hn : K ≤ n) : |F B n - 2^(1-s) * F A n| ≤ e * F A n + 4^K := by
    induction n, hn using Nat.le_induction with
    | base =>
      have a := start A fun _ h => h.1
      have b := start B B_primes
      have c := mul_nonneg q0.le a.1
      have d := mul_le_mul_of_nonneg_right q1 a.1
      have f := mul_nonneg he.le a.1
      rw [abs_le]
      constructor <;> linarith [a.2, b.1, b.2]
    | succ n hn ih =>
      rw [stepA n (hK1.trans hn), stepB n (hK1.trans hn)]
      have h := hK n hn s hs hs2
      rw [abs_le] at *
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]
  have lim (S : Set ℕ) : Tendsto (F S) atTop (𝓝 (total S s)) :=
    (NaturalDensity.summable S hs).hasSum.tendsto_sum_nat.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact le_of_tendsto_of_tendsto ((lim B).sub ((lim A).const_mul _)).abs
    (((lim A).const_mul e).add_const _) (eventually_atTop.mpr ⟨K, finite⟩)

private lemma both {s : ℝ} (hs : 1 < s) : total primes s = total A s + total B s := by
  rw [total, total, total, ← (NaturalDensity.summable A hs).tsum_add (NaturalDensity.summable B hs)]
  refine tsum_congr fun n => ?_
  by_cases hp : n.Prime <;> by_cases hn : selected n
  · simp [Set.indicator, primes, A, B, hp, hn]
  · simp [Set.indicator, primes, A, B, hp, hn]
  · exact absurd hn.1 hp
  · simp [Set.indicator, primes, A, B, hp, hn]

private lemma window : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ s ≤ 2 := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1:ℝ) < 2)] with s hs using hs

/-- The sum over `A` tends to infinity. -/
theorem unbounded : Tendsto (total A) (𝓝[>] 1) atTop := by
  obtain ⟨C, _, hC⟩ := compare one_pos
  have low := (NaturalDensity.scale.atTop_add (tendsto_const_nhds (x := -2 - C))).atTop_div_const
    (by norm_num : (0:ℝ) < 3)
  refine tendsto_atTop_mono' _ ?_ low
  filter_upwards [NaturalDensity.allPrimes, window] with s h ⟨hs, hs2⟩
  have c := (abs_le.mp (hC s hs hs2)).2
  have q1 : (2:ℝ)^(1-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have a0 : 0 ≤ total A s := tsum_nonneg fun i => Set.indicator_nonneg (fun _ _ => by positivity) _
  have d := mul_le_mul_of_nonneg_right q1 a0
  rw [both hs] at h
  linarith [(abs_le.mp h).1]

/-- The quotient of the sums over `B` and `A` tends to one. -/
theorem balanced : Tendsto (fun s => total B s / total A s) (𝓝[>] 1) (𝓝 1) := by
  have q : Tendsto (fun s : ℝ => (2:ℝ)^(1-s)) (𝓝[>] 1) (𝓝 1) := by
    have c : Continuous fun s : ℝ => (2:ℝ)^(1-s) :=
      continuous_const.rpow (continuous_const.sub continuous_id) fun _ => Or.inl two_ne_zero
    have := c.tendsto 1
    simp only [sub_self, rpow_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have d : Tendsto (fun s => total B s / total A s - 2^(1-s)) (𝓝[>] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨C, _, hC⟩ := compare (by positivity : 0 < e/2)
    filter_upwards [window, unbounded.eventually_gt_atTop 0,
      (unbounded.const_div_atTop C).eventually_lt_const (by positivity : 0 < e/2)]
      with s ⟨hs, hs2⟩ a0 small
    have e1 : total B s / total A s - 2^(1-s) =
        (total B s - 2^(1-s) * total A s) / total A s := by field_simp
    rw [dist_zero_right, e1, norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos a0]
    calc _ ≤ (e/2 * total A s + C) / total A s := by gcongr; exact hC s hs hs2
      _ = e/2 + C / total A s := by field_simp
      _ < e := by linarith
  have k := d.add q
  rw [zero_add] at k
  exact k.congr fun s => by ring

/-- The quotient of Dirichlet's sums for `A` tends to `1/2`. -/
theorem half : Tendsto (fun s => total A s / log (1/(s-1))) (𝓝[>] 1) (𝓝 (1/2)) := by
  have h := NaturalDensity.normalised.div (balanced.const_add 1) (by norm_num)
  rw [show (1:ℝ) + 1 = 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [window, unbounded.eventually_gt_atTop 0] with s ⟨hs, _⟩ a0
  have b0 : 0 ≤ total B s := tsum_nonneg fun i => Set.indicator_nonneg (fun _ _ => by positivity) _
  simp only [Pi.div_apply]
  rw [both hs]
  have : total A s + total B s ≠ 0 := by positivity
  field_simp

/-- nt.analytic.false-density.witness. For the primes `A` in the blocks `[4^k, 2·4^k)` the quotient
of Dirichlet's sums tends to `1/2`; the part of the primes `p ≤ x` in `A` tends to `2/3` along
`2·4^k` and to `1/3` along `4^(k+1)`, so it has no limit. This refutes nt.analytic.false-density.
The last clause is "What is true": a limit of the parts is a limit of the quotients. -/
theorem witness :
    A ⊆ primes ∧
    Tendsto (fun s => total A s / log (1/(s-1))) (𝓝[>] 1) (𝓝 (1/2)) ∧
    Tendsto (fun k : ℕ => part A (2*4^k)) atTop (𝓝 (2/3)) ∧
    Tendsto (fun k : ℕ => part A (4^(k+1))) atTop (𝓝 (1/3)) ∧
    (¬ ∃ d : ℝ, Tendsto (part A) atTop (𝓝 d)) ∧
    (¬ ∀ S ⊆ primes, ∀ d : ℝ, Tendsto (fun s => total S s / log (1/(s-1))) (𝓝[>] 1) (𝓝 d) →
      Tendsto (part S) atTop (𝓝 d)) ∧
    ∀ S ⊆ primes, ∀ d : ℝ, Tendsto (part S) atTop (𝓝 d) →
      Tendsto (fun s => total S s / log (1/(s-1))) (𝓝[>] 1) (𝓝 d) :=
  have sub : A ⊆ primes := fun _ h => h.1
  ⟨sub, half, twoThirds, oneThird, noLimit, fun claim => noLimit ⟨_, claim A sub _ half⟩,
    fun _ hS _ h => NaturalDensity.dirichletOfNatural hS h⟩

end
end Arche.Lessons.AnalyticPrimes.FalseDensity
