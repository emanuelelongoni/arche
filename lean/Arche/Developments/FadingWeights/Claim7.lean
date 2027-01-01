import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim7

open Filter Finset Topology

/-!
Certificate for the claim `m7` of `dev.ana.series.abel.fading-weights`, stated in the section
"The way back". The theorem gives the estimates of the text one by one, and Tauber's theorem is
derived from them.
-/

/-- The partial sum `a 0 + ... + a N`. -/
def partialSum (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ n ∈ range (N + 1), a n

/-- The value of the power series at `x`, if it has one. It is used here for `0 ≤ x < 1` and `n a_n → 0`,
and there the series converges absolutely. -/
noncomputable def f (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑' n, a n * (x : ℂ) ^ n

/-- The place `1 - 1/N`, for `N ≥ 1`. -/
noncomputable def place (N : ℕ) : ℝ := 1 - 1 / N

/-- The sum of `|a n| (1 - x^n)` for `n = 1, ..., N`. -/
noncomputable def head (a : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Icc 1 N, ‖a n‖ * (1 - x ^ n)

/-- The sum of `|a n| x^n` for all `n > N`, if it is finite. -/
noncomputable def tail (a : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℝ := ∑' i, ‖a (i + (N + 1))‖ * x ^ (i + (N + 1))

lemma place_mem {N : ℕ} (hN : 1 ≤ N) : 0 ≤ place N ∧ place N < 1 := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨sub_nonneg.2 (div_le_self zero_le_one h), sub_lt_self _ (by positivity)⟩

/-- The numbers `1, ..., N` are `i + 1` for `i < N`. -/
lemma shift (g : ℕ → ℝ) (N : ℕ) : ∑ i ∈ range N, g (i + 1) = ∑ n ∈ Icc 1 N, g n := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

/-- If `n a_n` goes to 0, the power series converges absolutely for `0 ≤ x < 1`. -/
lemma absolute {a : ℕ → ℂ} (small : Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0)) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < 1) : Summable (fun n => ‖a n‖ * x ^ n) := by
  obtain ⟨C, hC⟩ := small.norm.bddAbove_range
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0 h1)).mul_left C)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
  have h : ‖((n + 1 : ℕ) : ℂ) * a (n + 1)‖ ≤ C := hC ⟨n + 1, rfl⟩
  rw [norm_mul, Complex.norm_natCast] at h
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h
  exact_mod_cast Nat.le_add_left 1 n

/-- The comparison of a partial sum with the power series. -/
lemma compare {a : ℕ → ℂ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1)
    (sm : Summable (fun n => ‖a n‖ * x ^ n)) (N : ℕ) :
    ‖partialSum a N - f a x‖ ≤ head a N x + tail a N x := by
  have e (n : ℕ) : ‖a n * (x : ℂ) ^ n‖ = ‖a n‖ * x ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
  have sm' : Summable (fun n => ‖a n * (x : ℂ) ^ n‖) := by simpa only [e] using sm
  rw [f, ← sm'.of_norm.sum_add_tsum_nat_add (N + 1), ← sub_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [partialSum, ← sum_sub_distrib, sum_range_succ' (fun n => a n - a n * (x : ℂ) ^ n), pow_zero, mul_one, sub_self, add_zero]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [head, shift (fun n => ‖a n - a n * (x : ℂ) ^ n‖) N]
    refine sum_congr rfl (fun n _ => ?_)
    rw [← mul_one_sub, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1.le))]
  · refine (norm_tsum_le_tsum_norm (f := fun i => a (i + (N + 1)) * (x : ℂ) ^ (i + (N + 1)))
      ((summable_nat_add_iff (N + 1)).2 sm')).trans (le_of_eq ?_)
    exact tsum_congr (fun i => e _)

/-- The inequality of Bernoulli. -/
lemma bernoulli {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : 1 - place N ^ n ≤ n / N := by
  have h := one_add_mul_le_pow (a := place N - 1) (by linarith [(place_mem hN).1]) n
  rw [add_sub_cancel] at h
  have e : (n : ℝ) * (place N - 1) = -(n / N) := by unfold place; ring
  linarith

lemma headBound (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    head a N (place N) ≤ 1 / N * ∑ n ∈ Icc 1 N, (n : ℝ) * ‖a n‖ := by
  rw [head, mul_sum]
  refine sum_le_sum (fun n _ => ?_)
  refine (mul_le_mul_of_nonneg_left (bernoulli hN n) (norm_nonneg _)).trans (le_of_eq ?_)
  ring

lemma tailBound (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (h : ∀ n > N, (n : ℝ) * ‖a n‖ < ε) : tail a N (place N) ≤ ε := by
  obtain ⟨h0, h1⟩ := place_mem hN
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have he : 0 < ε := lt_of_le_of_lt (by positivity) (h (N + 1) (Nat.lt_succ_self N))
  have g := (hasSum_geometric_of_lt_one h0 h1).mul_left (ε / N)
  have v : ε / N * (1 - place N)⁻¹ = ε := by
    unfold place
    field_simp
    ring
  rw [v] at g
  have maj (i : ℕ) : ‖a (i + (N + 1))‖ * place N ^ (i + (N + 1)) ≤ ε / N * place N ^ i := by
    refine mul_le_mul ?_ (pow_le_pow_of_le_one h0 h1.le (Nat.le_add_right _ _))
      (pow_nonneg h0 _) (by positivity)
    rw [le_div_iff₀ p, mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (h (i + (N + 1)) (by omega)).le
    exact_mod_cast (by omega : N ≤ i + (N + 1))
  have sm := Summable.of_nonneg_of_le (fun i => by positivity) maj g.summable
  exact (sm.tsum_le_tsum maj g.summable).trans g.tsum_eq.le

/-- The difference of `s_N` and `f(1 - 1/N)` goes to 0. -/
lemma difference {a : ℕ → ℂ} (small : Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0)) :
    Tendsto (fun N => partialSum a N - f a (place N)) atTop (𝓝 0) := by
  have u : Tendsto (fun n : ℕ => (n : ℝ) * ‖a n‖) atTop (𝓝 0) := by
    simpa [norm_mul] using small.norm
  have mean : Tendsto (fun N : ℕ => 1 / (N : ℝ) * ∑ n ∈ Icc 1 N, (n : ℝ) * ‖a n‖) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 u).cesaro.congr (fun N => ?_)
    rw [one_div, shift (fun n : ℕ => (n : ℝ) * ‖a n‖) N]
  refine Metric.tendsto_nhds.2 (fun ε he => ?_)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (u.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1,
    mean.eventually (gt_mem_nhds (half_pos he))] with N h1 h2 h3
  obtain ⟨p, q⟩ := place_mem h2
  rw [dist_zero_right]
  have A := compare p q (absolute small p q) N
  have B := headBound a h2
  have C := tailBound a h2 (fun n hn => hM n (by omega))
  linarith

/-- The claim `m7`. -/
theorem certificate :
    -- the place `x = 1 - 1/N` lies between 0 and 1
    (∀ N : ℕ, 1 ≤ N → 0 ≤ place N ∧ place N < 1) ∧
    -- the comparison; all sums in it converge absolutely if `n a_n` goes to 0
    (∀ a : ℕ → ℂ, Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0) → ∀ N : ℕ, 1 ≤ N →
      Summable (fun n => ‖a n * (place N : ℂ) ^ n‖) ∧
      Summable (fun i => ‖a (i + (N + 1))‖ * place N ^ (i + (N + 1))) ∧
      ‖partialSum a N - f a (place N)‖ ≤ head a N (place N) + tail a N (place N)) ∧
    -- `1 - x^n ≤ n/N`
    (∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 1 - place N ^ n ≤ n / N) ∧
    -- the first sum is at most the average of the `n |a n|`
    (∀ (a : ℕ → ℂ) (N : ℕ), 1 ≤ N →
      head a N (place N) ≤ 1 / N * ∑ n ∈ Icc 1 N, (n : ℝ) * ‖a n‖) ∧
    -- the second is at most `ε`
    (∀ (a : ℕ → ℂ) (N : ℕ) (ε : ℝ), 1 ≤ N → (∀ n > N, (n : ℝ) * ‖a n‖ < ε) →
      tail a N (place N) ≤ ε) ∧
    -- so `s_N - f(1 - 1/N)` goes to 0
    (∀ a : ℕ → ℂ, Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0) →
      Tendsto (fun N => partialSum a N - f a (place N)) atTop (𝓝 0)) ∧
    -- Tauber's theorem
    (∀ (a : ℕ → ℂ) (s : ℂ), Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0) →
      Tendsto (f a) (𝓝[<] 1) (𝓝 s) → Tendsto (partialSum a) atTop (𝓝 s)) := by
  refine ⟨fun N => place_mem, fun a small N hN => ?_, fun N => bernoulli, fun a N => headBound a,
    fun a N ε hN => tailBound a hN, fun a => difference, fun a s small lim => ?_⟩
  · obtain ⟨p, q⟩ := place_mem hN
    have sm := absolute small p q
    refine ⟨?_, (summable_nat_add_iff (N + 1)).2 sm, compare p q sm N⟩
    refine sm.congr (fun n => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg p]
  · have t : Tendsto place atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
        rw [sub_zero] at h
        exact h
      · filter_upwards [eventually_ge_atTop 1] with N hN using (place_mem hN).2
    have h := (difference small).add (lim.comp t)
    rw [zero_add] at h
    exact h.congr (fun N => by rw [Function.comp_apply, sub_add_cancel])

end Arche.Developments.FadingWeights.Claim7
