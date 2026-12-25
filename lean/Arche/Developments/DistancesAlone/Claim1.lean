import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.near.limits.distances-alone`, stated in
the opening and in the note on powers of 1/2.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- One halving. It is only used on even numbers, where nothing is rounded. -/
def half (n : ℤ) : ℤ := n / 2

/-- `n` can be halved exactly `v` times before it becomes odd: the first `v` numbers in the row
`n, n/2, n/4, …` are even, and the next one is odd. -/
def HalvedTimes (n : ℤ) (v : ℕ) : Prop := (∀ k < v, Even (half^[k] n)) ∧ Odd (half^[v] n)

/-- The distance that has `w v` in place of `2^{-v}`. -/
noncomputable def wd (w : ℕ → ℝ) (m n : ℤ) : ℝ := if m = n then 0 else w (padicValInt 2 (m - n))

/-- To be halved `v` times is to be divisible by `2^v` and not by `2^{v+1}`. -/
theorem halvedTimes_iff (v : ℕ) : ∀ n : ℤ,
    HalvedTimes n v ↔ (2 : ℤ) ^ v ∣ n ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ n := by
  induction v with
  | zero => intro n; simp [HalvedTimes, ← even_iff_two_dvd]
  | succ v ih =>
    intro n
    have split : HalvedTimes n (v + 1) ↔ Even n ∧ HalvedTimes (half n) v := by
      unfold HalvedTimes
      rw [Nat.forall_lt_succ_left]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id, and_assoc]
    rw [split, ih]
    by_cases h : Even n
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.1 h
      have e : half (2 * m) = m := by unfold half; omega
      rw [e, pow_succ' _ (v + 1), pow_succ' _ v, mul_dvd_mul_iff_left two_ne_zero,
        mul_dvd_mul_iff_left two_ne_zero, ← pow_succ']
      simp [h]
    · refine iff_of_false (fun a => h a.1) fun a => h (even_iff_two_dvd.2 ?_)
      exact (dvd_pow_self 2 v.succ_ne_zero).trans a.1

theorem halvedTimes_val {n : ℤ} (hn : n ≠ 0) (v : ℕ) :
    HalvedTimes n v ↔ v = padicValInt 2 n := by
  rw [halvedTimes_iff, dvd_iff_le hn, dvd_iff_le hn]
  omega

/-- Halvings of a product add up. -/
theorem size_mul (a b : ℤ) : size (a * b) = size a * size b := by
  by_cases ha : a = 0
  · simp [ha, size_zero]
  by_cases hb : b = 0
  · simp [hb, size_zero]
  rw [size_of_ne ha, size_of_ne hb, size_of_ne (mul_ne_zero ha hb), padicValInt.mul ha hb, pow_add,
    mul_inv]

/-- Other positive numbers that sink to 0 give the same limits. -/
theorem same_limits {w : ℕ → ℝ} (pos : ∀ v, 0 < w v) (lim : Tendsto w atTop (𝓝 0)) (x : ℕ → ℤ)
    (p : ℤ) : Tendsto (fun n => wd w (x n) p) atTop (𝓝 0) ↔ Lim d x p := by
  have nn (m n : ℤ) : 0 ≤ wd w m n := by
    unfold wd
    split_ifs
    exacts [le_rfl, (pos _).le]
  rw [lim_d_iff]
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, abs_of_nonneg (nn _ _)]
  constructor
  · intro h k
    -- a positive number below `w 0, …, w (k-1)`
    obtain ⟨ε, hε, small⟩ : ∃ ε > 0, ∀ v < k, ε ≤ w v := by
      clear h
      induction k with
      | zero => exact ⟨1, one_pos, by simp⟩
      | succ k ih =>
        obtain ⟨ε, hε, h⟩ := ih
        refine ⟨min ε (w k), lt_min hε (pos k), fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
        exacts [(min_le_left _ _).trans (h v hv), min_le_right _ _]
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    by_cases e : x n = p
    · simp [e]
    · rw [dvd_iff_le (sub_ne_zero.2 e)]
      by_contra hv
      have := hN n hn
      rw [wd, ite_eq_right e] at this
      exact absurd (small _ (not_le.1 hv)) (not_le.2 this)
  · intro h ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 (lim.eventually_lt_const hε)
    obtain ⟨N, hN⟩ := h K
    refine ⟨N, fun n hn => ?_⟩
    unfold wd
    split_ifs with e
    · exact hε
    · exact hK _ ((dvd_iff_le (sub_ne_zero.2 e) _).1 (hN n hn))

/-- The claim `m1`. -/
theorem certificate :
    -- a number other than 0 can be halved exactly `v` times for one `v`, this `v` belongs to the
    -- largest power of 2 that divides it, and the number 0 can be halved for ever
    ((∀ n : ℤ, n ≠ 0 → ∃! v, HalvedTimes n v) ∧
      (∀ (n : ℤ) (v : ℕ), HalvedTimes n v ↔ (2 : ℤ) ^ v ∣ n ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ n) ∧
      ∀ k, Even (half^[k] 0)) ∧
    -- the halving distance
    ((∀ (m n : ℤ) (v : ℕ), HalvedTimes (m - n) v → d m n = 1 / 2 ^ v) ∧ ∀ m, d m m = 0) ∧
    -- it is a metric, and more
    (IsDistance d ∧ ∀ m k n, d m n ≤ max (d m k) (d k n)) ∧
    -- the sums `1 + 2 + ⋯ + 2^{n-1}`
    ((∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℤ) ^ i - (-1) = 2 ^ n) ∧
      (∀ n : ℕ, HalvedTimes (2 ^ n) n) ∧
      Lim d (fun n => ∑ i ∈ Finset.range n, (2 : ℤ) ^ i) (-1)) ∧
    -- the size of a product is the product of the sizes, because halvings add up
    ((∀ (a b : ℤ) (v w : ℕ), HalvedTimes a v → HalvedTimes b w → HalvedTimes (a * b) (v + w)) ∧
      (∀ a b : ℤ, d (a * b) 0 = d a 0 * d b 0) ∧
      HalvedTimes 12 2 ∧ HalvedTimes 10 1 ∧ HalvedTimes 120 3) ∧
    -- other positive numbers `w 0, w 1, …` that tend to 0 give the same limits
    (∀ w : ℕ → ℝ, (∀ v, 0 < w v) → Tendsto w atTop (𝓝 0) →
      (∀ (m n : ℤ) (v : ℕ), HalvedTimes (m - n) v → wd w m n = w v) ∧ (∀ m, wd w m m = 0) ∧
      ∀ (x : ℕ → ℤ) (p : ℤ), Tendsto (fun n => wd w (x n) p) atTop (𝓝 0) ↔ Lim d x p) ∧
    -- the pairs of the opening
    (HalvedTimes (4 - 3) 0 ∧ HalvedTimes (1027 - 3) 10) := by
  have ne {n : ℤ} {v : ℕ} (h : HalvedTimes n v) : n ≠ 0 := by
    rintro rfl
    exact ((halvedTimes_iff v 0).1 h).2 (dvd_zero _)
  refine ⟨⟨fun n hn => ⟨_, (halvedTimes_val hn _).2 rfl, fun v h => (halvedTimes_val hn v).1 h⟩,
      fun n v => halvedTimes_iff v n, fun k => ?_⟩,
    ⟨fun m n v h => ?_, fun m => (d_eq_zero m m).2 rfl⟩, ⟨isDistance_d, d_max⟩,
    ⟨fun n => by rw [sum_two]; ring, fun n => ?_, ?_⟩, ⟨fun a b v w ha hb => ?_, fun a b => ?_, ?_⟩,
    fun w pos lim => ⟨fun m n v h => ?_, fun m => ite_eq_left rfl, same_limits pos lim⟩, ?_⟩
  · have : half^[k] 0 = 0 := Function.iterate_fixed (by simp [half]) k
    simp [this]
  · rw [d, size_of_ne (ne h), ← (halvedTimes_val (ne h) v).1 h, one_div]
  · rw [halvedTimes_iff]
    refine ⟨dvd_rfl, fun h => ?_⟩
    have := Int.le_of_dvd (by positivity) h
    have h2 : (0 : ℤ) < 2 ^ n := by positivity
    rw [pow_succ] at this
    linarith
  · simpa only [Lim, sum_two_dist] using inv_pow_lim (b := 2) (by norm_num)
  · rw [halvedTimes_val (mul_ne_zero (ne ha) (ne hb)), padicValInt.mul (ne ha) (ne hb),
      ← (halvedTimes_val (ne ha) v).1 ha, ← (halvedTimes_val (ne hb) w).1 hb]
  · simpa only [d, sub_zero] using size_mul a b
  · simp only [halvedTimes_iff]
    norm_num
  · have e : m ≠ n := sub_ne_zero.1 (ne h)
    rw [wd, ite_eq_right e, ← (halvedTimes_val (ne h) v).1 h]
  · simp only [halvedTimes_iff]
    norm_num

end Arche.Developments.DistancesAlone.Claim1
