import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The powers of two tend to zero

Certifies `ana.near.eg-powers-of-two`: the distance `|m - n|₂` on the integers, the sum
`1 + 2 + 4 + ⋯` with the limit `-1`, and the sums `1 + 4 + 16 + ⋯`, which form a Cauchy sequence
without a limit among the integers. The exponent `v` is Mathlib's `padicValInt 2`.
-/

namespace Arche.Lessons.First.W5Near.PowersOfTwo

open Filter Topology

/-- `|n|₂ = 2^{-v}`, where `2^v` is the largest power of two that divides `n ≠ 0`, and `|0|₂ = 0`. -/
noncomputable def size (n : ℤ) : ℝ := if n = 0 then 0 else (2 ^ padicValInt 2 n)⁻¹

/-- The distance of two integers. -/
noncomputable def d (m n : ℤ) : ℝ := size (m - n)

/-- `padicValInt 2 n` is the exponent of the largest power of two that divides `n ≠ 0`. -/
theorem dvd_iff_le {n : ℤ} (hn : n ≠ 0) (k : ℕ) : (2 : ℤ) ^ k ∣ n ↔ k ≤ padicValInt 2 n := by
  have := padicValInt_dvd_iff (p := 2) k n
  simpa [hn] using this

theorem size_zero : size 0 = 0 := ite_eq_left rfl

theorem size_of_ne {n : ℤ} (hn : n ≠ 0) : size n = (2 ^ padicValInt 2 n)⁻¹ := ite_eq_right hn

theorem size_nonneg (n : ℤ) : 0 ≤ size n := by
  unfold size
  split_ifs <;> positivity

theorem size_eq_zero {n : ℤ} : size n = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ size_zero⟩
  by_contra hn
  rw [size_of_ne hn] at h
  exact absurd h (by positivity)

/-- `|n|₂ ≤ 2^{-k}` says that `2^k` divides `n`. -/
theorem size_le_iff (n : ℤ) (k : ℕ) : size n ≤ (2 ^ k)⁻¹ ↔ (2 : ℤ) ^ k ∣ n := by
  by_cases hn : n = 0
  · subst hn
    simp [size_zero]
  · rw [size_of_ne hn, dvd_iff_le hn, inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_iff_right₀ one_lt_two

/-- The size from the largest power of two that divides. -/
theorem size_eq {n : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ n) (h' : ¬ (2 : ℤ) ^ (k + 1) ∣ n) :
    size n = (2 ^ k)⁻¹ := by
  have hn : n ≠ 0 := fun e => h' (e ▸ dvd_zero _)
  have h1 := (dvd_iff_le hn k).1 h
  have h2 := mt (dvd_iff_le hn (k + 1)).2 h'
  rw [size_of_ne hn, show padicValInt 2 n = k by omega]

theorem size_neg (n : ℤ) : size (-n) = size n := by
  by_cases hn : n = 0
  · simp [hn]
  · have e : padicValInt 2 (-n) = padicValInt 2 n := by simp [padicValInt]
    rw [size_of_ne hn, size_of_ne (neg_ne_zero.2 hn), e]

/-- If `2^v` divides `a` and `b`, it divides `a + b`. So `|a + b|₂ ≤ max(|a|₂, |b|₂)`. -/
theorem size_add (a b : ℤ) : size (a + b) ≤ max (size a) (size b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rcases le_total (padicValInt 2 a) (padicValInt 2 b) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [size_of_ne ha, size_le_iff]
    exact dvd_add ((dvd_iff_le ha _).2 le_rfl) ((dvd_iff_le hb _).2 h)
  · refine le_trans ?_ (le_max_right _ _)
    rw [size_of_ne hb, size_le_iff]
    exact dvd_add ((dvd_iff_le ha _).2 h) ((dvd_iff_le hb _).2 le_rfl)

/-- `d(m,n) ≤ max(d(m,k), d(k,n))`, with `a = m - k` and `b = k - n`. -/
theorem d_max (m k n : ℤ) : d m n ≤ max (d m k) (d k n) := by
  have := size_add (m - k) (k - n)
  rwa [sub_add_sub_cancel] at this

/-- This is more than the triangle inequality asks for. -/
theorem d_triangle (m k n : ℤ) : d m n ≤ d m k + d k n :=
  (d_max m k n).trans (max_le_add_of_nonneg (size_nonneg _) (size_nonneg _))

theorem d_symm (m n : ℤ) : d m n = d n m := by
  rw [d, d, ← size_neg, neg_sub]

theorem d_eq_zero (m n : ℤ) : d m n = 0 ↔ m = n := size_eq_zero.trans sub_eq_zero

theorem size_two_pow (n : ℕ) : size (2 ^ n) = (2 ^ n)⁻¹ := by
  refine size_eq dvd_rfl fun h => ?_
  have := Int.le_of_dvd (by positivity) h
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  rw [pow_succ] at this
  linarith

theorem size_four_pow (n : ℕ) : size (4 ^ n) = (4 ^ n)⁻¹ := by
  have h := size_two_pow (2 * n)
  rw [pow_mul, pow_mul] at h
  norm_num at h
  exact h

/-- The numbers `b^{-n}` tend to `0` for `b > 1`. -/
theorem inv_pow_lim {b : ℝ} (hb : 1 < b) : Tendsto (fun n : ℕ => (b ^ n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop

/-- The sums `1 + 2 + 4 + ⋯ + 2^{n-1} = 2^n - 1`. -/
theorem sum_two (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The sums have the distance `2^{-n}` from `-1`. -/
theorem sum_two_dist (n : ℕ) : d (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) (-1) = (2 ^ n)⁻¹ := by
  rw [d, sum_two, sub_neg_eq_add, sub_add_cancel, size_two_pow]

/-- `s_n = 1 + 4 + 16 + ⋯ + 4^{n-1}`. -/
def s (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, 4 ^ i

theorem s_succ (n : ℕ) : s (n + 1) = s n + 4 ^ n := Finset.sum_range_succ _ _

/-- For `m ≥ n` the difference `s_m - s_n` is divisible by `4^n`. -/
theorem s_dvd {m n : ℕ} (h : n ≤ m) : (4 : ℤ) ^ n ∣ s m - s n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [s_succ, add_sub_right_comm]
    exact dvd_add ih (pow_dvd_pow 4 hm)

theorem s_dist {m n : ℕ} (h : n ≤ m) : d (s m) (s n) ≤ (4 ^ n)⁻¹ := by
  have e : ((4 : ℝ) ^ n) = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have e' : ((4 : ℤ) ^ n) = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [e, d, size_le_iff, ← e']
  exact s_dvd h

/-- The `s_n` form a Cauchy sequence. -/
theorem s_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (s m) (s n) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := ((inv_pow_lim (b := 4) (by norm_num)).eventually_lt_const hε).exists
  refine ⟨N, fun m hm n hn => (d_max _ (s N) _).trans_lt (max_lt ?_ ?_)⟩
  · exact (s_dist hm).trans_lt hN
  · rw [d_symm]
    exact (s_dist hn).trans_lt hN

/-- `3 s_n = 4^n - 1`. -/
theorem three_s (n : ℕ) : 3 * s n = 4 ^ n - 1 := by
  induction n with
  | zero => simp [s]
  | succ n ih => rw [s_succ, mul_add, ih, pow_succ]; ring

theorem size_three_mul (a : ℤ) : size (3 * a) ≤ size a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [size_of_ne ha, size_le_iff]
    exact ((dvd_iff_le ha _).2 le_rfl).mul_left 3

/-- `|3t + 1|₂ = |3(t - s_n) + 4^n|₂ ≤ max(|t - s_n|₂, 4^{-n})`. -/
theorem size_three_add_one (t : ℤ) (n : ℕ) : size (3 * t + 1) ≤ max (d t (s n)) (4 ^ n)⁻¹ := by
  have e : 3 * t + 1 = 3 * (t - s n) + 4 ^ n := by
    have := three_s n
    linarith
  rw [e]
  refine (size_add _ _).trans (max_le_max (size_three_mul _) (size_four_pow n).le)

/-- The `s_n` have no limit among the integers: a limit `t` would satisfy `3t = -1`. -/
theorem s_no_limit (t : ℤ) : ¬ Tendsto (fun n => d (s n) t) atTop (𝓝 0) := by
  intro h
  have small : Tendsto (fun n => max (d t (s n)) (4 ^ n)⁻¹) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => d t (s n)) atTop (𝓝 0) := by simpa only [d_symm t] using h
    simpa using h'.max (inv_pow_lim (b := 4) (by norm_num))
  have zero : size (3 * t + 1) = 0 :=
    le_antisymm (ge_of_tendsto' small (size_three_add_one t)) (size_nonneg _)
  have := size_eq_zero.1 zero
  omega

/-- On the integers the size is the `2`-adic absolute value of the fractions. -/
theorem padicNorm_eq (n : ℤ) : ((padicNorm 2 (n : ℚ) : ℚ) : ℝ) = size n := by
  by_cases hn : n = 0
  · simp [hn, size_zero]
  · rw [size_of_ne hn, padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn), padicValRat.of_int]
    push_cast
    rw [zpow_neg, zpow_natCast]

/-- Among the fractions the `s_n` have the distance `4^{-n}` from `-1/3`. -/
theorem s_third (n : ℕ) : ((padicNorm 2 ((s n : ℚ) - (-1 / 3)) : ℚ) : ℝ) = (4 ^ n)⁻¹ := by
  have e : ((3 : ℤ) : ℚ) * ((s n : ℚ) - (-1 / 3)) = ((4 ^ n : ℤ) : ℚ) := by
    have h : (3 : ℚ) * s n = 4 ^ n - 1 := by exact_mod_cast three_s n
    push_cast
    linarith
  have h3 : size 3 = 1 := by
    have := size_eq (n := 3) (k := 0) (by norm_num) (by norm_num)
    simpa using this
  have := congrArg (fun q : ℚ => ((padicNorm 2 q : ℚ) : ℝ)) e
  simp only [padicNorm.mul, Rat.cast_mul] at this
  rwa [padicNorm_eq, padicNorm_eq, h3, one_mul, size_four_pow] at this

/-- `ana.near.eg-powers-of-two`: the four paragraphs of the example. -/
theorem powers_of_two :
    -- the distance
    ((∀ n : ℤ, n ≠ 0 → ∃ v : ℕ, (∀ k : ℕ, (2 : ℤ) ^ k ∣ n ↔ k ≤ v) ∧ size n = (2 ^ v)⁻¹) ∧
      size 0 = 0 ∧ size 12 = 1 / 4 ∧ size 7 = 1 ∧
      ∀ (m n : ℤ) (k : ℕ), d m n ≤ (2 ^ k)⁻¹ ↔ (2 : ℤ) ^ k ∣ m - n) ∧
    -- the laws
    ((∀ m n, 0 ≤ d m n) ∧ (∀ m n, d m n = d n m) ∧ (∀ m n, d m n = 0 ↔ m = n) ∧
      (∀ a b, size (a + b) ≤ max (size a) (size b)) ∧
      (∀ m k n, d m n ≤ max (d m k) (d k n)) ∧ ∀ m k n, d m n ≤ d m k + d k n) ∧
    -- a sum that should not exist
    ((∀ n : ℕ, d (2 ^ n) 0 = (2 ^ n)⁻¹) ∧ Tendsto (fun n : ℕ => d (2 ^ n) 0) atTop (𝓝 0) ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1) ∧
      (∀ n : ℕ, d (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) (-1) = (2 ^ n)⁻¹) ∧
      Tendsto (fun n : ℕ => d (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) (-1)) atTop (𝓝 0)) ∧
    -- a limit that is missing
    ((∀ m n : ℕ, n < m → (4 : ℤ) ^ n ∣ s m - s n ∧ d (s m) (s n) ≤ (4 ^ n)⁻¹) ∧
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (s m) (s n) < ε) ∧
      (∀ n, 3 * s n = 4 ^ n - 1) ∧ (∀ t : ℤ, ¬ Tendsto (fun n => d (s n) t) atTop (𝓝 0)) ∧
      (∀ n : ℤ, ((padicNorm 2 (n : ℚ) : ℚ) : ℝ) = size n) ∧
      Tendsto (fun n => ((padicNorm 2 ((s n : ℚ) - (-1 / 3)) : ℚ) : ℝ)) atTop (𝓝 0)) := by
  have two_pow (n : ℕ) : d (2 ^ n) 0 = (2 ^ n)⁻¹ := by rw [d, sub_zero, size_two_pow]
  refine ⟨⟨fun n hn => ⟨_, dvd_iff_le hn, size_of_ne hn⟩, size_zero, ?_, ?_,
      fun m n k => size_le_iff _ k⟩,
    ⟨fun _ _ => size_nonneg _, d_symm, d_eq_zero, size_add, d_max, d_triangle⟩,
    ⟨two_pow, ?_, sum_two, sum_two_dist, ?_⟩,
    ⟨fun m n h => ⟨s_dvd h.le, s_dist h.le⟩, s_cauchy, three_s, s_no_limit, padicNorm_eq, ?_⟩⟩
  · rw [size_eq (k := 2) (by norm_num) (by norm_num)]
    norm_num
  · rw [size_eq (k := 0) (by norm_num) (by norm_num)]
    norm_num
  · simpa only [two_pow] using inv_pow_lim (b := 2) (by norm_num)
  · simpa only [sum_two_dist] using inv_pow_lim (b := 2) (by norm_num)
  · simpa only [s_third] using inv_pow_lim (b := 4) (by norm_num)

end Arche.Lessons.First.W5Near.PowersOfTwo
