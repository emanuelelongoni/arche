import Arche.Lessons.Next.N14Fixed.Shared
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A fixed point watched only at every second step. -/

namespace Arche.Lessons.Next.N14Fixed.EverySecondStep

open Filter Topology Arche.Lessons.Next.N14Fixed.Shared

section
variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X}

omit [PseudoMetricSpace X] in
/-- The orbit of `T^2` consists of the points at the even times. -/
theorem even_time (T : X → X) (x : X) (n : ℕ) : (T^[2])^[n] x = T^[2 * n] x := by
  rw [Function.iterate_mul]

/-- Step 1, for one orbit: continuity at `p` carries convergence over the odd times. -/
theorem tendsto_iff (hp : T p = p) (hT : ContinuousAt T p) (x : X) :
    Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) ↔
      Tendsto (fun n : ℕ => (T^[2])^[n] x) atTop (𝓝 p) := by
  simp only [even_time]
  constructor
  · intro h
    exact h.comp (tendsto_id.const_mul_atTop' two_pos)
  · intro h
    have hodd : Tendsto (fun n : ℕ => T^[2 * n + 1] x) atTop (𝓝 p) := by
      have h1 : Tendsto T (𝓝 p) (𝓝 p) := by simpa only [ContinuousAt, hp] using hT
      simpa only [Function.iterate_succ_apply', Function.comp_def] using h1.comp h
    rw [Metric.tendsto_atTop] at h hodd ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    obtain ⟨M, hM⟩ := hodd ε hε
    refine ⟨2 * max N M + 1, fun n hn => ?_⟩
    have h1 := le_max_left N M
    have h2 := le_max_right N M
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact hN k (by omega)
    · exact hM k (by omega)

/-- Step 1: in both directions the same `δ` serves. -/
theorem attracting_iff (hp : T p = p) (hT : ContinuousAt T p) :
    Attracting T p ↔ Attracting (T^[2]) p := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => (tendsto_iff hp hT x).1 (h x hx)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => (tendsto_iff hp hT x).2 (h x hx)⟩

/-- Step 2. -/
theorem stable_iff (hp : T p = p) (hT : ContinuousAt T p) :
    Stable T p ↔ Stable (T^[2]) p := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx n => by rw [even_time]; exact h x hx _⟩
  · intro h ε hε
    obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.1 hT ε hε
    -- the number `ε'` of the prose
    obtain ⟨δ, hδ, h⟩ := h (min ε η) (lt_min hε hη)
    refine ⟨δ, hδ, fun x hx n => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have := h x hx k
      rw [even_time] at this
      exact this.trans_le (min_le_left _ _)
    · have := h x hx k
      rw [even_time] at this
      have := hc (this.trans_le (min_le_right _ _))
      rwa [hp, ← Function.iterate_succ_apply' T] at this

end

open Classical in
/-- The map of the answer: `x ↦ x + 2` for `0 < |x| < 1`, `x + 2 ↦ x / 2` for `0 < |x| < 1`, and
`0` for all other points. -/
noncomputable def S (y : ℝ) : ℝ :=
  if 0 < |y| ∧ |y| < 1 then y + 2 else if 0 < |y - 2| ∧ |y - 2| < 1 then (y - 2) / 2 else 0

theorem S_near {x : ℝ} (h0 : 0 < |x|) (h1 : |x| < 1) : S x = x + 2 := ite_eq_left ⟨h0, h1⟩

/-- The map is well defined: `x + 2` lies in `(1, 3)`, which does not meet `(-1, 1)`. -/
theorem S_far {x : ℝ} (h0 : 0 < |x|) (h1 : |x| < 1) : S (x + 2) = x / 2 := by
  have h : ¬ (0 < |x + 2| ∧ |x + 2| < 1) := fun h => by
    linarith [(abs_lt.1 h1).1, (abs_lt.1 h.2).2]
  rw [S, ite_eq_right h, ite_eq_left (by simpa using ⟨abs_pos.1 h0, h1⟩)]
  ring

theorem S_other {y : ℝ} (h : ¬ (0 < |y| ∧ |y| < 1)) (h' : ¬ (0 < |y - 2| ∧ |y - 2| < 1)) :
    S y = 0 := by rw [S, ite_eq_right h, ite_eq_right h']

theorem S_zero : S 0 = 0 := S_other (by simp) (by norm_num)

/-- `T²(x) = x / 2` for `|x| < 1`. -/
theorem S_two {x : ℝ} (h1 : |x| < 1) : S^[2] x = x / 2 := by
  change S (S x) = x / 2
  rcases eq_or_ne x 0 with rfl | h
  · simp [S_zero]
  · rw [S_near (abs_pos.2 h) h1, S_far (abs_pos.2 h) h1]

theorem abs_half_pow (x : ℝ) (n : ℕ) : |x / 2 ^ n| ≤ |x| := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))

theorem S_even {x : ℝ} (h1 : |x| < 1) (n : ℕ) : (S^[2])^[n] x = x / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, S_two ((abs_half_pow x n).trans_lt h1), pow_succ,
      div_div]

/-- At the odd times the orbit is at `x / 2 ^ n + 2`. -/
theorem S_odd {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < 1) (n : ℕ) : S^[2 * n + 1] x = x / 2 ^ n + 2 := by
  rw [Function.iterate_succ_apply', ← even_time, S_even h1]
  exact S_near (abs_pos.2 (by positivity)) ((abs_half_pow x n).trans_lt h1)

/-- The points at the odd times are farther than `1` from `0`. -/
theorem S_odd_far {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < 1) (n : ℕ) : 1 < dist (S^[2 * n + 1] x) 0 := by
  rw [S_odd h0 h1, Real.dist_eq, sub_zero]
  have := (abs_lt.1 ((abs_half_pow x n).trans_lt h1)).1
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Step 3: `0` is stable and attracting for `T^2`. -/
theorem S_two_good : Stable (S^[2]) 0 ∧ Attracting (S^[2]) 0 := by
  constructor
  · intro ε hε
    refine ⟨min ε 1, lt_min hε one_pos, fun x hx n => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx ⊢
    rw [S_even (hx.trans_le (min_le_right _ _))]
    exact (abs_half_pow x n).trans_lt (hx.trans_le (min_le_left _ _))
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    simp only [S_even hx]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- Step 3: `0` is neither stable nor attracting for `T`. -/
theorem S_bad : ¬ Stable S 0 ∧ ¬ Attracting S 0 := by
  have small : ∀ δ > (0 : ℝ), ∃ x : ℝ, x ≠ 0 ∧ |x| < 1 ∧ dist x 0 < δ := fun δ hδ => by
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have := min_le_left δ 1
    have := min_le_right δ 1
    refine ⟨min δ 1 / 2, by positivity, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; linarith
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  constructor
  · intro h
    obtain ⟨δ, hδ, h⟩ := h 1 one_pos
    obtain ⟨x, h0, h1, hx⟩ := small δ hδ
    exact absurd (h x hx (2 * 0 + 1)) (S_odd_far h0 h1 0).le.not_gt
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨x, h0, h1, hx⟩ := small δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h x hx) 1 one_pos
    exact absurd (hN (2 * N + 1) (by omega)) (S_odd_far h0 h1 N).le.not_gt

/-- **x.top.fixed.every-second-step.solution**. Parts (a) and (b) for a map of a metric space that
is continuous at the fixed point, and (c) with the map of the answer. -/
theorem every_second_step :
    (∀ {X : Type*} [MetricSpace X] (T : X → X) (p : X), T p = p → ContinuousAt T p →
      (Attracting T p ↔ Attracting (T^[2]) p) ∧ (Stable T p ↔ Stable (T^[2]) p)) ∧
    ((∀ x, 0 < |x| → |x| < 1 → S x = x + 2 ∧ S (x + 2) = x / 2) ∧
      (∀ y, ¬ (0 < |y| ∧ |y| < 1) → (¬ ∃ x, 0 < |x| ∧ |x| < 1 ∧ y = x + 2) → S y = 0) ∧
      S 0 = 0 ∧ (Stable (S^[2]) 0 ∧ Attracting (S^[2]) 0) ∧ ¬ Stable S 0 ∧ ¬ Attracting S 0) := by
  refine ⟨fun T p hp hT => ⟨attracting_iff hp hT, stable_iff hp hT⟩,
    fun x h0 h1 => ⟨S_near h0 h1, S_far h0 h1⟩, fun y h h' => S_other h fun hy => h' ?_,
    S_zero, S_two_good, S_bad⟩
  exact ⟨y - 2, hy.1, hy.2, by ring⟩

end Arche.Lessons.Next.N14Fixed.EverySecondStep
