import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Items.RepeatingAStep

/-!
Certificates for the drills of
`library/drills/dev.ana.contract.banach.repeating-a-step.yaml`.

The place after `n` steps from `x` is `T^[n] x`. Contractions are defined here as in the reading,
with a real factor `q` and with `q = 0` allowed.
-/

/-- `T` is a contraction with the factor `q`. -/
def IsContractionWith {X : Type*} [MetricSpace X] (q : ℝ) (T : X → X) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ q * dist x y

/-- `T` is a contraction: one factor serves for all pairs. -/
def IsContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ q : ℝ, IsContractionWith q T

/-- Repeating `T` from `x` leads to a solution of `p = T p`. -/
def Arrives {X : Type*} [MetricSpace X] (T : X → X) (x : X) : Prop :=
  ∃ p, T p = p ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 p)

/-- The length of the step after `n` steps, on the walk from `x`. -/
def step {X : Type*} [MetricSpace X] (T : X → X) (x : X) (n : ℕ) : ℝ :=
  dist (T^[n] x) (T^[n + 1] x)

section general
variable {X : Type*} [MetricSpace X] {T : X → X} {q : ℝ}

theorem dist_iterate_fixed (h : IsContractionWith q T) {p : X} (hp : T p = p) (x : X) (n : ℕ) :
    dist (T^[n] x) p ≤ q ^ n * dist x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc dist (T (T^[n] x)) p = dist (T (T^[n] x)) (T p) := by rw [hp]
      _ ≤ q * dist (T^[n] x) p := h.2.2 _ _
      _ ≤ q * (q ^ n * dist x p) := mul_le_mul_of_nonneg_left ih h.1
      _ = q ^ (n + 1) * dist x p := by ring

theorem tendsto_fixed (h : IsContractionWith q T) {p : X} (hp : T p = p) (x : X) :
    Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => q ^ n * dist x p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2.1).mul_const (dist x p)
  exact squeeze_zero (fun _ => dist_nonneg) (dist_iterate_fixed h hp x) h0

theorem fixed_unique (h : IsContractionWith q T) {p p' : X} (hp : T p = p) (hp' : T p' = p') :
    p = p' := by
  have h1 := h.2.2 p p'
  rw [hp, hp'] at h1
  have h2 := h.2.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := p')])

theorem dist_fixed_le (h : IsContractionWith q T) {p : X} (hp : T p = p) (y : X) :
    dist y p ≤ dist y (T y) / (1 - q) := by
  have h1 := h.2.2 y p
  rw [hp] at h1
  rw [le_div_iff₀ (by linarith [h.2.1])]
  linarith [dist_triangle y (T y) p]

theorem step_contraction (h : IsContractionWith q T) (x : X) (n : ℕ) :
    step T x (n + 1) ≤ q * step T x n := by
  simp only [step]
  rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n]
  exact h.2.2 _ _

/-- What follows if each step is at most `q` times as long as the one before. -/
theorem steps_bound (h0 : 0 ≤ q) (h1 : q < 1) {x : X}
    (hs : ∀ n, step T x (n + 1) ≤ q * step T x n) :
    (∀ n, step T x n ≤ q ^ n * step T x 0) ∧
    (∀ n m, ∑ k ∈ Finset.range m, step T x (n + k) ≤ q ^ n / (1 - q) * step T x 0) ∧
    CauchySeq (fun n => T^[n] x) := by
  have hq : 0 < 1 - q := by linarith
  have c0 : 0 ≤ step T x 0 := dist_nonneg
  have a : ∀ n, step T x n ≤ q ^ n * step T x 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc step T x (n + 1) ≤ q * step T x n := hs n
        _ ≤ q * (q ^ n * step T x 0) := mul_le_mul_of_nonneg_left ih h0
        _ = _ := by ring
  refine ⟨a, fun n m => ?_, cauchySeq_of_le_geometric q (step T x 0) h1 fun n => ?_⟩
  · have key : ∑ k ∈ Finset.range m, step T x (n + k) ≤
        (q ^ n - q ^ (n + m)) / (1 - q) * step T x 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have e : (q ^ n - q ^ (n + (m + 1))) / (1 - q) * step T x 0 =
            (q ^ n - q ^ (n + m)) / (1 - q) * step T x 0 + q ^ (n + m) * step T x 0 := by
          field_simp; ring
        rw [e]; exact add_le_add ih (a _)
    refine key.trans (mul_le_mul_of_nonneg_right ?_ c0)
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 (n + m)]) hq.le
  · rw [mul_comm]; exact a n

theorem dist_le_sum_steps (T : X → X) (x : X) (n m : ℕ) :
    dist (T^[n] x) (T^[n + m] x) ≤ ∑ k ∈ Finset.range m, step T x (n + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle _ (T^[n + m] x) _).trans (add_le_add ih le_rfl)

/-- In a complete space that is not empty, a contraction has a fixed point. -/
theorem exists_fixed [CompleteSpace X] [Nonempty X] (h : IsContractionWith q T) :
    ∃ p, T p = p := by
  have hc : ContractingWith ⟨q, h.1⟩ T :=
    ⟨by exact_mod_cast h.2.1, LipschitzWith.of_dist_le_mul h.2.2⟩
  exact ⟨_, hc.fixedPoint_isFixedPt⟩

end general

/-- Drill `dev.ana.contract.banach.repeating-a-step/first-steps`. From `18` the places are `10`, `6`,
`4`; the distances from `2`, which the step leaves alone, are `16, 8, 4, 2`; and each step halves
the distance from `2`, from every place. -/
theorem first_steps :
    let T : ℝ → ℝ := fun x => x / 2 + 1
    (T^[1] 18 = 10 ∧ T^[2] 18 = 6 ∧ T^[3] 18 = 4) ∧
    T 2 = 2 ∧
    (dist (18 : ℝ) 2 = 16 ∧ dist (T^[1] 18) 2 = 8 ∧ dist (T^[2] 18) 2 = 4 ∧
      dist (T^[3] 18) 2 = 2) ∧
    ∀ x, dist (T x) 2 = dist x 2 / 2 := by
  intro T
  have e1 : T^[1] 18 = 10 := by norm_num [T]
  have e2 : T^[2] 18 = 6 := by norm_num [T]
  have e3 : T^[3] 18 = 4 := by norm_num [T]
  refine ⟨⟨e1, e2, e3⟩, by norm_num [T], ?_, fun x => ?_⟩
  · rw [e1, e2, e3]; norm_num [Real.dist_eq]
  · simp only [T, Real.dist_eq]
    rw [show x / 2 + 1 - 2 = (x - 2) / 2 by ring, abs_div, abs_two]

/-- Drill `dev.ana.contract.banach.repeating-a-step/which-step-arrives`. Repeating `4 - x/3` leads to
its only fixed point `3` from every real number. For each of the other three steps there is a start
from which it leads to no solution: `7` for `2x - 6`, `4` for `6 - x`, and every start for
`x + 1/10`, which has no fixed point. -/
theorem which_step_arrives :
    ((∀ x, Arrives (fun x : ℝ => 4 - 1 / 3 * x) x) ∧
      ¬ (∀ x, Arrives (fun x : ℝ => 2 * x - 6) x) ∧
      ¬ (∀ x, Arrives (fun x : ℝ => 6 - x) x) ∧
      ¬ (∀ x, Arrives (fun x : ℝ => x + 1 / 10) x)) ∧
    ((∀ x : ℝ, 4 - 1 / 3 * x = x ↔ x = 3) ∧
      (∀ x : ℝ, (4 - 1 / 3 * x) - 3 = -((x - 3) / 3)) ∧
      ∀ x : ℝ, Tendsto (fun n => (fun x : ℝ => 4 - 1 / 3 * x)^[n] x) atTop (𝓝 3)) ∧
    ((∀ x : ℝ, 2 * x - 6 = x ↔ x = 6) ∧ (∀ x : ℝ, dist (2 * x - 6) 6 = 2 * dist x 6) ∧
      ¬ Arrives (fun x : ℝ => 2 * x - 6) 7) ∧
    ((∀ x : ℝ, 6 - x = x ↔ x = 3) ∧ (∀ x : ℝ, dist (6 - x) 3 = dist x 3) ∧
      (∀ n, (fun x : ℝ => 6 - x)^[2 * n] 4 = 4 ∧ (fun x : ℝ => 6 - x)^[2 * n + 1] 4 = 2) ∧
      ¬ Arrives (fun x : ℝ => 6 - x) 4) ∧
    ((∀ x : ℝ, x + 1 / 10 ≠ x) ∧ (∀ x : ℝ, dist (x + 1 / 10) x = 1 / 10) ∧
      ∀ x, ¬ Arrives (fun x : ℝ => x + 1 / 10) x) := by
  have hc : IsContractionWith (1 / 3) (fun x : ℝ => 4 - 1 / 3 * x) := by
    refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
    simp only [Real.dist_eq]
    rw [show 4 - 1 / 3 * x - (4 - 1 / 3 * y) = -(1 / 3 * (x - y)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have ha : ∀ x : ℝ, Tendsto (fun n => (fun x : ℝ => 4 - 1 / 3 * x)^[n] x) atTop (𝓝 3) :=
    tendsto_fixed hc (by norm_num)
  have h2 : ¬ Arrives (fun x : ℝ => 2 * x - 6) 7 := by
    rintro ⟨p, hp, ht⟩
    have hp6 : p = 6 := by simp only at hp; linarith
    subst hp6
    have hge : ∀ n, (7 : ℝ) ≤ (fun x : ℝ => 2 * x - 6)^[n] 7 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply']; linarith
    have := ge_of_tendsto' ht hge
    norm_num at this
  have hw : ∀ n, (fun x : ℝ => 6 - x)^[2 * n] 4 = 4 ∧
      (fun x : ℝ => 6 - x)^[2 * n + 1] 4 = 2 := by
    intro n
    have h4 : (fun x : ℝ => 6 - x)^[2 * n] 4 = 4 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih]
        norm_num
    refine ⟨h4, ?_⟩
    rw [Function.iterate_succ_apply', h4]; norm_num
  have h3 : ¬ Arrives (fun x : ℝ => 6 - x) 4 := by
    rintro ⟨p, hp, ht⟩
    have hp3 : p = 3 := by simp only at hp; linarith
    have hs : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
    have h4 := ht.comp hs
    have e : (fun n => (fun x : ℝ => 6 - x)^[n] 4) ∘ (fun n : ℕ => 2 * n) = fun _ => (4 : ℝ) := by
      funext n; exact (hw n).1
    rw [e] at h4
    have := tendsto_nhds_unique h4 tendsto_const_nhds
    rw [hp3] at this; norm_num at this
  have h5 : ∀ x, ¬ Arrives (fun x : ℝ => x + 1 / 10) x := by
    rintro x ⟨p, hp, -⟩
    simp only at hp; linarith
  refine ⟨⟨fun x => ⟨3, by norm_num, ha x⟩, fun h => h2 (h 7), fun h => h3 (h 4),
    fun h => h5 0 (h 0)⟩, ⟨fun x => ?_, fun x => by ring, ha⟩, ⟨fun x => ?_, fun x => ?_, h2⟩,
    ⟨fun x => ?_, fun x => ?_, hw, h3⟩, ⟨fun x h => by linarith, fun x => ?_, h5⟩⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · rw [Real.dist_eq, Real.dist_eq, show 2 * x - 6 - 6 = 2 * (x - 6) by ring, abs_mul, abs_two]
  · constructor <;> intro h <;> linarith
  · rw [Real.dist_eq, Real.dist_eq, show 6 - x - 3 = -(x - 3) by ring, abs_neg]
  · rw [Real.dist_eq, add_sub_cancel_left]; norm_num

/-- Drill `dev.ana.contract.banach.repeating-a-step/which-contract`. `5 - x/2` and `|x|/2 + 100` are
contractions of the real line with the factor `1/2`; `|x|` and `x²` are not contractions, as the
points `1` and `2` show. -/
theorem which_contract :
    (IsContraction (fun x : ℝ => 5 - 1 / 2 * x) ∧
      ¬ IsContraction (fun x : ℝ => |x|) ∧
      IsContraction (fun x : ℝ => 1 / 2 * |x| + 100) ∧
      ¬ IsContraction (fun x : ℝ => x ^ 2)) ∧
    (∀ x y : ℝ, dist (5 - 1 / 2 * x) (5 - 1 / 2 * y) = 1 / 2 * dist x y) ∧
    (∀ x y : ℝ, |(|x| - |y|)| ≤ |x - y|) ∧
    IsContractionWith (1 / 2) (fun x : ℝ => 1 / 2 * |x| + 100) ∧
    1 / 2 * |(0 : ℝ)| + 100 = 100 ∧
    dist (1 : ℝ) 2 = 1 ∧ dist |(1 : ℝ)| |2| = 1 ∧ dist ((1 : ℝ) ^ 2) (2 ^ 2) = 3 := by
  have h1 : ∀ x y : ℝ, dist (5 - 1 / 2 * x) (5 - 1 / 2 * y) = 1 / 2 * dist x y := by
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show 5 - 1 / 2 * x - (5 - 1 / 2 * y) = -(1 / 2 * (x - y)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 : IsContractionWith (1 / 2) (fun x : ℝ => 1 / 2 * |x| + 100) := by
    refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
    simp only [Real.dist_eq]
    rw [show 1 / 2 * |x| + 100 - (1 / 2 * |y| + 100) = 1 / 2 * (|x| - |y|) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y) (by norm_num)
  have d : dist (1 : ℝ) 2 = 1 := by norm_num [Real.dist_eq]
  have d2 : dist |(1 : ℝ)| |2| = 1 := by norm_num [Real.dist_eq]
  have d3 : dist ((1 : ℝ) ^ 2) (2 ^ 2) = 3 := by norm_num [Real.dist_eq]
  refine ⟨⟨⟨1 / 2, by norm_num, by norm_num, fun x y => (h1 x y).le⟩, ?_, ⟨_, h3⟩, ?_⟩, h1,
    abs_abs_sub_abs_le, h3, by norm_num, d, d2, d3⟩
  · rintro ⟨q, _, hq, h⟩
    have := h 1 2
    rw [d2, d] at this; linarith
  · rintro ⟨q, _, hq, h⟩
    have := h 1 2
    rw [d3, d] at this; linarith

/-- Drill `dev.ana.contract.banach.repeating-a-step/may-merge`. A contraction may send two different
points to one point. In every metric space a map that sends everything to one point `c` is a
contraction with the factor `0`, and from every start it is at its fixed point `c` after one step. -/
theorem may_merge :
    (∃ T : ℝ → ℝ, IsContraction T ∧ ∃ x y, x ≠ y ∧ T x = T y) ∧
    ∀ (X : Type*) [MetricSpace X] (c : X), IsContractionWith 0 (fun _ : X => c) ∧
      (∀ x y : X, dist ((fun _ : X => c) x) ((fun _ : X => c) y) = 0) ∧
      (∀ p : X, (fun _ : X => c) p = p ↔ p = c) ∧
      ∀ x : X, ∀ n, 1 ≤ n → (fun _ : X => c)^[n] x = c := by
  refine ⟨⟨fun _ => 0, ⟨0, le_rfl, zero_lt_one, fun x y => by simp⟩, 0, 1, zero_ne_one, rfl⟩, fun X _ c =>
    ⟨⟨le_rfl, zero_lt_one, fun x y => by simp⟩, fun _ _ => dist_self c,
      fun p => ⟨fun e => e.symm, fun e => e.symm⟩, fun x n hn => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']

/-- Drill `dev.ana.contract.banach.repeating-a-step/way-to-go`. In every metric space, for a
contraction with the factor `q`, all steps after the `n`th, however many are added, come to at most
`q ^ n * c / (1 - q)`, where `c` is the length of the first step, and so do the distances to all later
places and to a fixed point; in a complete space there is one. For `q = 1/2` and `c = 8` this is `16`,
`4` and `1` after `0`, `2` and `4` steps. The step `x/2` from `16` attains all three. -/
theorem way_to_go :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (q : ℝ) (x : X), IsContractionWith q T → ∀ n,
      (∀ m, ∑ k ∈ Finset.range m, step T x (n + k) ≤ q ^ n * dist x (T x) / (1 - q)) ∧
      (∀ m, n ≤ m → dist (T^[n] x) (T^[m] x) ≤ q ^ n * dist x (T x) / (1 - q)) ∧
      (∀ p, T p = p → dist (T^[n] x) p ≤ q ^ n * dist x (T x) / (1 - q)) ∧
      (CompleteSpace X → ∃ p, T p = p)) ∧
    ((1 / 2 : ℝ) ^ 0 * 8 / (1 - 1 / 2) = 16 ∧ (1 / 2 : ℝ) ^ 2 * 8 / (1 - 1 / 2) = 4 ∧
      (1 / 2 : ℝ) ^ 4 * 8 / (1 - 1 / 2) = 1) ∧
    ((1 / 2 : ℝ) ^ 1 * 8 / (1 - 1 / 2) = 8 ∧ (1 / 2 : ℝ) ^ 3 * 8 / (1 - 1 / 2) = 2 ∧
      1 / (1 - 1 / 2 : ℝ) = 2 ∧
      ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * 8 / (1 - 1 / 2) = (1 / 2 : ℝ) ^ n * 8 / (1 - 1 / 2) / 2) ∧
    (let T : ℝ → ℝ := fun x => 1 / 2 * x;
      IsContractionWith (1 / 2) T ∧ dist 16 (T 16) = 8 ∧ T 0 = 0 ∧
        dist (T^[0] 16) 0 = 16 ∧ dist (T^[2] 16) 0 = 4 ∧ dist (T^[4] 16) 0 = 1) := by
  refine ⟨fun X _ T q x h n => ?_, by norm_num, ⟨by norm_num, by norm_num, by norm_num,
    fun n => by ring⟩, ?_⟩
  · have hb := (steps_bound h.1 h.2.1 (step_contraction h x)).2.1
    have e : ∀ n, q ^ n / (1 - q) * step T x 0 = q ^ n * dist x (T x) / (1 - q) := by
      intro n; simp only [step, Function.iterate_zero, id, zero_add, Function.iterate_one]; ring
    simp only [e] at hb
    have hd : ∀ m, n ≤ m → dist (T^[n] x) (T^[m] x) ≤ q ^ n * dist x (T x) / (1 - q) := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact (dist_le_sum_steps T x n k).trans (hb n k)
    refine ⟨hb n, hd, fun p hp => ?_, fun _ => ?_⟩
    · exact le_of_tendsto (tendsto_const_nhds.dist (tendsto_fixed h hp x))
        (eventually_atTop.2 ⟨n, hd⟩)
    · have : Nonempty X := ⟨x⟩
      exact exists_fixed h
  · intro T
    refine ⟨⟨by norm_num, by norm_num, fun x y => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [T, Real.dist_eq]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    all_goals norm_num [T, Real.dist_eq]

/-- `1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

theorem harm_step (n : ℕ) : harm (n + 1) - harm n = 1 / ((n : ℝ) + 1) := by
  rw [harm, harm, Finset.sum_range_succ]; ring

theorem harm_double {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ harm (2 * n) - harm n := by
  have e : harm (2 * n) - harm n = ∑ k ∈ Finset.range n, 1 / (((n + k : ℕ) : ℝ) + 1) := by
    rw [harm, two_mul, Finset.sum_range_add, harm]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [e]
  calc (1 / 2 : ℝ) = ∑ _k ∈ Finset.range n, 1 / (2 * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : ((n + k : ℕ) : ℝ) + 1 ≤ 2 * n := by
          have := Finset.mem_range.1 hk
          exact_mod_cast (by omega : n + k + 1 ≤ 2 * n)
        exact one_div_le_one_div_of_le (by positivity) hk'

/-- Drill `dev.ana.contract.banach.repeating-a-step/small-steps`. Line 1 of the argument holds for
every real sequence whose steps tend to `0`. Line 2 does not follow: the sums `1 + 1/2 + ⋯ + 1/n` have
steps that tend to `0`, but `x₂ₙ - xₙ ≥ 1/2` for every `n ≥ 1`, so for `ε = 1/2` line 2 fails from every
place on, and the sums do not converge. Line 3 follows from line 2, and line 4 from line 3. -/
theorem small_steps :
    (∀ x : ℕ → ℝ, Tendsto (fun n => |x (n + 1) - x n|) atTop (𝓝 0) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, |x (n + 1) - x n| < ε) ∧
    (Tendsto (fun n => |harm (n + 1) - harm n|) atTop (𝓝 0) ∧
      (∀ n, 1 ≤ n → 1 / 2 ≤ harm (2 * n) - harm n) ∧
      (¬ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |harm m - harm n| < 1 / 2) ∧
      ¬ ∃ l, Tendsto harm atTop (𝓝 l)) ∧
    (∀ x : ℕ → ℝ, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε) → CauchySeq x) ∧
    (∀ x : ℕ → ℝ, CauchySeq x → ∃ l, Tendsto x atTop (𝓝 l)) := by
  have hno : ¬ ∃ N, ∀ m ≥ N, ∀ n ≥ N, |harm m - harm n| < 1 / 2 := by
    rintro ⟨N, h⟩
    have h1 := h (2 * (N + 1)) (by omega) (N + 1) (by omega)
    have h2 := harm_double (n := N + 1) (by omega)
    linarith [le_abs_self (harm (2 * (N + 1)) - harm (N + 1))]
  refine ⟨fun x h ε hε => ?_, ⟨?_, fun n => harm_double, hno, ?_⟩, fun x h => ?_,
    fun x h => cauchySeq_tendsto_of_complete h⟩
  · exact eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  · simp only [harm_step]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).abs
  · rintro ⟨l, hl⟩
    exact hno (Metric.cauchySeq_iff.1 hl.cauchySeq (1 / 2) (by norm_num))
  · exact Metric.cauchySeq_iff.2 h

/-- Drill `dev.ana.contract.banach.repeating-a-step/where-no-end`. The step `x/2` maps each of the four
sets into itself. It has no fixed point in `0 < x ≤ 1`, and `0` is one in each of the others. The walk
from `1` is `1, 1/2, 1/4, …`; it stays in the third set and is a Cauchy sequence, but converges to no
point of that set, which is not complete. -/
theorem where_no_end :
    let T : ℝ → ℝ := fun x => 1 / 2 * x
    (Set.MapsTo T Set.univ Set.univ ∧ Set.MapsTo T {x | 0 ≤ x ∧ x ≤ 1} {x | 0 ≤ x ∧ x ≤ 1} ∧
      Set.MapsTo T {x | 0 < x ∧ x ≤ 1} {x | 0 < x ∧ x ≤ 1} ∧ Set.MapsTo T {0} {0}) ∧
    ((∃ x ∈ (Set.univ : Set ℝ), T x = x) ∧ (∃ x ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1}, T x = x) ∧
      (¬ ∃ x ∈ {x : ℝ | 0 < x ∧ x ≤ 1}, T x = x) ∧ ∃ x ∈ ({0} : Set ℝ), T x = x) ∧
    (∀ x, T x = x ↔ x = 0) ∧
    IsContractionWith (1 / 2) T ∧
    (∀ n, T^[n] 1 = (1 / 2) ^ n ∧ T^[n] 1 ∈ {x : ℝ | 0 < x ∧ x ≤ 1}) ∧
    CauchySeq (fun n => T^[n] 1) ∧
    (¬ ∃ p ∈ {x : ℝ | 0 < x ∧ x ≤ 1}, Tendsto (fun n => T^[n] 1) atTop (𝓝 p)) ∧
    ¬ IsComplete {x : ℝ | 0 < x ∧ x ≤ 1} := by
  intro T
  have hf : ∀ x, T x = x ↔ x = 0 := fun x => by
    simp only [T]; constructor <;> intro h <;> linarith
  have hc : IsContractionWith (1 / 2) T := by
    refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
    simp only [T, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 : Set.MapsTo T {x | 0 < x ∧ x ≤ 1} {x | 0 < x ∧ x ≤ 1} := by
    rintro x ⟨h, h'⟩
    exact ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩
  have hw : ∀ n, T^[n] 1 = (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hm : ∀ n, T^[n] 1 ∈ {x : ℝ | 0 < x ∧ x ≤ 1} := fun n =>
    h3.iterate n ⟨one_pos, le_rfl⟩
  have ht : Tendsto (fun n => T^[n] 1) atTop (𝓝 0) := tendsto_fixed hc ((hf 0).2 rfl) 1
  have hl : ¬ ∃ p ∈ {x : ℝ | 0 < x ∧ x ≤ 1}, Tendsto (fun n => T^[n] 1) atTop (𝓝 p) := by
    rintro ⟨p, hp, h⟩
    have := tendsto_nhds_unique h ht
    exact absurd hp.1 (by rw [this]; exact lt_irrefl 0)
  refine ⟨⟨fun _ _ => trivial, ?_, h3, ?_⟩, ⟨⟨0, trivial, (hf 0).2 rfl⟩,
    ⟨0, ⟨le_rfl, zero_le_one⟩, (hf 0).2 rfl⟩, ?_, ⟨0, rfl, (hf 0).2 rfl⟩⟩, hf, hc,
    fun n => ⟨hw n, hm n⟩, ht.cauchySeq, hl, fun h => ?_⟩
  · rintro x ⟨h, h'⟩
    exact ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩
  · rintro x rfl; exact (hf 0).2 rfl
  · rintro ⟨x, hx, h⟩
    rw [(hf x).1 h] at hx; exact lt_irrefl _ hx.1
  · exact hl (cauchySeq_tendsto_of_isComplete h hm ht.cauchySeq)

/-- `x + 1/x` on the numbers `x ≥ 1`. -/
noncomputable def away (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨x + 1 / x, by
    have h : (1 : ℝ) ≤ x := x.2
    have : (0 : ℝ) < 1 / x := by positivity
    exact Set.mem_Ici.2 (by linarith)⟩

theorem away_val (x : Set.Ici (1 : ℝ)) : (away x : ℝ) = x + 1 / x := rfl

theorem away_lt (x y : Set.Ici (1 : ℝ)) (h : x ≠ y) : dist (away x) (away y) < dist x y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  have hxy : x ≠ y := fun e => h (Subtype.ext e)
  have x0 : x ≠ 0 := by positivity
  have y0 : y ≠ 0 := by positivity
  simp only [Subtype.dist_eq, away, Real.dist_eq]
  have p : 1 ≤ x * y := by nlinarith
  have e : x + 1 / x - (y + 1 / y) = (x - y) * (1 - 1 / (x * y)) := by field_simp; ring
  have i1 : 1 / (x * y) ≤ 1 := by rw [div_le_one (by linarith)]; exact p
  have i0 : 0 < 1 / (x * y) := by positivity
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 1 / (x * y))]
  nlinarith [abs_pos.2 (sub_ne_zero.2 hxy)]

theorem away_ne (x : Set.Ici (1 : ℝ)) : away x ≠ x := by
  intro h
  have h1 : (1 : ℝ) ≤ x := x.2
  have h2 : (x : ℝ) + 1 / x = x := congrArg Subtype.val h
  have : (0 : ℝ) < 1 / x := by positivity
  linarith

/-- Drill `dev.ana.contract.banach.repeating-a-step/which-line`. In every metric space, for every `T`
that brings different points strictly closer and every start with `x₀ ≠ x₁`, lines 1 and 2 hold; and
with the `q` of line 2, line 4 follows from line 3, and so does convergence in a complete space. Line 3
fails for `x + 1/x` on the complete space `x ≥ 1`, from `1`: the steps are `1, 1/2, 2/5`, so `q = 1/2`,
but the third step is `4/5` of the second. There the walk does not converge. -/
theorem which_line :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (x : X),
      (∀ a b, a ≠ b → dist (T a) (T b) < dist a b) → x ≠ T x →
      (∀ n, step T x (n + 1) ≤ step T x n) ∧
      step T x 1 / step T x 0 < 1 ∧
      ∀ q, q = step T x 1 / step T x 0 → (∀ n, step T x (n + 1) ≤ q * step T x n) →
        (∀ n m, ∑ k ∈ Finset.range m, step T x (n + k) ≤ q ^ n / (1 - q) * dist x (T x)) ∧
        CauchySeq (fun n => T^[n] x) ∧
        (CompleteSpace X → ∃ p, Tendsto (fun n => T^[n] x) atTop (𝓝 p))) ∧
    (let one : Set.Ici (1 : ℝ) := ⟨1, Set.mem_Ici.2 le_rfl⟩;
      (∀ x, (away x : ℝ) = x + 1 / x) ∧
      CompleteSpace (Set.Ici (1 : ℝ)) ∧
      (∀ a b, a ≠ b → dist (away a) (away b) < dist a b) ∧ one ≠ away one ∧
      (step away one 0 = 1 ∧ step away one 1 = 1 / 2 ∧ step away one 2 = 2 / 5) ∧
      step away one 1 / step away one 0 = 1 / 2 ∧
      step away one 2 = 4 / 5 * step away one 1 ∧
      (¬ ∀ n, step away one (n + 1) ≤ step away one 1 / step away one 0 * step away one n) ∧
      ¬ ∃ p, Tendsto (fun n => away^[n] one) atTop (𝓝 p)) := by
  constructor
  · intro X _ T x h hx
    have h0 : 0 < step T x 0 := dist_pos.2 hx
    have l1 : ∀ n, step T x (n + 1) ≤ step T x n := by
      intro n
      simp only [step]
      rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n]
      by_cases e : T^[n] x = T (T^[n] x)
      · rw [← e, ← e]
      · exact (h _ _ e).le
    have l2 : step T x 1 / step T x 0 < 1 := by
      rw [div_lt_one h0]; exact h x (T x) hx
    refine ⟨l1, l2, ?_⟩
    rintro q rfl hq
    have b := steps_bound (div_nonneg dist_nonneg dist_nonneg) l2 hq
    exact ⟨b.2.1, b.2.2, fun _ => cauchySeq_tendsto_of_complete b.2.2⟩
  · intro one
    have v0 : ((away^[0] one : Set.Ici (1 : ℝ)) : ℝ) = 1 := rfl
    have v1 : ((away^[1] one : Set.Ici (1 : ℝ)) : ℝ) = 2 := by
      norm_num [away, one]
    have v2 : ((away^[2] one : Set.Ici (1 : ℝ)) : ℝ) = 5 / 2 := by
      rw [Function.iterate_succ_apply', away_val, v1]; norm_num
    have v3 : ((away^[3] one : Set.Ici (1 : ℝ)) : ℝ) = 29 / 10 := by
      rw [Function.iterate_succ_apply', away_val, v2]; norm_num
    have s0 : step away one 0 = 1 := by
      rw [step, Subtype.dist_eq, v0, v1]; norm_num [Real.dist_eq]
    have s1 : step away one 1 = 1 / 2 := by
      rw [step, Subtype.dist_eq, v1, v2]; norm_num [Real.dist_eq]
    have s2 : step away one 2 = 2 / 5 := by
      rw [step, Subtype.dist_eq, v2, v3]; norm_num [Real.dist_eq, abs_of_neg]
    refine ⟨fun _ => rfl, isClosed_Ici.completeSpace_coe, away_lt, (away_ne one).symm,
      ⟨s0, s1, s2⟩, by rw [s0, s1]; norm_num, by rw [s1, s2]; norm_num, fun h => ?_, ?_⟩
    · have := h 1
      rw [s0, s1, s2] at this; norm_num at this
    · rintro ⟨p, hp⟩
      have hl : LipschitzWith 1 away := LipschitzWith.of_dist_le_mul fun a b => by
        by_cases e : a = b
        · simp [e]
        · simpa using (away_lt a b e).le
      have h1 : Tendsto (fun n => away^[n + 1] one) atTop (𝓝 p) := hp.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n => away^[n + 1] one) atTop (𝓝 (away p)) := by
        simp only [Function.iterate_succ_apply']
        exact (hl.continuous.tendsto p).comp hp
      exact away_ne p (tendsto_nhds_unique h2 h1)

/-- Drill `dev.ana.contract.banach.repeating-a-step/vouch`. In every metric space, a contraction with
the factor `q` that moves `y` by `r` has its fixed point at most `r / (1 - q)` away from `y`; for
`q = 3/4` and `r = 2` this is `8`. The step `3x/4` moves `8` to `6`, by `2`, and its fixed point `0` is
at the distance `8`, so no smaller number would do. -/
theorem vouch :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (q : ℝ), IsContractionWith q T →
      ∀ y p, T p = p → dist y p ≤ dist y (T y) / (1 - q)) ∧
    (∀ (X : Type*) [MetricSpace X] (T : X → X), IsContractionWith (3 / 4) T →
      ∀ y p, dist y (T y) = 2 → T p = p → dist y p ≤ 8) ∧
    2 / (1 - 3 / 4 : ℝ) = 8 ∧
    (let T : ℝ → ℝ := fun x => 3 / 4 * x;
      IsContractionWith (3 / 4) T ∧ T 8 = 6 ∧ dist 8 (T 8) = 2 ∧ T 0 = 0 ∧
        dist (8 : ℝ) 0 = 8 ∧ dist (8 : ℝ) 0 = 4 * dist 8 (T 8)) ∧
    ∀ B : ℝ, (∀ (T : ℝ → ℝ) (y p : ℝ), IsContractionWith (3 / 4) T → dist y (T y) = 2 → T p = p →
      dist y p ≤ B) → 8 ≤ B := by
  have hc : IsContractionWith (3 / 4) (fun x : ℝ => 3 / 4 * x) := by
    refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  refine ⟨fun X _ T q h y p hp => dist_fixed_le h hp y, fun X _ T h y p hy hp => ?_, by norm_num,
    ⟨hc, by norm_num, by norm_num [Real.dist_eq], by norm_num, by norm_num [Real.dist_eq],
      by norm_num [Real.dist_eq]⟩, fun B hB => ?_⟩
  · have := dist_fixed_le h hp y
    rw [hy] at this
    norm_num at this
    exact this
  · have := hB _ 8 0 hc (by norm_num [Real.dist_eq]) (by norm_num)
    norm_num [Real.dist_eq] at this
    exact this

/-- Drill `dev.ana.contract.banach.repeating-a-step/tiny-step`. One cannot be sure: the contraction
`(1 - 1/10000) x` moves `2` by `2/10000`, less than `1/1000`, and its only fixed point `0` is at the
distance `2`. The factor `1 / (1 - q)` exceeds every bound for some `q` with `0 ≤ q < 1`. -/
theorem tiny_step :
    (¬ ∀ (T : ℝ → ℝ) (y p : ℝ), IsContraction T → dist y (T y) < 1 / 1000 → T p = p →
      dist y p < 1) ∧
    (let T : ℝ → ℝ := fun x => (1 - 1 / 10000) * x;
      IsContraction T ∧ dist 2 (T 2) = 2 / 10000 ∧ (2 / 10000 : ℝ) < 1 / 1000 ∧
        (∀ p, T p = p ↔ p = 0) ∧ dist (2 : ℝ) 0 = 2) ∧
    Tendsto (fun q : ℝ => 1 / (1 - q)) (𝓝[<] 1) atTop := by
  have hc : IsContraction (fun x : ℝ => (1 - 1 / 10000) * x) := by
    refine ⟨1 - 1 / 10000, by norm_num, by norm_num, fun x y => ?_⟩
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 10000)]
  have hd : dist (2 : ℝ) ((1 - 1 / 10000) * 2) = 2 / 10000 := by
    rw [Real.dist_eq, abs_of_pos (by norm_num)]; norm_num
  refine ⟨fun h => ?_, ⟨hc, hd, by norm_num, fun p => ?_, by norm_num [Real.dist_eq]⟩, ?_⟩
  · have := h _ 2 0 hc (by rw [hd]; norm_num) (by norm_num)
    norm_num [Real.dist_eq] at this
  · constructor
    · intro h; simp only at h; linarith
    · rintro rfl; norm_num
  · simp only [one_div]
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Set.mem_Ioi.2 (sub_pos.2 hq)

/-- The numbers with `0 ≤ t ≤ 1/2`. -/
noncomputable abbrev I : Set ℝ := Set.Icc 0 (1 / 2)

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

/-- `f` on `I`, continued by its end values, so that it can stand in an integral. -/
noncomputable abbrev ext (f : C(I, ℝ)) : ℝ → ℝ := Set.IccExtend half_nonneg f

theorem ext_continuous (f : C(I, ℝ)) : Continuous (ext f) := f.continuous.Icc_extend'

/-- `(T f)(t) = 1 + ∫₀ᵗ f(s) ds` on the continuous functions on `I`, with the largest gap as the
distance. -/
noncomputable def picard (f : C(I, ℝ)) : C(I, ℝ) where
  toFun t := 1 + ∫ s in (0 : ℝ)..t, ext f s
  continuous_toFun := continuous_const.add
    ((intervalIntegral.continuous_primitive
      (fun a b => (ext_continuous f).intervalIntegrable a b) 0).comp continuous_subtypeVal)

theorem picard_apply (f : C(I, ℝ)) (t : I) :
    picard f t = 1 + ∫ s in (0 : ℝ)..t, ext f s := rfl

/-- If `f` is given on `I` by `g`, the integral is that of `g`. -/
theorem picard_of (f : C(I, ℝ)) (g : ℝ → ℝ) (h : ∀ t : I, f t = g t) (t : I) :
    picard f t = 1 + ∫ s in (0 : ℝ)..t, g s := by
  rw [picard_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le t.2.1] at hs
  have hs' : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
  change Set.IccExtend half_nonneg f s = g s
  rw [Set.IccExtend_of_mem _ _ hs']
  exact h ⟨s, hs'⟩

/-- The exponential function on `I`. -/
noncomputable def expI : C(I, ℝ) := ⟨fun t => Real.exp t, by fun_prop⟩

theorem picard_contraction : IsContractionWith (1 / 2) picard := by
  refine ⟨by norm_num, by norm_num, fun f g => ?_⟩
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖ext f s - ext g s‖ ≤ dist f g := by
    intro s _
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.dist_eq, picard_apply, picard_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub ((ext_continuous f).intervalIntegrable _ _)
      ((ext_continuous g).intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine h.trans ?_
  rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
  exact mul_le_mul_of_nonneg_right t.2.2 dist_nonneg

theorem picard_expI : picard expI = expI := by
  ext t
  rw [picard_of expI Real.exp (fun _ => rfl), integral_exp, Real.exp_zero]
  change 1 + (Real.exp t - 1) = Real.exp t
  ring

/-- Drill `dev.ana.contract.banach.repeating-a-step/next-function`. On the continuous functions on
`0 ≤ t ≤ 1/2` the step is a contraction with the factor `1/2`. From the function `0` the walk goes to
`1` and then to `1 + t`; it is the walk from `1`, one step late, and both walks, like every walk, end
at the only fixed point, `exp`. The other options are wrong: the two walks cannot have different
limits, the first step from `0` gives neither `0` nor `t`, the second does not give `t²/2`, and the
walk does not end at `0`. -/
theorem next_function :
    (∀ (f : C(I, ℝ)) (t : I), picard f t = 1 + ∫ s in (0 : ℝ)..t, Set.IccExtend half_nonneg f s) ∧
    IsContractionWith (1 / 2) picard ∧
    (picard^[1] 0 = 1 ∧ (∀ t : I, picard^[2] 0 t = 1 + (t : ℝ)) ∧
      ∀ n, picard^[n + 1] 0 = picard^[n] 1) ∧
    ((∀ p, picard p = p ↔ p = expI) ∧ (∀ t : I, expI t = Real.exp t) ∧
      Tendsto (fun n => picard^[n] 0) atTop (𝓝 expI) ∧
      Tendsto (fun n => picard^[n] 1) atTop (𝓝 expI) ∧
      ∀ f, Tendsto (fun n => picard^[n] f) atTop (𝓝 expI)) ∧
    (¬ ∃ p p', p ≠ p' ∧ Tendsto (fun n => picard^[n] 0) atTop (𝓝 p) ∧
      Tendsto (fun n => picard^[n] 1) atTop (𝓝 p')) ∧
    picard^[1] 0 ≠ 0 ∧
    (¬ ∀ t : I, picard^[1] 0 t = (t : ℝ)) ∧ (¬ ∀ t : I, picard^[2] 0 t = 1 / 2 * (t : ℝ) ^ 2) ∧
    ¬ Tendsto (fun n => picard^[n] 0) atTop (𝓝 0) := by
  have h1 : picard^[1] 0 = 1 := by
    ext t
    rw [Function.iterate_one, picard_of 0 (fun _ => 0) (fun _ => rfl)]
    simp
  have h2 : ∀ t : I, picard^[2] 0 t = 1 + (t : ℝ) := by
    intro t
    rw [Function.iterate_succ_apply', h1, picard_of 1 (fun _ => 1) (fun _ => rfl)]
    simp
  have ht := fun f => tendsto_fixed picard_contraction picard_expI f
  let z : I := ⟨0, le_rfl, half_nonneg⟩
  refine ⟨fun _ _ => rfl, picard_contraction, ⟨h1, h2, fun n => ?_⟩,
    ⟨fun p => ⟨fun h => fixed_unique picard_contraction h picard_expI, ?_⟩, fun _ => rfl, ht 0, ht 1,
      ht⟩, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Function.iterate_succ_apply]
    rw [Function.iterate_one] at h1
    rw [h1]
  · rintro rfl; exact picard_expI
  · rintro ⟨p, p', hne, hp, hp'⟩
    exact hne ((tendsto_nhds_unique hp (ht 0)).trans (tendsto_nhds_unique hp' (ht 1)).symm)
  · rw [h1]; intro h
    have := DFunLike.congr_fun h z
    simp at this
  · have := h z
    rw [h1] at this
    simp [z] at this
  · have := h z
    rw [h2] at this
    simp [z] at this
  · have := DFunLike.congr_fun (tendsto_nhds_unique h (ht 0)) z
    exact (Real.exp_pos 0).ne this

open Classical in
/-- `0` at the fractions, `1` elsewhere. -/
noncomputable def jump (x : ℝ) : ℝ := if ∃ r : ℚ, (r : ℝ) = x then 0 else 1

theorem jump_rat {x : ℝ} (h : ∃ r : ℚ, (r : ℝ) = x) : jump x = 0 := by simp [jump, h]

theorem jump_irr {x : ℝ} (h : ¬ ∃ r : ℚ, (r : ℝ) = x) : jump x = 1 := by simp only [jump, h, ite_false]

theorem jump_jump (x : ℝ) : jump (jump x) = 0 := by
  by_cases h : ∃ r : ℚ, (r : ℝ) = x
  · rw [jump_rat h]; exact jump_rat ⟨0, by simp⟩
  · rw [jump_irr h]; exact jump_rat ⟨1, by simp⟩

/-- Drill `dev.ana.contract.banach.repeating-a-step/must-be-continuous`. `T` need not be continuous.
The map that is `0` at the fractions and `1` elsewhere is continuous at no point, `T (T x) = 0` for
every `x`, so that `T ∘ T` is a contraction with the factor `0`, and `T` has exactly one fixed
point, `0`. -/
theorem must_be_continuous :
    (¬ ∀ T : ℝ → ℝ, IsContraction (T ∘ T) → Continuous T) ∧
    ((∀ x, (∃ r : ℚ, (r : ℝ) = x) → jump x = 0) ∧ (∀ x, (¬ ∃ r : ℚ, (r : ℝ) = x) → jump x = 1)) ∧
    (∀ x, jump (jump x) = 0) ∧ IsContractionWith 0 (jump ∘ jump) ∧
    (∀ x, ¬ ContinuousAt jump x) ∧
    ∀ x, jump x = x ↔ x = 0 := by
  have hc : IsContractionWith 0 (jump ∘ jump) :=
    ⟨le_rfl, zero_lt_one, fun x y => by simp [jump_jump]⟩
  have hn : ∀ x, ¬ ContinuousAt jump x := by
    intro x h
    have hU : {y | dist (jump y) (jump x) < 1 / 2} ∈ 𝓝 x :=
      h.eventually (Metric.ball_mem_nhds (jump x) (half_pos one_pos))
    obtain ⟨a, haU, ha⟩ := mem_closure_iff_nhds.1 ((Rat.denseRange_cast (𝕜 := ℝ)) x) _ hU
    obtain ⟨b, hbU, hb⟩ := mem_closure_iff_nhds.1 (dense_irrational x) _ hU
    have ea : jump a = 0 := jump_rat ha
    have eb : jump b = 1 := jump_irr hb
    simp only [Set.mem_ofPred_eq, ea, eb] at haU hbU
    have := dist_triangle_right (0 : ℝ) 1 (jump x)
    have d : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    rw [d] at this
    linarith
  refine ⟨fun h => hn 0 (h jump ⟨0, hc⟩).continuousAt, ⟨fun _ => jump_rat, fun _ => jump_irr⟩,
    jump_jump, hc, hn, fun x => ⟨fun h => ?_, ?_⟩⟩
  · have := jump_jump x
    rw [h, h] at this; exact this
  · rintro rfl; exact jump_rat ⟨0, by simp⟩

end Arche.Drills.Items.RepeatingAStep
