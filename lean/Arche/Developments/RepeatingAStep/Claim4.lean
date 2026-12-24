import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim4

open Filter Topology

/-!
Certificate for the claim `m4` of `dev.ana.contract.banach.repeating-a-step`, stated in the section
"Must one factor do for all?".

`Set.Ici 1` is the set of the real numbers `x ≥ 1`, and `T^[n] x` is the place of the walk from `x`
after `n` steps. The square of the place grows by more than 2 at each step, so the walk tends to
infinity, and the next step, which is the reciprocal of the place, tends to 0.
-/

/-- The step `x + 1/x`. -/
noncomputable def T (x : ℝ) : ℝ := x + 1 / x

theorem T_mem {x : ℝ} (hx : 1 ≤ x) : 1 ≤ T x := by
  have : 0 < 1 / x := by positivity
  unfold T
  linarith

theorem sq_grows {x : ℝ} (hx : 1 ≤ x) : x ^ 2 + 2 < T x ^ 2 := by
  have pos : 0 < x := by linarith
  have e : T x ^ 2 = x ^ 2 + 2 + (1 / x) ^ 2 := by unfold T; field_simp; ring
  have : 0 < (1 / x) ^ 2 := by positivity
  linarith

theorem difference {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    T x - T y = (x - y) * (1 - 1 / (x * y)) := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  unfold T
  field_simp
  ring

theorem bracket {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≠ y) :
    0 < 1 - 1 / (x * y) ∧ 1 - 1 / (x * y) < 1 := by
  have h : 1 < x * y := by
    rcases lt_or_gt_of_ne hxy with h | h <;> nlinarith
  have a : 1 / (x * y) < 1 := (div_lt_one (by linarith)).2 h
  have b : 0 < 1 / (x * y) := by positivity
  constructor <;> linarith

theorem walk {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ T^[n] x ∧ 2 * (n : ℝ) ≤ (T^[n] x) ^ 2 := by
  induction n with
  | zero => exact ⟨hx, by simpa using sq_nonneg x⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨T_mem ih.1, ?_⟩
    push_cast
    linarith [sq_grows ih.1, ih.2]

theorem walk_tendsto {x : ℝ} (hx : 1 ≤ x) : Tendsto (fun n : ℕ => T^[n] x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ⌈b ^ 2⌉₊] with n hn
  have h1 : b ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  obtain ⟨h2, h3⟩ := walk hx n
  exact le_of_sq_le_sq (by linarith [sq_nonneg b]) (by linarith)

/-- The claim `m4`. -/
theorem certificate :
    -- the numbers `x ≥ 1` are a complete space, and `T` maps it into itself
    IsComplete (Set.Ici (1 : ℝ)) ∧
    (∀ x ∈ Set.Ici (1 : ℝ), T x ∈ Set.Ici (1 : ℝ)) ∧
    -- two different points come closer, by a factor strictly between 0 and 1
    (∀ x ∈ Set.Ici (1 : ℝ), ∀ y ∈ Set.Ici (1 : ℝ), x ≠ y →
      |T x - T y| < |x - y| ∧
      T x - T y = (x - y) * (1 - 1 / (x * y)) ∧
      0 < 1 - 1 / (x * y) ∧ 1 - 1 / (x * y) < 1) ∧
    -- no fixed point
    (∀ x ∈ Set.Ici (1 : ℝ), T x ≠ x) ∧
    -- no factor below 1 serves for all pairs
    (¬ ∃ q : ℝ, q < 1 ∧
      ∀ x ∈ Set.Ici (1 : ℝ), ∀ y ∈ Set.Ici (1 : ℝ), |T x - T y| ≤ q * |x - y|) ∧
    -- the square grows by more than 2
    (∀ x ∈ Set.Ici (1 : ℝ), x ^ 2 + 2 < T x ^ 2) ∧
    -- every walk is unbounded, while its steps tend to 0
    (∀ x ∈ Set.Ici (1 : ℝ),
      ¬ Bornology.IsBounded (Set.range fun n : ℕ => T^[n] x) ∧
      Tendsto (fun n : ℕ => |T^[n + 1] x - T^[n] x|) atTop (𝓝 0)) := by
  refine ⟨isClosed_Ici.isComplete, fun x hx => T_mem hx, fun x hx y hy hxy => ?_,
    fun x hx h => ?_, ?_, fun x hx => sq_grows hx, fun x hx => ⟨fun hb => ?_, ?_⟩⟩
  · obtain ⟨h0, h1⟩ := bracket hx hy hxy
    refine ⟨?_, difference hx hy, h0, h1⟩
    rw [difference hx hy, abs_mul, abs_of_pos h0]
    exact mul_lt_of_lt_one_right (abs_pos.2 (sub_ne_zero.2 hxy)) h1
  · have := sq_grows hx
    rw [h] at this
    linarith
  · rintro ⟨q, hq, h⟩
    have pos : 0 < 1 - q := by linarith
    have hr : 0 < 1 / (1 - q) := by positivity
    -- two points so far to the right that their product exceeds `1 / (1 - q)`
    have hx : (1 : ℝ) ≤ 1 / (1 - q) + 1 := by linarith
    have hy : (1 : ℝ) ≤ 1 / (1 - q) + 2 := by linarith
    generalize hxe : 1 / (1 - q) + 1 = x at hx
    generalize hye : 1 / (1 - q) + 2 = y at hy
    have hxy : x ≠ y := by intro e; linarith
    have k := h x hx y hy
    rw [difference hx hy, abs_mul, abs_of_pos (bracket hx hy hxy).1, mul_comm] at k
    have k' := le_of_mul_le_mul_right k (abs_pos.2 (sub_ne_zero.2 hxy))
    have big : 1 / (1 - q) < x * y := by nlinarith
    have small := (one_div_lt pos (hr.trans big)).1 big
    linarith
  · exact not_bddAbove_of_tendsto_atTop (walk_tendsto hx) hb.bddAbove
  · have h := (walk_tendsto hx).inv_tendsto_atTop.abs
    rw [abs_zero] at h
    refine h.congr fun n => ?_
    rw [Function.iterate_succ_apply']
    simp [T]

end Arche.Developments.RepeatingAStep.Claim4
