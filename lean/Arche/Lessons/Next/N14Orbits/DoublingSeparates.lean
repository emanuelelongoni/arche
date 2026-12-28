import Arche.Lessons.Next.N14Orbits.Shared
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-! Doubling on the circle pulls any two points apart (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.DoublingSeparates

open Shared

/-- Doubling on the circle `ℝ/ℤ`. -/
def D : UnitAddCircle → UnitAddCircle := fun x => x + x

/-- The distance of the circle is the distance from `x - y` to the nearest integer. -/
theorem dist_circle (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - round (x - y)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]

theorem D_coe (x : ℝ) : D (x : UnitAddCircle) = ((2 * x : ℝ) : UnitAddCircle) := by
  rw [D, ← AddCircle.coe_add, two_mul]

theorem D_iterate (n : ℕ) (x : ℝ) :
    D^[n] (x : UnitAddCircle) = ((2 ^ n * x : ℝ) : UnitAddCircle) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, D_coe]; congr 1; ring

/-- A number that differs from an integer by `s` with `|s| ≤ 1/2` has the distance `|s|` from the
nearest integer. -/
theorem nearest {u s : ℝ} {m : ℤ} (e : u = m + s) (h : |s| ≤ 1 / 2) : |u - round u| = |s| := by
  apply le_antisymm
  · have := round_le u m
    rwa [e, add_sub_cancel_left, ← e] at this
  · -- another integer is at least `1 - |s|` away
    by_cases k : round u = m
    · rw [k, e, add_sub_cancel_left]
    · have one : (1 : ℝ) ≤ |(m : ℝ) - round u| := by
        have : (1 : ℤ) ≤ |m - round u| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm k))
        exact_mod_cast this
      have tri := abs_sub_abs_le_abs_sub ((m : ℝ) - round u) (-s)
      rw [abs_neg, sub_neg_eq_add] at tri
      have : u - round u = (m : ℝ) - round u + s := by rw [e]; ring
      rw [this]
      linarith

/-- Step 1: small distances double. -/
theorem doubles (x y : UnitAddCircle) (h : dist x y ≤ 1 / 4) : dist (D x) (D y) = 2 * dist x y := by
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  induction y using QuotientAddGroup.induction_on with | H y => ?_
  change dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ 1 / 4 at h
  change dist (D (x : UnitAddCircle)) (D (y : UnitAddCircle)) =
    2 * dist (x : UnitAddCircle) (y : UnitAddCircle)
  -- `x - y = m + r` with `|r| = d(x, y)`
  obtain ⟨m, r, e, hr⟩ : ∃ (m : ℤ) (r : ℝ), x - y = m + r ∧
      |r| = dist (x : UnitAddCircle) (y : UnitAddCircle) :=
    ⟨round (x - y), x - y - round (x - y), by ring, (dist_circle x y).symm⟩
  rw [← hr] at h ⊢
  have two : |2 * r| = 2 * |r| := by rw [abs_mul, abs_two]
  rw [D_coe, D_coe, dist_circle, ← two]
  refine nearest (m := 2 * m) ?_ (by rw [two]; linarith)
  push_cast
  linarith

/-- Step 2: different points are at some time at least `1/4` apart. -/
theorem become_large {x y : UnitAddCircle} (ne : x ≠ y) :
    ∃ n : ℕ, 1 / 4 ≤ dist (D^[n] x) (D^[n] y) := by
  by_contra no
  push Not at no
  have grow (n : ℕ) : dist (D^[n] x) (D^[n] y) = 2 ^ n * dist x y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', doubles _ _ (no n).le, ih]
      ring
  have pos : 0 < dist x y := dist_pos.mpr ne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / 4 / dist x y) (one_lt_two : (1 : ℝ) < 2)
  have := no n
  rw [grow n] at this
  rw [div_lt_iff₀ pos] at hn
  linarith

/-- Near every point of the circle there is another one. -/
theorem neighbour (x : UnitAddCircle) {ε : ℝ} (ε0 : 0 < ε) : ∃ y, y ≠ x ∧ dist x y < ε := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : |δ| ≤ 1 / 2 := by rw [abs_of_pos δ0]; exact min_le_right _ _
  have d : dist x (x + (δ : UnitAddCircle)) = δ := by
    rw [dist_self_add_right, UnitAddCircle.norm_eq,
      nearest (m := 0) (s := δ) (by simp) δ1, abs_of_pos δ0]
  refine ⟨x + (δ : UnitAddCircle), fun e => ?_, ?_⟩
  · rw [e, dist_self] at d
    linarith
  · rw [d]
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith

/-- Step 2, second half: doubling depends sensitively on the start, with `c = 1/4`. -/
theorem sensitive : Sensitive D := by
  refine ⟨1 / 4, by norm_num, fun x ε ε0 => ?_⟩
  obtain ⟨y, ne, near⟩ := neighbour x ε0
  exact ⟨y, near, become_large ne.symm⟩

/-- Step 3: the fraction `k/2^m`, with `k` an integer nearest to `2^m x`. -/
theorem ends_at_zero (x : ℝ) (m : ℕ) :
    dist (x : UnitAddCircle) ((round (2 ^ m * x) / 2 ^ m : ℝ) : UnitAddCircle)
      ≤ 1 / 2 ^ (m + 1) ∧
    D^[m] ((round (2 ^ m * x) / 2 ^ m : ℝ) : UnitAddCircle) = 0 := by
  have p : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · have near := abs_sub_round (2 ^ m * x)
    set k := round (2 ^ m * x)
    have e : x - k / 2 ^ m = (2 ^ m * x - k) / 2 ^ m := by field_simp
    rw [dist_circle]
    calc _ ≤ |x - k / 2 ^ m - (0 : ℤ)| := round_le _ 0
      _ = |2 ^ m * x - k| / 2 ^ m := by rw [Int.cast_zero, sub_zero, e, abs_div, abs_of_pos p]
      _ ≤ 1 / 2 / 2 ^ m := by gcongr
      _ = 1 / 2 ^ (m + 1) := by rw [pow_succ]; field_simp
  · rw [D_iterate, mul_div_cancel₀ _ p.ne']
    exact AddCircle.coe_eq_zero_iff _ |>.mpr ⟨round (2 ^ m * x), by simp⟩

/-- `top.orbits.doubling-separates.proof`: the distance `d` on `ℝ/ℤ`, and the parts (a), (b) with
sensitive dependence, and (c). -/
theorem doubling_separates :
    (∀ x y : ℝ, dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y - round (x - y)|) ∧
    (∀ x y : UnitAddCircle, 0 ≤ dist x y ∧ dist x y ≤ 1 / 2) ∧
    (∀ x y : UnitAddCircle, dist x y ≤ 1 / 4 → dist (D x) (D y) = 2 * dist x y) ∧
    (∀ x y : UnitAddCircle, x ≠ y → ∃ n : ℕ, 1 / 4 ≤ dist (D^[n] x) (D^[n] y)) ∧
    Sensitive D ∧
    (∀ (x : UnitAddCircle) (m : ℕ), ∃ y, dist x y ≤ 1 / 2 ^ (m + 1) ∧ D^[m] y = 0) := by
  refine ⟨dist_circle, fun x y => ⟨dist_nonneg, ?_⟩, doubles, fun _ _ => become_large, sensitive,
    fun x m => ?_⟩
  · induction x using QuotientAddGroup.induction_on with | H x => ?_
    induction y using QuotientAddGroup.induction_on with | H y => ?_
    exact (dist_circle x y).trans_le (abs_sub_round _)
  · induction x using QuotientAddGroup.induction_on with | H x => ?_
    exact ⟨_, ends_at_zero x m⟩

end Arche.Lessons.Next.N14Orbits.DoublingSeparates
