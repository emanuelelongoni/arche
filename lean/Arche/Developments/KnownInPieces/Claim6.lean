import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim6

/-!
Certificate for the claim `m6` of `dev.set.maps.by-parts.known-in-pieces`, the problem "From near to
everywhere". The window at the integer `n` is the open interval from `n - 1` to `n + 1`.
-/

open Function

/-- The window at `n`. -/
abbrev window (n : ℤ) : Set ℝ := Set.Ioo ((n : ℝ) - 1) (n + 1)

/-- Two points less than `1` apart lie in one window: take the smallest integer `n` with `u ≤ n`. -/
theorem near {f : ℝ → ℝ} (h : ∀ n : ℤ, StrictMonoOn f (window n)) {u v : ℝ} (huv : u < v)
    (hv : v - u < 1) : f u < f v := by
  have h1 := Int.ceil_lt_add_one u
  have h2 := Int.le_ceil u
  exact h ⌈u⌉ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ huv

/-- The comparison is passed on in steps of `1 / 2`. -/
theorem chain {f : ℝ → ℝ} (h : ∀ n : ℤ, StrictMonoOn f (window n)) (m : ℕ) :
    ∀ x y : ℝ, x < y → y - x < (m + 1) / 2 → f x < f y := by
  induction m with
  | zero =>
    intro x y hxy hy
    norm_num at hy
    exact near h hxy (by linarith)
  | succ m ih =>
    intro x y hxy hy
    push_cast at hy
    by_cases hs : y - x < 1
    · exact near h hxy hs
    · exact (ih x (y - 1 / 2) (by linarith) (by linarith)).trans
        (near h (by linarith) (by linarith))

theorem everywhere {f : ℝ → ℝ} (h : ∀ n : ℤ, StrictMonoOn f (window n)) : StrictMono f := by
  intro x y hxy
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (y - x))
  exact chain h m x y hxy (by linarith)

/-- The function of the second part, whose values repeat after the distance `4`. -/
noncomputable def saw (x : ℝ) : ℝ := x - 4 * ⌊x / 4⌋

/-- `saw x = x - 4 k` for the integer `k` with `4 k ≤ x < 4 k + 4`. -/
theorem saw_eq {x : ℝ} {k : ℤ} (h1 : 4 * (k : ℝ) ≤ x) (h2 : x < 4 * k + 4) :
    saw x = x - 4 * k := by
  have : ⌊x / 4⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [saw, this]

theorem saw_eq_iff (x y : ℝ) : saw x = saw y ↔ ∃ k : ℤ, x - y = 4 * k := by
  constructor
  · intro h
    refine ⟨⌊x / 4⌋ - ⌊y / 4⌋, ?_⟩
    unfold saw at h
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    have h1 := Int.floor_le (y / 4)
    have h2 := Int.lt_floor_add_one (y / 4)
    rw [saw_eq (x := x) (k := ⌊y / 4⌋ + k) (by push_cast; linarith) (by push_cast; linarith), saw]
    push_cast
    linarith

/-- Two points of a window are less than `2` apart. -/
theorem saw_injOn (n : ℤ) : Set.InjOn saw (window n) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ e
  obtain ⟨k, hk⟩ := (saw_eq_iff x y).1 e
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  obtain rfl : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [Int.cast_zero, mul_zero] at hk
  exact sub_eq_zero.1 hk

/-- The claim `m6`. -/
theorem certificate :
    -- strictly increasing in every window, hence strictly increasing
    (∀ f : ℝ → ℝ,
      (∀ n : ℤ, ∀ x ∈ Set.Ioo ((n : ℝ) - 1) (n + 1), ∀ y ∈ Set.Ioo ((n : ℝ) - 1) (n + 1),
        x < y → f x < f y) → ∀ x y, x < y → f x < f y) ∧
    -- injective in every window, and not injective
    (∃ f : ℝ → ℝ, (∀ x, f x = x - 4 * ⌊x / 4⌋) ∧
      (∀ (x : ℝ) (k : ℤ), 4 * (k : ℝ) ≤ x → x < 4 * k + 4 → f x = x - 4 * k) ∧
      (∀ n : ℤ, Set.InjOn f (Set.Ioo ((n : ℝ) - 1) (n + 1))) ∧
      (∀ x y, f x = f y ↔ ∃ k : ℤ, x - y = 4 * k) ∧ f 0 = f 4 ∧ ¬ Injective f) ∧
    -- `f x = x` is bounded in every window, and not bounded
    (∀ n : ℤ, ∀ x ∈ Set.Ioo ((n : ℝ) - 1) (n + 1), |x| ≤ |(n : ℝ)| + 1) ∧
    ¬ ∃ M : ℝ, ∀ x : ℝ, |x| ≤ M := by
  have e : saw 0 = saw 4 := (saw_eq_iff 0 4).2 ⟨-1, by norm_num⟩
  refine ⟨fun f h x y hxy => everywhere (fun n x hx y hy => h n x hx y hy) hxy,
    ⟨saw, fun _ => rfl, fun _ _ => saw_eq, saw_injOn, saw_eq_iff, e,
      fun h => by simpa using h e⟩, ?_, ?_⟩
  · rintro n x ⟨h1, h2⟩
    have h3 := le_abs_self (n : ℝ)
    have h4 := neg_abs_le (n : ℝ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro ⟨M, hM⟩
    have h1 := hM (M + 1)
    have h2 := le_abs_self (M + 1)
    linarith

end Arche.Developments.KnownInPieces.Claim6
