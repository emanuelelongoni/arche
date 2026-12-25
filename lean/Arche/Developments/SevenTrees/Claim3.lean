import Arche.Lessons.First.G1Affine.Averages
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SevenTrees.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.motions.isometry.seven-trees`, stated in the pause on the
king.

The board is the infinite one, with the fields `ℤ × ℤ`. On `ℝ × ℝ` Mathlib's length is already the
larger one of `|a|` and `|b|`; the certificate states this first.
-/

open Arche.Lessons.First.G1Affine.Averages (IsAffine)

/-- The graph of king moves: two different fields are joined if each coordinate differs by at
most 1. -/
def king : SimpleGraph (ℤ × ℤ) where
  Adj p q := p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A way of the king with `n` moves changes each coordinate by at most `n`. -/
theorem le_length {p q : ℤ × ℤ} (w : king.Walk p q) :
    max (p.1 - q.1).natAbs (p.2 - q.2).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have h1 := abs_le.1 h.2.1
    have h2 := abs_le.1 h.2.2
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- One step towards 0 in one coordinate. -/
theorem step (x : ℤ) (n : ℕ) (h : x.natAbs ≤ n + 1) :
    ∃ d : ℤ, |d| ≤ 1 ∧ (x - d).natAbs ≤ n ∧ (d = 0 → x = 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact ⟨-1, by norm_num, by omega, by omega⟩
  · exact ⟨0, by norm_num, by simp, fun _ => rfl⟩
  · exact ⟨1, by norm_num, by omega, by omega⟩

/-- If both coordinates differ by at most `n`, then `n` moves are enough. -/
theorem exists_walk (n : ℕ) : ∀ p q : ℤ × ℤ, (p.1 - q.1).natAbs ≤ n → (p.2 - q.2).natAbs ≤ n →
    ∃ w : king.Walk p q, w.length ≤ n := by
  induction n with
  | zero =>
    intro p q h1 h2
    obtain rfl : p = q := Prod.ext (by omega) (by omega)
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    intro p q h1 h2
    by_cases hpq : p = q
    · subst hpq; exact ⟨.nil, Nat.zero_le _⟩
    obtain ⟨d, hd, hd', hd0⟩ := step _ n h1
    obtain ⟨e, he, he', he0⟩ := step _ n h2
    obtain ⟨w, hw⟩ := ih (p.1 - d, p.2 - e) q (by dsimp only; rwa [sub_right_comm])
      (by dsimp only; rwa [sub_right_comm])
    have hadj : king.Adj p (p.1 - d, p.2 - e) := by
      refine ⟨fun h => hpq ?_, by simpa using hd, by simpa using he⟩
      have h3 := congrArg Prod.fst h
      have h4 := congrArg Prod.snd h
      dsimp only at h3 h4
      have := hd0 (by omega)
      have := he0 (by omega)
      exact Prod.ext (by omega) (by omega)
    exact ⟨.cons hadj w, by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- The distance of two fields in the graph of king moves. -/
theorem dist_king (p q : ℤ × ℤ) :
    king.Reachable p q ∧ king.dist p q = max (p.1 - q.1).natAbs (p.2 - q.2).natAbs := by
  obtain ⟨w, hw⟩ := exists_walk _ p q (le_max_left _ _) (le_max_right _ _)
  refine ⟨w.reachable, le_antisymm ((SimpleGraph.dist_le w).trans hw) ?_⟩
  obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
  exact hw' ▸ le_length w'

/-- The road `f(t) = (t, |t|)`. -/
def road (t : ℝ) : ℝ × ℝ := (t, |t|)

theorem dist_road (s t : ℝ) : dist (road s) (road t) = |s - t| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_eq_left (abs_abs_sub_abs_le_abs_sub s t)

theorem road_not_affine : ¬ IsAffine (V := ℝ) (W := ℝ × ℝ) ℝ road := by
  rintro ⟨L, hL⟩
  have h1 := congrArg Prod.snd (hL 0 1)
  have h2 := congrArg Prod.snd (hL 0 (-1))
  rw [map_neg] at h2
  simp only [road, vadd_eq_add, Prod.snd_add, Prod.snd_neg, add_zero, abs_zero, abs_neg,
    abs_one] at h1 h2
  linarith

/-- The claim `m3`. -/
theorem certificate :
    -- the king comes from `(0, 0)` to `(a, b)` with `max(|a|, |b|)` moves and not with fewer: this
    -- is the distance in the graph of king moves
    (∀ a b : ℤ, king.Reachable (0, 0) (a, b) ∧
      (king.dist (0, 0) (a, b) : ℤ) = max |a| |b| ∧
      (∃ w : king.Walk (0, 0) (a, b), (w.length : ℤ) = max |a| |b|) ∧
      ∀ w : king.Walk (0, 0) (a, b), max |a| |b| ≤ (w.length : ℤ)) ∧
    -- the length on `ℝ²` is `max(|a|, |b|)`, and the distance is the length of the difference
    (∀ a b : ℝ, ‖(a, b)‖ = max |a| |b|) ∧ (∀ p q : ℝ × ℝ, dist p q = ‖p - q‖) ∧
    -- `f(t) = (t, |t|)` keeps all distances
    (∀ s t : ℝ, |(|s| - |t|)| ≤ |s - t|) ∧ (∀ s t : ℝ, dist (road s) (road t) = dist s t) ∧
    -- it is not affine: there is no linear `L` with `f(t + v) = f(t) + L(v)` for all `t` and `v`
    (¬ ∃ L : ℝ →ₗ[ℝ] ℝ × ℝ, ∀ t v : ℝ, road (t + v) = road t + L v) ∧
    -- `(0, 0)`, `(0, 1)`, `(0, 2)` have the distance 1 from `(-1, 1)` and from `(1, 1)`, and these
    -- two have the distance 2
    (∀ c ∈ ({0, 1, 2} : Set ℝ),
      dist ((-1, 1) : ℝ × ℝ) (0, c) = 1 ∧ dist ((0, c) : ℝ × ℝ) (1, 1) = 1) ∧
    dist ((-1, 1) : ℝ × ℝ) (1, 1) = 2 := by
  have key : ∀ a b : ℤ, ((max (0 - a).natAbs (0 - b).natAbs : ℕ) : ℤ) = max |a| |b| := by
    intro a b
    rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs, zero_sub, zero_sub, abs_neg, abs_neg]
  refine ⟨fun a b => ?_, fun a b => ?_, dist_eq_norm, abs_abs_sub_abs_le_abs_sub, fun s t => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := dist_king (0, 0) (a, b)
    have h3 : (king.dist (0, 0) (a, b) : ℤ) = max |a| |b| := by rw [h2]; exact key a b
    obtain ⟨w, hw⟩ := h1.exists_walk_length_eq_dist
    refine ⟨h1, h3, ⟨w, by rw [hw, h3]⟩, fun w => ?_⟩
    rw [← key]
    exact_mod_cast le_length w
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  · rw [dist_road, Real.dist_eq]
  · rintro ⟨L, hL⟩
    exact road_not_affine ⟨L, fun t v => by
      rw [vadd_eq_add, vadd_eq_add, add_comm v t, hL, add_comm]⟩
  · rintro c (rfl | rfl | rfl) <;> norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]

end Arche.Developments.SevenTrees.Claim3
