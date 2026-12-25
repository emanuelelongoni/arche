import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
opening and in the section "Somebody moves least".
-/

/-- The step `x + 1/x`. -/
noncomputable def T (x : ℝ) : ℝ := x + 1 / x

/-- The claim `m2`. `Set.Ici 1` is the set of the real numbers `x ≥ 1`. -/
theorem certificate :
    (∀ x ∈ Set.Ici (1 : ℝ), T x ∈ Set.Ici (1 : ℝ)) ∧
    (∀ x ∈ Set.Ici (1 : ℝ), ∀ y ∈ Set.Ici (1 : ℝ), x ≠ y → |T x - T y| < |x - y|) ∧
    -- the move
    (∀ x ∈ Set.Ici (1 : ℝ), |x - T x| = 1 / x) ∧
    -- its greatest lower bound is 0, and it has no least value
    IsGLB ((fun x => |x - T x|) '' Set.Ici 1) 0 ∧
    (¬ ∃ p ∈ Set.Ici (1 : ℝ), ∀ x ∈ Set.Ici (1 : ℝ), |p - T p| ≤ |x - T x|) ∧
    ∀ x ∈ Set.Ici (1 : ℝ), T x ≠ x := by
  have pos {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) : 0 < x := lt_of_lt_of_le one_pos hx
  have move : ∀ x ∈ Set.Ici (1 : ℝ), |x - T x| = 1 / x := by
    intro x hx
    have := pos hx
    rw [T, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, move, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have := one_div_pos.2 (pos hx)
    have h : (1 : ℝ) ≤ x := hx
    change 1 ≤ x + 1 / x
    linarith
  · intro x hx y hy hxy
    have px := pos hx
    have py := pos hy
    have h1 : (1 : ℝ) ≤ x := hx
    have h2 : (1 : ℝ) ≤ y := hy
    have h : 1 < x * y := by rcases lt_or_gt_of_ne hxy with h | h <;> nlinarith
    have e : T x - T y = (x - y) * (1 - 1 / (x * y)) := by unfold T; field_simp; ring
    have a : 1 / (x * y) < 1 := (div_lt_one (by linarith)).2 h
    have b : 0 < 1 / (x * y) := by positivity
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < 1 - 1 / (x * y))]
    exact mul_lt_of_lt_one_right (abs_pos.2 (sub_ne_zero.2 hxy)) (by linarith)
  · rintro _ ⟨x, -, rfl⟩
    exact abs_nonneg _
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have mem : (n : ℝ) + 1 ∈ Set.Ici (1 : ℝ) := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      change (1 : ℝ) ≤ n + 1
      linarith
    have := hb ⟨_, mem, rfl⟩
    simp only [move _ mem] at this
    linarith
  · rintro ⟨p, hp, h⟩
    have pp := pos hp
    have mem : p + 1 ∈ Set.Ici (1 : ℝ) := by
      change 1 ≤ p + 1
      linarith
    have := h _ mem
    rw [move p hp, move _ mem] at this
    exact absurd this (one_div_lt_one_div_of_lt pp (by linarith)).not_ge
  · intro x hx e
    have := one_div_pos.2 (pos hx)
    unfold T at e
    linarith

end Arche.Developments.WhatFixedPointsKnow.Claim2
