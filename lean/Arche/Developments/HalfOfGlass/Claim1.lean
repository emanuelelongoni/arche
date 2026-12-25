import Arche.Lessons.ProjectivePlanes.Moulton
import Arche.Lessons.ProjectivePlanes.Completion

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.projective.moulton.half-of-glass`, stated in the opening
and in the section "Is this still a plane?".

The glass plane is the plane of the certificate of `geo.projective.moulton`: the points are the pairs
of real numbers, `(none, c)` is the vertical line `x = c`, and `(some m, b)` is the line that has the
slope `m` where there is no glass and enters the glass at the height `b`. `Inc p l` says that the
point `p` lies on the line `l`, `g m x` is the change of height from `0` to `x`, and `Apart l k` says
that `l` and `k` have no common point.
-/

namespace Arche.Developments.HalfOfGlass.Claim1

open Arche.Lessons.ProjectivePlanes
open Arche.Lessons.ProjectivePlanes.Moulton (Pt Line Inc g bend Apart)

/-- The width of the way from `x₁` to `x₂` outside the glass, that is, of its part with `x ≤ 0`. -/
noncomputable def outside (x₁ x₂ : ℝ) : ℝ := min x₂ 0 - min x₁ 0

/-- The width of the way from `x₁` to `x₂` inside the glass, that is, of its part with `x ≥ 0`. -/
noncomputable def inside (x₁ x₂ : ℝ) : ℝ := max x₂ 0 - max x₁ 0

/-- The function `g_m` of the atom: a falling line is twice as steep in the glass. -/
theorem g_eq (m x : ℝ) : g m x = if 0 ≤ m ∨ x ≤ 0 then m * x else 2 * m * x := by
  unfold g bend
  split_ifs <;> first | rfl | (exfalso; grind)

theorem widths {x₁ x₂ : ℝ} (h : x₁ < x₂) :
    0 ≤ outside x₁ x₂ ∧ 0 ≤ inside x₁ x₂ ∧ outside x₁ x₂ + inside x₁ x₂ = x₂ - x₁ := by
  unfold outside inside
  refine ⟨sub_nonneg.2 (min_le_min_right 0 h.le), sub_nonneg.2 (max_le_max_right 0 h.le), ?_⟩
  linarith [min_add_max x₁ 0, min_add_max x₂ 0]

theorem g_split (m x : ℝ) : g m x = m * min x 0 + bend m * max x 0 := by
  unfold g
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right (not_le.1 h).le, max_eq_left (not_le.1 h).le]; ring

theorem change (m x₁ x₂ : ℝ) :
    g m x₂ - g m x₁ = m * outside x₁ x₂ + bend m * inside x₁ x₂ := by
  rw [g_split, g_split, outside, inside]; ring

theorem bend_lt {m k : ℝ} (h : m < k) : bend m < bend k := by
  unfold bend; split_ifs <;> linarith

theorem change_strictMono {x₁ x₂ : ℝ} (h : x₁ < x₂) :
    StrictMono fun m => g m x₂ - g m x₁ := by
  intro m k hmk
  obtain ⟨h1, h2, h3⟩ := widths h
  have hb := bend_lt hmk
  simp only [change]
  rcases h1.eq_or_lt with h0 | h0
  · have : 0 < inside x₁ x₂ := by linarith
    nlinarith
  · nlinarith

/-- Two lines with different slopes, or a vertical line and another one, have exactly one common
point. -/
theorem meet_once {l k : Line} (h : l.1 ≠ k.1) : ∃! p, Inc p l ∧ Inc p k := by
  have h1 : ¬ Apart l k := fun d => h (Moulton.same l k d)
  unfold Apart at h1
  push Not at h1
  obtain ⟨p, hp, hp'⟩ := h1
  refine ⟨p, ⟨hp, hp'⟩, fun q hq => ?_⟩
  by_contra hne
  exact h (congrArg Prod.fst ((Moulton.join q p hne).unique ⟨hq.1, hp⟩ ⟨hq.2, hp'⟩))

theorem same_slope {l k : Line} (h : l.1 = k.1) : l = k ∨ Apart l k := by
  obtain ⟨m, b⟩ := l
  obtain ⟨m', d⟩ := k
  obtain rfl : m = m' := h
  by_cases hb : b = d
  · exact Or.inl (by rw [hb])
  · refine Or.inr fun p hp hp' => hb ?_
    cases m with
    | none => exact hp.symm.trans hp'
    | some m => exact add_right_cancel (hp.symm.trans hp')

/-- Through a point outside a line there is exactly one line that does not meet it. -/
theorem play : Completion.Play Inc := fun l p h => Moulton.parallel p l h

/-- The claim `m1`. -/
theorem certificate :
    -- the lines: the vertical ones, and the graphs with the height `b + g_m(x)`
    ((∀ (p : Pt) (c : ℝ), Inc p (none, c) ↔ p.1 = c) ∧
      (∀ (p : Pt) (m b : ℝ), Inc p (some m, b) ↔ p.2 = b + g m p.1) ∧
      ∀ m x : ℝ, g m x = if 0 ≤ m ∨ x ≤ 0 then m * x else 2 * m * x) ∧
    -- the line through `(-1, 2)` and `(1, -1)` has `m = -1` and `b = 1` and contains `(0, 1)`
    ((∀ l : Line, Inc (-1, 2) l ∧ Inc (1, -1) l ↔ l = (some (-1), 1)) ∧
      Inc (0, 1) (some (-1), 1)) ∧
    -- the change of height between `x₁ < x₂` as a function of `m`
    (∀ x₁ x₂ : ℝ, x₁ < x₂ →
      (StrictMono fun m => g m x₂ - g m x₁) ∧ (Function.Surjective fun m => g m x₂ - g m x₁) ∧
      -- the two widths: they are not negative, and together they are the whole way
      0 ≤ outside x₁ x₂ ∧ 0 ≤ inside x₁ x₂ ∧ outside x₁ x₂ + inside x₁ x₂ = x₂ - x₁ ∧
      (∀ m, 0 ≤ m → g m x₂ - g m x₁ = m * (outside x₁ x₂ + inside x₁ x₂)) ∧
      ∀ m, m < 0 → g m x₂ - g m x₁ = m * (outside x₁ x₂ + 2 * inside x₁ x₂)) ∧
    -- for `m < k` the difference of the heights grows at a steady rate on each side of the axis
    (∀ m k : ℝ, m < k → ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧
      (∀ x ≤ 0, g k x - g m x = r * x) ∧ ∀ x, 0 ≤ x → g k x - g m x = r' * x) ∧
    -- two lines with the same `m`, or two vertical lines, are equal or disjoint
    (∀ l k : Line, l.1 = k.1 → l = k ∨ Apart l k) ∧
    -- two lines with different `m`, or a vertical line and another one, have one common point
    (∀ l k : Line, l.1 ≠ k.1 → ∃! p, Inc p l ∧ Inc p k) ∧
    -- the glass plane is an affine plane
    ((∀ p q : Pt, p ≠ q → ∃! l, Inc p l ∧ Inc q l) ∧
      (∀ (p : Pt) (l : Line), ¬ Inc p l → ∃! k, Inc p k ∧ Apart k l) ∧
      ¬ ∃ l, Inc (0, 0) l ∧ Inc (1, 0) l ∧ Inc (0, 1) l) ∧
    -- with one point at infinity for each class of parallel lines, and one line of these points,
    -- two points have one line and two lines have one point
    ((∀ p q, p ≠ q → ∃! l, Completion.inc play p l ∧ Completion.inc play q l) ∧
      ∀ l k, l ≠ k → ∃! p, Completion.inc play p l ∧ Completion.inc play p k) := by
  refine ⟨⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, g_eq⟩, ⟨fun l => ?_, ?_⟩,
    fun x₁ x₂ h => ⟨change_strictMono h, fun y => (Moulton.slope x₁ x₂ y h).exists, (widths h).1,
      (widths h).2.1, (widths h).2.2, fun m hm => ?_, fun m hm => ?_⟩,
    fun m k h => ⟨k - m, bend k - bend m, sub_pos.2 h, sub_pos.2 (bend_lt h), fun x hx => ?_,
      fun x hx => ?_⟩,
    fun _ _ => same_slope, fun _ _ => meet_once,
    ⟨Moulton.join, Moulton.parallel, Moulton.triangle⟩,
    Completion.joins play Moulton.join, Completion.meets play Moulton.join⟩
  · have h0 : Inc (-1, 2) (some (-1), 1) ∧ Inc (1, -1) (some (-1), 1) := by
      norm_num [Inc, g, bend]
    exact ⟨fun h => (Moulton.join (-1, 2) (1, -1) (by norm_num)).unique h h0, fun h => h ▸ h0⟩
  · norm_num [Inc, g]
  · rw [change, bend, ite_eq_right (not_lt.2 hm)]; ring
  · rw [change, bend, ite_eq_left hm]; ring
  · rw [g_split, g_split, min_eq_left hx, max_eq_right hx]; ring
  · rw [g_split, g_split, min_eq_right hx, max_eq_left hx]; ring

end Arche.Developments.HalfOfGlass.Claim1
