import Arche.Lessons.Physics.Frames
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.BelowDecks

open Arche.Lessons.Physics.Frames

/-!
Certificates for the drills of
`library/drills/dev.phys.observers.free-fall.below-decks.yaml`.
-/

section Agree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The path `x` as the second observer finds it: the event `(t, x t)` becomes `(t, x t + t w + b)`.
Both use the same clock. -/
def seen (w b : V) (x : ℝ → V) (t : ℝ) : V := x t + t • w + b

/-- A statement `S` about two bodies with the paths `x 0` and `x 1` is one on which the observers always
agree if it is true for the one exactly when it is true for the other, for all `w`, `b` and all paths
with a velocity at every time. -/
def AlwaysAgree (S : (Fin 2 → ℝ → V) → Prop) : Prop :=
  ∀ (w b : V) (x : Fin 2 → ℝ → V), (∀ i, Differentiable ℝ (x i)) →
    (S x ↔ S fun i => seen w b (x i))

/-- The description of the second observer is the steady change `[0, w, b]` of the atom. -/
theorem seen_events (w b : V) (x : ℝ → V) : change 0 w b '' events x = events (seen w b x) := by
  rw [image_events]
  congr 1
  funext t
  simp [newPath, seen]

theorem seen_deriv (w b : V) {x : ℝ → V} (hx : Differentiable ℝ x) (t : ℝ) :
    deriv (seen w b x) t = deriv x t + w := by
  have h : seen w b x = newPath 0 w b x := by funext t; simp [newPath, seen]
  rw [h, (newPath_hasDerivAt hx 0 w b t).deriv, sub_zero]

/-- The uniform motion through `0` with the velocity `v`. -/
theorem smul_deriv (v : V) (t : ℝ) : HasDerivAt (fun t : ℝ => t • v) v t := by
  simpa using (hasDerivAt_id t).smul_const v

/-- A fall along `c`, with a steady motion `w` to the side, does not stay on a line. -/
theorem curve {c w : V} (h : LinearIndependent ℝ ![c, w]) :
    ¬ Collinear ℝ (Set.range fun t : ℝ => t ^ 2 • c + t • w) := by
  intro hc
  have h0 : (0 : V) ∈ Set.range fun t : ℝ => t ^ 2 • c + t • w := ⟨0, by simp⟩
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem h0).1 hc
  obtain ⟨r, hr⟩ := hd _ ⟨1, rfl⟩
  obtain ⟨s, hs⟩ := hd _ ⟨-1, rfl⟩
  simp only [vadd_eq_add, add_zero] at hr hs
  have key : (s - r) • c + (s + r) • w = 0 := by
    have e1 : s • ((1 : ℝ) ^ 2 • c + (1 : ℝ) • w) = r • (((-1 : ℝ)) ^ 2 • c + (-1 : ℝ) • w) := by
      rw [hr, hs, smul_comm]
    have e2 := sub_eq_zero.2 e1
    rw [← e2]; module
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ key
  have hr0 : r = 0 := by linarith
  rw [hr0, zero_smul] at hr
  have h3 := (LinearIndependent.pair_iff.1 h (1 ^ 2) 1 hr).2
  exact one_ne_zero h3

/-- Drill `dev.phys.observers.free-fall.below-decks/on-what-they-agree`, in a real normed space with two
independent directions, such as a plane or the space.
Options 1, 2, 4 are statements on which the observers always agree: two bodies are at one place at the
time `t`; they are seven metres apart at the time `t`; the velocity changes by `d` between the times `t`
and `t'`.
Options 0, 3, 5 are not: a body is at one place at two different times; one body is faster than the
other; the path lies on a straight line.
Then the reasons: for two events the time between them is the same, and the shifts differ by `(t' - t) w`,
so not at all if the times are equal, and always if `t' ≠ t` and `w ≠ 0`; of the velocities `1` and `2`
the first becomes the faster one if `-4` is added; and a ball that falls along `c` on a straight line
flies in a curve for an observer who adds a velocity `w` in another direction. -/
theorem on_what_they_agree (hV : ∃ c w : V, LinearIndependent ℝ ![c, w]) :
    ((∀ t t' : ℝ, t ≠ t' → ¬ AlwaysAgree fun x : Fin 2 → ℝ → V => x 0 t = x 0 t') ∧
      (∀ t : ℝ, AlwaysAgree fun x : Fin 2 → ℝ → V => x 0 t = x 1 t) ∧
      (∀ t : ℝ, AlwaysAgree fun x : Fin 2 → ℝ → V => ‖x 0 t - x 1 t‖ = 7) ∧
      (∀ t : ℝ, ¬ AlwaysAgree fun x : Fin 2 → ℝ → V => ‖deriv (x 1) t‖ < ‖deriv (x 0) t‖) ∧
      (∀ (t t' : ℝ) (d : V),
        AlwaysAgree fun x : Fin 2 → ℝ → V => deriv (x 0) t' - deriv (x 0) t = d) ∧
      ¬ AlwaysAgree fun x : Fin 2 → ℝ → V => Collinear ℝ (Set.range (x 0))) ∧
    (∀ (w b x x' : V) (t t' : ℝ),
      (change 0 w b (t', x')).1 - (change 0 w b (t, x)).1 = t' - t ∧
      (change 0 w b (t', x')).2 - (change 0 w b (t, x)).2 = x' - x + (t' - t) • w ∧
      (t' ≠ t → w ≠ 0 →
        (change 0 w b (t', x')).2 - (change 0 w b (t, x)).2 ≠ x' - x)) ∧
    ((1 : ℝ) + -4 = -3 ∧ (2 : ℝ) + -4 = -2 ∧ |(1 : ℝ)| < |2| ∧ |(-2 : ℝ)| < |-3|) ∧
    (∀ c w : V, LinearIndependent ℝ ![c, w] →
      Collinear ℝ (Set.range fun t : ℝ => t ^ 2 • c) ∧
        ¬ Collinear ℝ (Set.range (seen w 0 fun t : ℝ => t ^ 2 • c))) := by
  obtain ⟨c, w, hcw⟩ := hV
  have hw : w ≠ 0 := by simpa using hcw.ne_zero 1
  have line : ∀ c : V, Collinear ℝ (Set.range fun t : ℝ => t ^ 2 • c) := fun c =>
    (collinear_iff_of_mem (s := Set.range fun t : ℝ => t ^ 2 • c) (p₀ := (0 : V))
      ⟨(0 : ℝ), by simp⟩).2
      ⟨c, by rintro _ ⟨t, rfl⟩; exact ⟨t ^ 2, by simp⟩⟩
  have bent : ∀ c w : V, LinearIndependent ℝ ![c, w] →
      ¬ Collinear ℝ (Set.range (seen w 0 fun t : ℝ => t ^ 2 • c)) := by
    intro c w h
    have e : (seen w 0 fun t : ℝ => t ^ 2 • c) = fun t : ℝ => t ^ 2 • c + t • w := by
      funext t; simp [seen]
    rw [e]
    exact curve h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by norm_num [abs_of_pos, abs_of_neg],
    fun c w h => ⟨line c, bent c w h⟩⟩
  · intro t t' ht h
    have h1 := (h w 0 (fun _ _ => 0) fun _ => differentiable_const _).1 rfl
    simp only [seen, zero_add, add_zero] at h1
    exact ht (smul_left_injective ℝ hw h1)
  · intro t w b x _
    simp [seen]
  · intro t w b x _
    simp only [seen]
    rw [show x 0 t + t • w + b - (x 1 t + t • w + b) = x 0 t - x 1 t by abel]
  · intro t h
    -- the velocities `2 w` and `w`; the other observer adds `-4 w`
    have hd : ∀ i : Fin 2, Differentiable ℝ ((![fun t => t • ((2 : ℝ) • w), fun t => t • w] :
        Fin 2 → ℝ → V) i) := by
      intro i
      fin_cases i
      · exact fun t => (smul_deriv _ t).differentiableAt
      · exact fun t => (smul_deriv _ t).differentiableAt
    have h1 := h ((-4 : ℝ) • w) 0 _ hd
    simp only [seen_deriv _ _ (hd _)] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (smul_deriv _ t).deriv] at h1
    have e1 : w + (-4 : ℝ) • w = (-3 : ℝ) • w := by module
    have e2 : (2 : ℝ) • w + (-4 : ℝ) • w = (-2 : ℝ) • w := by module
    rw [e1, e2, norm_smul, norm_smul, norm_smul] at h1
    have hp := norm_pos_iff.2 hw
    norm_num at h1
    exact absurd (h1.1 (by linarith)) (by linarith)
  · intro t t' d w b x hx
    simp only [seen_deriv w b (hx 0), add_sub_add_right_eq_sub]
  · intro h
    refine bent c w hcw ((h w 0 (fun _ t => t ^ 2 • c) fun _ => ?_).1 (line c))
    exact (differentiable_id.pow 2).smul_const c
  · intro w b x x' t t'
    have h := change_sub 0 w b t t' x x'
    have h2 := congrArg Prod.snd h
    refine ⟨congrArg Prod.fst h, h2, fun ht hw => ?_⟩
    rw [Prod.snd_sub] at h2
    rw [h2]
    simpa [sub_eq_zero] using And.intro ht hw

end Agree

/-- Drill `dev.phys.observers.free-fall.below-decks/three-parts`. The way `s` is proportional to the
square of the time, and `s 1 = 5`. The lift is at `L t` for `t ≥ 2`; it passes the stone at the time `2`
and keeps the velocity that the stone has at this moment. The four ways are `20`, `20`, `5`, `45`.
Then the reasons: the way is `5 t²`, the velocity `10 t`, and from the lift the stone falls in the time
`h` as it did in its first time `h`. -/
theorem three_parts (s L : ℝ → ℝ) (hs : ∃ k : ℝ, ∀ t, 0 ≤ t → s t = k * t ^ 2) (h1 : s 1 = 5)
    (hL : ∀ t, 2 ≤ t → L t = s 2 + (t - 2) * deriv s 2) :
    (s 2 - s 0 = 20 ∧ L 3 - L 2 = 20 ∧ (s 3 - L 3) - (s 2 - L 2) = 5 ∧ s 3 - s 0 = 45) ∧
    (∀ t, 0 ≤ t → s t = 5 * t ^ 2) ∧ (∀ t, 0 < t → HasDerivAt s (10 * t) t) ∧
    (∀ h, 0 ≤ h → s (2 + h) - L (2 + h) = s h) ∧
    (20 + 20 + 5 = (45 : ℝ) ∧ (45 : ℝ) = 5 * 3 ^ 2) := by
  obtain ⟨k, hk⟩ := hs
  have k5 : k = 5 := by have := hk 1 zero_le_one; rw [h1] at this; linarith
  subst k5
  have hd : ∀ t, 0 < t → HasDerivAt s (10 * t) t := by
    intro t ht
    have h : HasDerivAt (fun t : ℝ => 5 * t ^ 2) (10 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 5 using 1
      norm_num; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu using hk u hu.le
  have d2 : deriv s 2 = 20 := by rw [(hd 2 two_pos).deriv]; norm_num
  rw [d2, hk 2 (by norm_num)] at hL
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hk, hd, fun h hh => ?_, by norm_num⟩
  · rw [hk 2 (by norm_num), hk 0 le_rfl]; norm_num
  · rw [hL 3 (by norm_num), hL 2 le_rfl]; norm_num
  · rw [hL 3 (by norm_num), hL 2 le_rfl, hk 2 (by norm_num), hk 3 (by norm_num)]; norm_num
  · rw [hk 3 (by norm_num), hk 0 le_rfl]; norm_num
  · rw [hL _ (by linarith), hk _ (by linarith), hk h hh]; ring

end Arche.Drills.Items.BelowDecks
