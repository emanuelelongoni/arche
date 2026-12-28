import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KilometreNobodyRan.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.cont.universal-chord.kilometre-nobody-ran`, stated in
"What does "no jump" mean?". A function on a set `D` of real numbers is a function `f : ℝ → ℝ` of which
only the values at points of `D` are used.
-/

open Set

/-- The definition of the text: `f`, as a function on `D`, is continuous at `x`. -/
def ContAt (D : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

/-- It says the same as Mathlib's definition. -/
theorem contAt_iff (D : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ContAt D f x ↔ ContinuousWithinAt f D x := by
  rw [Metric.continuousWithinAt_iff]
  rfl

/-- A value above `c` stays above `c` nearby. -/
theorem stays_above {D : Set ℝ} {f : ℝ → ℝ} {x c : ℝ} (h : ContAt D f x) (hc : c < f x) :
    ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → c < f y := by
  obtain ⟨δ, hδ, H⟩ := h (f x - c) (sub_pos.2 hc)
  exact ⟨δ, hδ, fun y hy hd => by linarith [(abs_lt.1 (H y hy hd)).1]⟩

/-- A value below `c` stays below `c` nearby. -/
theorem stays_below {D : Set ℝ} {f : ℝ → ℝ} {x c : ℝ} (h : ContAt D f x) (hc : f x < c) :
    ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → f y < c := by
  obtain ⟨δ, hδ, H⟩ := h (c - f x) (sub_pos.2 hc)
  exact ⟨δ, hδ, fun y hy hd => by linarith [(abs_lt.1 (H y hy hd)).2]⟩

/-- The claim `m3`. -/
theorem certificate (D : Set ℝ) :
    -- the bound on the change gives continuity, and `ε / M` serves at every point
    (∀ (T : ℝ → ℝ) (M : ℝ), 0 < M → (∀ x ∈ D, ∀ y ∈ D, |T y - T x| ≤ M * |y - x|) →
      (∀ x ∈ D, ContAt D T x) ∧
      ∀ ε > 0, 0 < ε / M ∧ ∀ x ∈ D, ∀ y ∈ D, |y - x| < ε / M → |T y - T x| < ε) ∧
    -- a value above `c` stays above `c` nearby, a value below `c` stays below
    (∀ (f : ℝ → ℝ) (x c : ℝ), x ∈ D → ContAt D f x →
      (c < f x → ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → c < f y) ∧
      (f x < c → ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → f y < c)) ∧
    -- the definition of the text is the usual one
    (∀ f : ℝ → ℝ, (∀ x ∈ D, ContAt D f x) ↔ ContinuousOn f D) := by
  refine ⟨fun T M hM h => ?_, fun f x c _ hf => ⟨stays_above hf, stays_below hf⟩,
    fun f => forall₂_congr fun x _ => contAt_iff D f x⟩
  have key : ∀ ε > 0, 0 < ε / M ∧ ∀ x ∈ D, ∀ y ∈ D, |y - x| < ε / M → |T y - T x| < ε := by
    refine fun ε hε => ⟨div_pos hε hM, fun x hx y hy hd => (h x hx y hy).trans_lt ?_⟩
    rw [lt_div_iff₀ hM] at hd
    linarith
  exact ⟨fun x hx ε hε => ⟨ε / M, (key ε hε).1, (key ε hε).2 x hx⟩, key⟩

end Arche.Developments.KilometreNobodyRan.Claim3
