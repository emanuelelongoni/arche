import Arche.Developments.AllAround.Claim2

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim5

/-!
Certificate for the claim `m5` of `dev.top.nearness.axioms.all-around`: one point at a time.

`ContAt s t f x` says that for every neighbourhood `N` of `f x` the points that `f` sends into `N` form
a neighbourhood of `x`. The function `f` is that of the atom's certificate.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods
open Arche.Lessons.First.W4Topology.AtAPoint

/-- Continuity at a point is Mathlib's. -/
theorem contAt_iff_continuousAt {X Y : Type*} [s : TopologicalSpace X] [t : TopologicalSpace Y]
    (g : X → Y) (x : X) : ContAt s t g x ↔ ContinuousAt g x :=
  forall_congr' fun N => by
    rw [Claim2.isNbhd_iff_mem_nhds, Claim2.isNbhd_iff_mem_nhds, Filter.mem_map]

/-- The claim `m5`. -/
theorem certificate :
    -- the function
    ((∀ q : ℚ, f q = q) ∧ (∀ x, Irrational x → f x = 0) ∧ ∀ x, |f x| ≤ |x|) ∧
    (∀ a : ℝ, ContAt inferInstance inferInstance f a ↔ a = 0) ∧
    -- the points that are sent between -1 and 1
    {x | -1 < f x ∧ f x < 1} = {x | (¬ Irrational x ∧ -1 < x ∧ x < 1) ∨ Irrational x} ∧
    IsNbhd inferInstance 0 {x | -1 < f x ∧ f x < 1} ∧
    √5 ∈ {x | -1 < f x ∧ f x < 1} ∧
    (∀ a b : ℝ, √5 ∈ Ioo a b → ¬ Ioo a b ⊆ {x | -1 < f x ∧ f x < 1}) ∧
    ¬ IsOpen {x | -1 < f x ∧ f x < 1} ∧
    -- continuity is continuity at every point
    ∀ (X Y : Type*) (s : TopologicalSpace X) (t : TopologicalSpace Y) (g : X → Y),
      Continuous[s, t] g ↔
        ∀ x, ∀ N, IsNbhd t (g x) N → IsNbhd s x {z | g z ∈ N} := by
  obtain ⟨-, ⟨h1, h2⟩, h3, ⟨-, h4⟩, h5, h6, h7⟩ := eg_one_point
  rw [line_eq] at h2 h4 h7
  refine ⟨⟨f_rat, fun x => f_irr, fun x => by simpa [f_zero] using h1 x⟩, h2, h3, h4, h5,
    fun a b hab h => ?_, h7, fun X Y s t g => continuous_iff s t g⟩
  refine h6 (min (√5 - a) (b - √5)) (lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2))
    ((Ioo_subset_Ioo ?_ ?_).trans h)
  · linarith [min_le_left (√5 - a) (b - √5)]
  · linarith [min_le_right (√5 - a) (b - √5)]

end Arche.Developments.AllAround.Claim5
