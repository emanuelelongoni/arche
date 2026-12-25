import Mathlib
import Arche.Developments.SameSpace.Claim3
import Arche.Lessons.First.W4Topology.MovingPoints

set_option autoImplicit false

namespace Arche.Developments.SameSpace.Claim4

/-!
Certificate for the claim `m4` of `dev.top.nearness.homeomorphism-tests.the-same-space`, stated in
the section "The same space, seen from its own points".

`IsHomeo f` is the definition of the text: `f` is continuous and has a two-sided inverse function
that is continuous. `X ≃ₜ X` is the group of all homeomorphisms from `X` to itself; the orbit of `p`
under it is the set of all points `e p`.
-/

open Set Function MulAction
open Arche.Lessons.First.W4Topology.HomeomorphismTests (IsHomeo isHomeo_id isHomeo_inverse
  isHomeo_comp homeoGroup)
open Arche.Lessons.First.W4Topology
open Claim1 (isHomeo_iff)
open Claim3 (Gate gate_of_value)

/-- Of three different numbers one lies between the two others. So a space with three points and
without gates has no continuous map to the line that takes no value twice. -/
theorem no_injection {X : Type*} [TopologicalSpace X] (h : ∀ p : X, ¬ Gate p) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : X → ℝ) (hf : Continuous f) :
    ¬ Injective f := by
  intro hi
  have key : ∀ q p r : X, f q < f p → ¬ f p < f r := fun q p r h1 h2 =>
    h p (gate_of_value hf (fun _ e => hi e) h1 h2)
  rcases lt_or_gt_of_ne (hi.ne hab) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hi.ne hac) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (hi.ne hbc) with h3 | h3 <;>
    first
      | exact key _ _ _ h1 h3
      | exact key _ _ _ h2 h3
      | exact key _ _ _ h1 h2
      | exact key _ _ _ h2 h1
      | exact key _ _ _ h3 h1
      | exact key _ _ _ h3 h2

theorem plane_no_injection (f : ℝ × ℝ → ℝ) (hf : Continuous f) : ¬ Injective f :=
  no_injection Claim3.not_gate_plane (a := (0, 0)) (b := (1, 0)) (c := (2, 0)) (by simp) (by simp)
    (by simp) f hf

/-- `m4`. -/
theorem certificate :
    -- the homeomorphisms form a group
    ((∀ (X : Type*) [TopologicalSpace X], IsHomeo (id : X → X)) ∧
      (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (g : Y → X),
        IsHomeo f → LeftInverse g f → RightInverse g f → IsHomeo g) ∧
      (∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (f : X → Y) (g : Y → Z), IsHomeo f → IsHomeo g → IsHomeo (g ∘ f)) ∧
      (∀ (X : Type*) [TopologicalSpace X],
        ∃ G : Subgroup (Equiv.Perm X), ∀ e, e ∈ G ↔ IsHomeo e)) ∧
    -- the line is one orbit
    (∀ p q : ℝ, IsHomeo (fun x : ℝ => x + (q - p)) ∧ p + (q - p) = q) ∧
    (∀ p : ℝ, orbit (ℝ ≃ₜ ℝ) p = univ) ∧
    -- `[0, 1]`: inner points, the reflection, the ends, the orbits
    ((∀ p q : Icc (0 : ℝ) 1, 0 < (p : ℝ) → (p : ℝ) < 1 → 0 < (q : ℝ) → (q : ℝ) < 1 →
        ∃ e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, e p = q) ∧
      (∃ e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, (∀ x, (e x : ℝ) = 1 - x) ∧ e 0 = 1 ∧ e 1 = 0) ∧
      (∀ (e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) (p : Icc (0 : ℝ) 1), 0 < (p : ℝ) → (p : ℝ) < 1 →
        e 0 ≠ p ∧ e 1 ≠ p) ∧
      (∀ p : Icc (0 : ℝ) 1, (p : ℝ) = 0 ∨ (p : ℝ) = 1 →
        orbit (Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) p = {0, 1}) ∧
      (∀ p : Icc (0 : ℝ) 1, 0 < (p : ℝ) → (p : ℝ) < 1 →
        orbit (Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) p =
          {x : Icc (0 : ℝ) 1 | 0 < (x : ℝ) ∧ (x : ℝ) < 1})) ∧
    -- no continuous map from the plane to the line takes no value twice
    ((¬ ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ Injective f) ∧ IsEmpty (ℝ × ℝ ≃ₜ ℝ)) := by
  refine ⟨⟨fun _ _ => isHomeo_id, fun _ _ _ _ _ _ h l r => isHomeo_inverse h l r,
      fun _ _ _ _ _ _ _ _ hf hg => isHomeo_comp hf hg, fun X _ => ⟨homeoGroup X, fun _ => Iff.rfl⟩⟩,
    fun p q => ⟨(isHomeo_iff _).2 ⟨MovingPoints.shift p q, rfl⟩, by ring⟩, MovingPoints.orbit_line,
    ⟨fun p q h0 h1 h0' h1' => ⟨MovingPoints.bendHomeo ⟨h0, h1⟩ ⟨h0', h1'⟩,
        Subtype.ext (MovingPoints.bend_self ⟨h0, h1⟩)⟩,
      ⟨MovingPoints.flip, fun _ => rfl, Subtype.ext (by simp [MovingPoints.flip]),
        Subtype.ext (by simp [MovingPoints.flip])⟩, fun e p h0 h1 => ?_, fun p hp => ?_,
      fun p h0 h1 => MovingPoints.orbit_inner ⟨h0, h1⟩⟩,
    ⟨fun ⟨f, hf, hi⟩ => plane_no_injection f hf hi,
      ⟨fun e => plane_no_injection e e.continuous e.injective⟩⟩⟩
  · -- the ends are no gates, and `p` is one
    have hp : Gate p := by
      by_contra h
      rcases (Claim3.gate_closed p).1 h with h | h <;> linarith
    exact ⟨fun h => Claim3.not_gate_zero ((Claim3.gate_homeo e 0).1 (h ▸ hp)),
      fun h => Claim3.not_gate_one ((Claim3.gate_homeo e 1).1 (h ▸ hp))⟩
  · exact MovingPoints.orbit_end (hp.imp Subtype.ext Subtype.ext)

end Arche.Developments.SameSpace.Claim4
