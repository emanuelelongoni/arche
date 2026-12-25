import Arche.Lessons.First.W4Topology.Patching

set_option autoImplicit false

namespace Arche.Developments.CutAndJoin.Claim2

/-!
Certificate for the claim `m2` of `dev.top.built.patching.cut-and-join`, stated in the section
"Maps into a part". A part carries the topology of the traces (see `Claim1`), and `A.domRestrict f` is
the restriction of `f` to `A`.
-/

open Set Topology
open Arche.Lessons.First.W4Topology

/-- No continuous function on the numbers `x ≥ 0` is `1/x` for `x > 0`: near `0` its values would be
near its value at `0`. -/
theorem no_value_at_zero (g : Ici (0 : ℝ) → ℝ) (hg : Continuous g) :
    ¬ ∀ x : Ici (0 : ℝ), 0 < (x : ℝ) → g x = 1 / (x : ℝ) := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hg ⟨0, self_mem_Ici⟩ 1 one_pos
  set M := |g ⟨0, self_mem_Ici⟩| + 2 with hM
  have hM0 : 0 < M := by positivity
  have hx : 0 < min (δ / 2) (1 / M) := by positivity
  have h1 := hd ⟨min (δ / 2) (1 / M), hx.le⟩ (by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [h _ hx, Real.dist_eq] at h1
  have h2 : M ≤ 1 / min (δ / 2) (1 / M) := by
    rw [le_div_iff₀ hx]
    calc M * min (δ / 2) (1 / M) ≤ M * (1 / M) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  linarith [(abs_lt.1 h1).2, le_abs_self (g ⟨0, self_mem_Ici⟩)]

/-- The claim `m2`. -/
theorem certificate :
    -- maps into a part
    (∀ (X W : Type*) [TopologicalSpace X] [TopologicalSpace W] (A : Set X) (f : W → A),
      Continuous f ↔ Continuous (fun w => (f w : X))) ∧
    -- restrictions
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (A : Set X),
      Continuous f → Continuous (A.domRestrict f)) ∧
    -- `1/x`
    Continuous (fun x : Ioi (0 : ℝ) => 1 / (x : ℝ)) ∧
    ¬ ∃ g : Ici (0 : ℝ) → ℝ, Continuous g ∧ ∀ x : Ici (0 : ℝ), 0 < (x : ℝ) → g x = 1 / (x : ℝ) :=
  ⟨fun _ _ _ _ A f => Subspaces.continuous_iff A f, fun _ _ _ _ _ A hf =>
    Patching.continuous_restrict hf A,
    continuous_const.div continuous_subtypeVal fun x => (ne_of_gt x.2),
    fun ⟨g, hg, h⟩ => no_value_at_zero g hg h⟩

end Arche.Developments.CutAndJoin.Claim2
