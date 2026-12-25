import Arche.Developments.SettlingDown.Claim2
import Arche.Lessons.First.W4Topology.CompactUniform
import Arche.Lessons.First.W4Topology.ExtendFromDense
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim5

/-!
Certificate for the claim `m5` of `dev.top.filters.extend.settling-down`: the section "Two theorems
that need it" and the proof "One measure for a whole compact space".

Uniformities, completeness and the closeness on a subset (`restrict`) are those of the text;
Mathlib's uniform spaces are used only for the bound of `2 ^ t` on an interval.
-/

open Set Topology Arche.Lessons.First.W4Topology
open Neighbourhoods Uniformities Entourages

/-- `f` is uniformly continuous on the set `S` of real numbers: one `δ` for each `ε`. -/
def UniformOn (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, |x - y| < δ → |f x - f y| < ε

/-- This is uniform continuity for the closeness by distance. -/
theorem uniformOn_iff (S : Set ℝ) (f : ℝ → ℝ) : UniformOn S f ↔
    UCont (restrict Claim2.lineUniformity S) Claim2.lineUniformity fun x : S => f x := by
  constructor
  · intro h E hE
    obtain ⟨ε, hε, hεE⟩ := (Claim2.mem_ofDistance _ E).1 hE
    obtain ⟨δ, hδ, hs⟩ := h ε hε
    exact Filter.mem_of_superset (show trace S (near Claim2.line δ) ∈ _ from
      ⟨_, (Claim2.mem_ofDistance _ _).2 ⟨δ, hδ, Subset.rfl⟩, rfl⟩)
      fun p hp => hεE (hs p.1 p.1.2 p.2 p.2.2 hp)
  · intro h ε hε
    obtain ⟨E, hE, he⟩ := h (near Claim2.line ε)
      ((Claim2.mem_ofDistance _ _).2 ⟨ε, hε, Subset.rfl⟩)
    obtain ⟨δ, hδ, hs⟩ := (Claim2.mem_ofDistance _ E).1 hE
    exact ⟨δ, hδ, fun x hx y hy hxy =>
      he.ge (show ((⟨x, hx⟩, ⟨y, hy⟩) : S × S) ∈ trace S E from hs hxy)⟩

/-- `x ↦ x ^ 2` is not uniformly continuous: compare `x` and `x + δ/2` for `x = 1/δ`. -/
theorem square_not_uniform : ¬ UniformOn univ fun x => x ^ 2 := by
  intro h
  obtain ⟨δ, hδ, hs⟩ := h 1 one_pos
  have h1 := hs (1 / δ + δ / 2) trivial (1 / δ) trivial (by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have h2 : (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2 = 1 + (δ / 2) ^ 2 := by
    field_simp
    ring
  simp only [h2] at h1
  have := (abs_lt.1 h1).2
  nlinarith [sq_nonneg (δ / 2)]

/-- On all rational numbers `2 ^ t` is not uniformly continuous. -/
theorem power_not_uniform : ¬ UniformOn (range ((↑) : ℚ → ℝ)) fun t => (2 : ℝ) ^ t := by
  intro h
  obtain ⟨δ, hδ, hs⟩ := h 1 one_pos
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hδ
  have hc : 0 < (2 : ℝ) ^ (q : ℝ) - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hq0)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ((2 : ℝ) ^ (q : ℝ) - 1)) (one_lt_two (α := ℝ))
  have h1 := hs ((n + q : ℚ) : ℝ) ⟨_, rfl⟩ ((n : ℚ) : ℝ) ⟨_, rfl⟩ (by
    push_cast
    rwa [add_sub_cancel_left, abs_of_pos hq0])
  rw [div_lt_iff₀ hc] at hn
  push_cast at h1
  rw [Real.rpow_add two_pos, Real.rpow_natCast] at h1
  have := (abs_lt.1 h1).2
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- the square
    (Continuous (fun x : ℝ => x ^ 2) ∧ ¬ UniformOn univ fun x => x ^ 2) ∧
    -- on compact spaces continuous maps are uniformly continuous
    (∀ (X Y : Type*) (𝒰 : Uniformity X) (𝒱 : Uniformity Y), @CompactSpace X 𝒰.top →
      ∀ f : X → Y, Continuous[𝒰.top, 𝒱.top] f → UCont 𝒰 𝒱 f) ∧
    -- extension from a dense part
    (∀ (X Z : Type*) (𝒰 : Uniformity X) (𝒱 : Uniformity Z) (D : Set X),
      (∀ U, IsOpen[𝒰.top] U → U.Nonempty → ∃ d ∈ D, d ∈ U) → Complete 𝒱 → @T2Space Z 𝒱.top →
      ∀ f : D → Z, UCont (restrict 𝒰 D) 𝒱 f →
        (∃! F : X → Z, Continuous[𝒰.top, 𝒱.top] F ∧ ∀ d : D, F d = f d) ∧
        ∀ F : X → Z, Continuous[𝒰.top, 𝒱.top] F → (∀ d : D, F d = f d) → UCont 𝒰 𝒱 F) ∧
    -- `2 ^ t` on the rational numbers between `-M` and `M`, and on all rational numbers
    (∀ M : ℝ, 0 < M → UniformOn {t | (∃ q : ℚ, (q : ℝ) = t) ∧ -M ≤ t ∧ t ≤ M}
      fun t => (2 : ℝ) ^ t) ∧
    (¬ UniformOn {t | ∃ q : ℚ, (q : ℝ) = t} fun t => (2 : ℝ) ^ t) ∧
    -- `UniformOn` is uniform continuity for the closeness by distance
    (∀ (S : Set ℝ) (f : ℝ → ℝ), UniformOn S f ↔
      UCont (restrict Claim2.lineUniformity S) Claim2.lineUniformity fun x : S => f x) := by
  refine ⟨⟨by fun_prop, square_not_uniform⟩, fun X Y 𝒰 𝒱 hX f => CompactUniform.compact_uniform 𝒰 𝒱
    hX f, fun X Z 𝒰 𝒱 D hD hc hT f hf => ?_, fun M _ ε hε => ?_, power_not_uniform, uniformOn_iff⟩
  · have h := ExtendFromDense.extend 𝒰 𝒱 D hD hc hT f hf
    exact ⟨h.1, h.2.1⟩
  · have hu : UniformContinuousOn (fun t : ℝ => (2 : ℝ) ^ t) (Icc (-M) M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Real.continuous_const_rpow (by norm_num)).continuousOn
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    exact ⟨δ, hδ, fun x hx y hy hxy => h x hx.2 y hy.2 hxy⟩

end Arche.Developments.SettlingDown.Claim5
