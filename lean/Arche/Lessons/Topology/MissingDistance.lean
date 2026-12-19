import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Connected.Basic
import Arche.Lessons.Separation

set_option autoImplicit false

namespace Arche.Lessons.Topology.MissingDistance

open Set
open scoped _root_.Topology

universe u

variable {X : Type u}

/-- top.trace.connected, definition used in steps 4 and 7. -/
structure Separation [TopologicalSpace X] (U V : Set X) : Prop where
  openU : IsOpen U
  openV : IsOpen V
  left : U.Nonempty
  right : V.Nonempty
  apart : Disjoint U V
  cover : U ∪ V = univ

/-- top.trace.connected, steps 4 and 7. The empty space counts as connected. -/
def Connected (X : Type u) [TopologicalSpace X] : Prop :=
  ¬ ∃ U V : Set X, Separation U V

/-- top.trace.connected, comparison only for the convention in steps 4 and 7. -/
theorem connected_iff_isPreconnected [TopologicalSpace X] :
    Connected X ↔ IsPreconnected (univ : Set X) := by
  constructor
  · intro h U V hu hv hc a b
    obtain ⟨x, _, hx⟩ := a
    obtain ⟨y, _, hy⟩ := b
    by_contra hn
    refine h ⟨U, V, hu, hv, ⟨x, hx⟩, ⟨y, hy⟩, disjoint_left.mpr ?_, eq_univ_of_univ_subset hc⟩
    exact fun z hz hw => hn ⟨z, mem_univ z, hz, hw⟩
  · rintro h ⟨U, V, p⟩
    obtain ⟨x, hx⟩ := p.left
    obtain ⟨y, hy⟩ := p.right
    obtain ⟨_, _, ha, hb⟩ := h U V p.openU p.openV p.cover.ge
      ⟨x, mem_univ x, hx⟩ ⟨y, mem_univ y, hy⟩
    exact disjoint_left.mp p.apart ha hb

/-- top.trace.interval-uncountable, step 1. A countable set cannot contain the interval. -/
theorem intervalUncountable {a b : ℝ} (h : a < b) :
    ¬ (Ioo a b).Countable ∧ ∀ D : Set ℝ, D.Countable → ∃ s ∈ Ioo a b, s ∉ D := by
  have hn : ¬ (Ioo a b).Countable := fun hc => h.not_ge (Cardinal.Real.Ioo_countable_iff.mp hc)
  refine ⟨hn, fun D hd => ?_⟩
  by_contra he
  exact hn (hd.mono fun s hs => Classical.byContradiction fun ht => he ⟨s, hs, ht⟩)

/-- x.top.trace.missing-distance.solution, step 1. Omit a value of the distance function. -/
theorem missing [MetricSpace X] [Countable X] {x y : X} (h : x ≠ y) :
    ∃ s, 0 < s ∧ s < dist x y ∧ ∀ z, dist x z ≠ s := by
  obtain ⟨s, ⟨hp, hl⟩, hn⟩ := (intervalUncountable (dist_pos.mpr h)).2 _
    (countable_range fun z => dist x z)
  exact ⟨s, hp, hl, fun z he => hn ⟨z, he⟩⟩

/-- x.top.trace.missing-distance.solution, step 2. Trichotomy gives the cover. -/
theorem cut [MetricSpace X] {x y : X} {s : ℝ} (hp : 0 < s) (hl : s < dist x y)
    (hn : ∀ z, dist x z ≠ s) :
    Disjoint {z | dist x z < s} {z | s < dist x z} ∧
    {z | dist x z < s} ∪ {z | s < dist x z} = univ ∧
    x ∈ {z | dist x z < s} ∧ y ∈ {z | s < dist x z} := by
  refine ⟨disjoint_left.mpr fun z a b =>
    lt_asymm (show dist x z < s from a) (show s < dist x z from b), eq_univ_of_forall ?_, ?_, hl⟩
  · intro z
    rcases lt_trichotomy (dist x z) s with h | h | h
    · exact Or.inl h
    · exact (hn z h).elim
    · exact Or.inr h
  · change dist x x < s
    rwa [dist_self]

/-- x.top.trace.missing-distance.solution, step 3. Symmetry identifies the near ball. -/
theorem nearOpen [MetricSpace X] (x : X) (s : ℝ) : IsOpen {z | dist x z < s} := by
  have e : {z | dist x z < s} = Metric.ball x s := by
    ext z
    change dist x z < s ↔ dist z x < s
    rw [dist_comm]
  rw [e]
  exact Metric.isOpen_ball

/-- x.top.trace.missing-distance.solution, step 3. Use the excess distance as radius. -/
theorem farOpen [MetricSpace X] (x : X) (s : ℝ) : IsOpen {z | s < dist x z} := by
  apply Metric.isOpen_iff.mpr
  intro z hz
  let t := dist x z - s
  have ht : 0 < t := sub_pos.mpr hz
  refine ⟨t, ht, ?_⟩
  intro w hw
  change dist w z < t at hw
  change s < dist x w
  calc
    s = dist x z - t := (sub_sub_cancel (dist x z) s).symm
    _ < dist x z - dist w z := sub_lt_sub_left hw _
    _ ≤ dist x w := sub_le_iff_le_add.mpr (dist_triangle x w z)

/-- x.top.trace.missing-distance.solution, step 4. Exhibit the separation. -/
theorem metricDisconnected [MetricSpace X] [Countable X] (h : ∃ x y : X, x ≠ y) :
    ¬ Connected X := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨s, hp, hl, hn⟩ := missing hxy
  obtain ⟨hd, hc, hx, hy⟩ := cut hp hl hn
  exact fun hconn => hconn ⟨_, _, nearOpen x s, farOpen x s, ⟨x, hx⟩, ⟨y, hy⟩, hd, hc⟩

/-- top.sep.cofinite-space, topology used in step 6 of x.top.trace.missing-distance.solution. -/
theorem cofiniteOpen (U : Set ℕ) :
    IsOpen[TopologicalSpace.cofinite] U ↔ U = ∅ ∨ Uᶜ.Finite := by
  change (U.Nonempty → Uᶜ.Finite) ↔ _
  constructor
  · intro h
    exact U.eq_empty_or_nonempty.imp_right h
  · rintro (rfl | hf) hu
    · exact (not_nonempty_empty hu).elim
    · exact hf

/-- x.top.trace.missing-distance.solution, step 6. Avoid the union of finite complements. -/
theorem cofiniteMeet {U V : Set ℕ} (hu : IsOpen[TopologicalSpace.cofinite] U)
    (hv : IsOpen[TopologicalSpace.cofinite] V) (a : U.Nonempty) (b : V.Nonempty) :
    ∃ n, n ∈ U ∧ n ∈ V :=
  Arche.Separation.overlap hu hv a b

/-- x.top.trace.missing-distance.solution, step 7. Overlap contradicts disjointness. -/
theorem cofiniteConnected : @Connected ℕ TopologicalSpace.cofinite := by
  let _ : TopologicalSpace ℕ := TopologicalSpace.cofinite
  rintro ⟨U, V, p⟩
  obtain ⟨_, ha, hb⟩ := cofiniteMeet p.openU p.openV p.left p.right
  exact disjoint_left.mp p.apart ha hb

/-- x.top.trace.missing-distance.solution, closing paragraph after step 7. -/
theorem atMostOne [TopologicalSpace X] [Subsingleton X] : Connected X := by
  rintro ⟨U, V, p⟩
  obtain ⟨x, hx⟩ := p.left
  obtain ⟨y, hy⟩ := p.right
  have h : x ≠ y := fun e => disjoint_left.mp p.apart (e ▸ hx : y ∈ U) hy
  exact h (Subsingleton.elim x y)

/-- x.top.trace.missing-distance and x.top.trace.missing-distance.solution, steps 1–7.
Step 5 uses the three natural numbers 0, 1 and 2. -/
theorem exercise :
    (∀ (X : Type u) [MetricSpace X] [Countable X] (x y : X), x ≠ y →
      ∃ s, 0 < s ∧ s < dist x y ∧ (∀ z, dist x z ≠ s) ∧
        Separation {z | dist x z < s} {z | s < dist x z} ∧
        x ∈ {z | dist x z < s} ∧ y ∈ {z | s < dist x z}) ∧
    (∀ (X : Type u) [MetricSpace X] [Countable X], (∃ x y : X, x ≠ y) → ¬ Connected X) ∧
    (Countable ℕ ∧ (∃ a b c : ℕ, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ U V : Set ℕ, IsOpen[TopologicalSpace.cofinite] U →
        IsOpen[TopologicalSpace.cofinite] V → U.Nonempty → V.Nonempty → ∃ n, n ∈ U ∧ n ∈ V) ∧
      @Connected ℕ TopologicalSpace.cofinite) := by
  refine ⟨?_, fun _ _ _ => metricDisconnected, inferInstance,
    ⟨0, 1, 2, by decide, by decide, by decide⟩, fun _ _ => cofiniteMeet, cofiniteConnected⟩
  intro X _ _ x y h
  obtain ⟨s, hp, hl, hn⟩ := missing h
  obtain ⟨hd, hc, hx, hy⟩ := cut hp hl hn
  exact ⟨s, hp, hl, hn, ⟨nearOpen x s, farOpen x s, ⟨x, hx⟩, ⟨y, hy⟩, hd, hc⟩, hx, hy⟩

end Arche.Lessons.Topology.MissingDistance
