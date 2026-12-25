import Arche.Lessons.First.W4Topology.Neighbourhoods
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
The topology of a metric. A metric is a function `d : X → X → ℝ` with the axioms as a hypothesis, so
that two metrics on one set can be compared. Mathlib's metric spaces are not used.
-/

namespace Arche.Lessons.First.W4Topology.MetricTopology

open Topology Neighbourhoods

variable {X : Type*}

/-- The axioms of a metric. -/
structure IsMetric (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y a, d x y ≤ d x a + d a y

/-- The ball `B(x, r)`: all `y` with `d(y, x) < r`. -/
def ball (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | d y x < r}

theorem ball_mono (d : X → X → ℝ) (x : X) {r s : ℝ} (h : r ≤ s) : ball d x r ⊆ ball d x s :=
  fun _ hy => lt_of_lt_of_le hy h

/-- Step 1: the sets that contain a ball around each of their points form a topology. No axiom of a
metric is used. -/
@[instance_reducible]
def metricTopology (d : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, ball d x r ⊆ U
  isOpen_univ _ _ := ⟨1, one_pos, Set.subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨r, hr, hrU⟩ := hU x hx.1
    obtain ⟨s, hs, hsV⟩ := hV x hx.2
    exact ⟨min r s, lt_min hr hs, Set.subset_inter
      ((ball_mono d x (min_le_left r s)).trans hrU) ((ball_mono d x (min_le_right r s)).trans hsV)⟩
  isOpen_sUnion S hS := by
    rintro x ⟨U, hUS, hxU⟩
    obtain ⟨r, hr, hrU⟩ := hS U hUS x hxU
    exact ⟨r, hr, hrU.trans (Set.subset_sUnion_of_mem hUS)⟩

/-- Step 2: balls are open. The radius around `y` is `r - d(y, x)`. -/
theorem isOpen_ball {d : X → X → ℝ} (hd : IsMetric d) (x : X) (r : ℝ) :
    IsOpen[metricTopology d] (ball d x r) := by
  intro y hy
  have hy' : d y x < r := hy
  refine ⟨r - d y x, sub_pos.2 hy', fun z hz => ?_⟩
  have hz' : d z y < r - d y x := hz
  calc d z x ≤ d z y + d y x := hd.triangle z x y
    _ < r := by linarith

/-- Step 3: the neighbourhoods of `x` are the sets that contain a ball around `x`. -/
theorem isNbhd_iff {d : X → X → ℝ} (hd : IsMetric d) (x : X) (N : Set X) :
    IsNbhd (metricTopology d) x N ↔ ∃ r > 0, ball d x r ⊆ N := by
  constructor
  · rintro ⟨U, hU, hx, hUN⟩
    obtain ⟨r, hr, hrU⟩ := hU x hx
    exact ⟨r, hr, hrU.trans hUN⟩
  · rintro ⟨r, hr, hrN⟩
    refine ⟨ball d x r, isOpen_ball hd x r, ?_, hrN⟩
    change d x x < r
    rwa [(hd.eq_zero x x).2 rfl]

/-- Half of Step 4: if each ball of `d` contains a ball of `e` with the same centre, then the open
sets of `d` are open for `e`. -/
theorem open_of_balls {d e : X → X → ℝ}
    (h : ∀ x, ∀ r > 0, ∃ s > 0, ball e x s ⊆ ball d x r) {U : Set X}
    (hU : IsOpen[metricTopology d] U) : IsOpen[metricTopology e] U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := hU x hx
  obtain ⟨s, hs, hsr⟩ := h x r hr
  exact ⟨s, hs, hsr.trans hrU⟩

/-- Step 4: two metrics give one topology if and only if their balls fit into each other. -/
theorem topology_eq_iff {d e : X → X → ℝ} (hd : IsMetric d) (he : IsMetric e) :
    metricTopology d = metricTopology e ↔
      ∀ x, ∀ r > 0, ∃ s > 0, ball e x s ⊆ ball d x r ∧ ball d x s ⊆ ball e x r := by
  constructor
  · intro h x r hr
    have h1 : IsNbhd (metricTopology e) x (ball d x r) :=
      h ▸ (isNbhd_iff hd x _).2 ⟨r, hr, subset_rfl⟩
    have h2 : IsNbhd (metricTopology d) x (ball e x r) :=
      h ▸ (isNbhd_iff he x _).2 ⟨r, hr, subset_rfl⟩
    obtain ⟨s₁, hs₁, h₁⟩ := (isNbhd_iff he x _).1 h1
    obtain ⟨s₂, hs₂, h₂⟩ := (isNbhd_iff hd x _).1 h2
    exact ⟨min s₁ s₂, lt_min hs₁ hs₂, (ball_mono e x (min_le_left _ _)).trans h₁,
      (ball_mono d x (min_le_right _ _)).trans h₂⟩
  · intro h
    apply TopologicalSpace.ext
    funext U
    refine propext ⟨open_of_balls fun x r hr => ?_, open_of_balls fun x r hr => ?_⟩
    · obtain ⟨s, hs, h1, _⟩ := h x r hr
      exact ⟨s, hs, h1⟩
    · obtain ⟨s, hs, _, h2⟩ := h x r hr
      exact ⟨s, hs, h2⟩

/-- Certifies `top.nearness.metric-topology.proof`. (a) The sets that contain a ball around each of
their points are the open sets of a topology. (b) Balls are open for it, and the neighbourhoods of
`x` are the sets that contain a ball around `x`. (c) The comparison of two metrics. -/
theorem metric_topology {X : Type*} (d : X → X → ℝ) (hd : IsMetric d) :
    (∀ U : Set X, IsOpen[metricTopology d] U ↔ ∀ x ∈ U, ∃ r > 0, ball d x r ⊆ U) ∧
    ((∀ x, ∀ r > 0, IsOpen[metricTopology d] (ball d x r)) ∧
      ∀ x N, IsNbhd (metricTopology d) x N ↔ ∃ r > 0, ball d x r ⊆ N) ∧
    ∀ e : X → X → ℝ, IsMetric e →
      (metricTopology d = metricTopology e ↔
        ∀ x, ∀ r > 0, ∃ s > 0, ball e x s ⊆ ball d x r ∧ ball d x s ⊆ ball e x r) :=
  ⟨fun _ => Iff.rfl, ⟨fun x r _ => isOpen_ball hd x r, isNbhd_iff hd⟩,
    fun _ he => topology_eq_iff hd he⟩

end Arche.Lessons.First.W4Topology.MetricTopology
