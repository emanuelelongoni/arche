import Arche.Lessons.Next.N4Finite.Tube
import Mathlib.Topology.ContinuousMap.Compact

/-!
The greatest distance `D f g` of two continuous maps on a nonempty compact space is a distance, and a
path of maps is continuous for it exactly if the film `(x, z) ↦ a z x` is continuous.
-/

namespace Arche.Lessons.Next.N4Mapping.CompactFilms
set_option linter.dupNamespace false
open Set Filter Topology
open Arche.Lessons.Next.N4Finite

universe u v w
variable {K : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
  [MetricSpace Y] [TopologicalSpace Z]

/-- `D f g` is the greatest value of `d (f x) (g x)`; that there is one is `D_greatest`. -/
noncomputable def D (f g : C(K, Y)) : ℝ := sSup (range fun x => dist (f x) (g x))

/-- The function `x ↦ d (f x) (g x)` is continuous on a nonempty compact space, so it has a greatest
value. -/
theorem D_greatest (f g : C(K, Y)) : IsGreatest (range fun x => dist (f x) (g x)) (D f g) := by
  obtain ⟨z, hz⟩ := Tube.exists_largest (f.continuous.dist g.continuous)
  have h : IsGreatest (range fun x => dist (f x) (g x)) (dist (f z) (g z)) :=
    ⟨⟨z, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hz x⟩
  rwa [D, h.csSup_eq]

theorem le_D (f g : C(K, Y)) (x : K) : dist (f x) (g x) ≤ D f g := (D_greatest f g).2 ⟨x, rfl⟩

theorem D_lt_iff {f g : C(K, Y)} {ε : ℝ} : D f g < ε ↔ ∀ x, dist (f x) (g x) < ε := by
  refine ⟨fun h x => (le_D f g x).trans_lt h, fun h => ?_⟩
  obtain ⟨x, hx⟩ := (D_greatest f g).1
  exact hx ▸ h x

/-! Step 1: `D` is a distance. -/

theorem D_self (f : C(K, Y)) : D f f = 0 := by
  obtain ⟨x, hx⟩ := (D_greatest f f).1
  exact hx.symm.trans (dist_self _)

omit [CompactSpace K] [Nonempty K] in
theorem D_comm (f g : C(K, Y)) : D f g = D g f := by
  simp only [D, dist_comm]

theorem D_triangle (f g h : C(K, Y)) : D f h ≤ D f g + D g h := by
  obtain ⟨x, hx⟩ := (D_greatest f h).1
  calc D f h = dist (f x) (h x) := hx.symm
    _ ≤ dist (f x) (g x) + dist (g x) (h x) := dist_triangle _ _ _
    _ ≤ D f g + D g h := add_le_add (le_D f g x) (le_D g h x)

theorem eq_of_D_eq_zero {f g : C(K, Y)} (h : D f g = 0) : f = g :=
  ContinuousMap.ext fun x => dist_le_zero.1 ((le_D f g x).trans h.le)

/-- `C(K, Y)` with the distance `D`. It is not declared as an instance. -/
noncomputable abbrev maxMetric : MetricSpace C(K, Y) where
  dist := D
  dist_self := D_self
  dist_comm := D_comm
  dist_triangle := D_triangle
  eq_of_dist_eq_zero := eq_of_D_eq_zero

/-- The topology that comes from the distance `D`. -/
noncomputable abbrev maxTopology : TopologicalSpace C(K, Y) :=
  (maxMetric (K := K) (Y := Y)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Continuity for the distance `D`, spelled out. -/
theorem continuous_D_iff {a : Z → C(K, Y)} : Continuous[_, maxTopology] a ↔
    ∀ z₀, ∀ ε > 0, ∃ W : Set Z, IsOpen W ∧ z₀ ∈ W ∧ ∀ z ∈ W, D (a z) (a z₀) < ε := by
  refine (@Metric.continuous_iff' C(K, Y) Z maxMetric.toPseudoMetricSpace _ a).trans (forall_congr' fun z₀ => forall₂_congr fun ε _ => ?_)
  rw [Filter.Eventually, mem_nhds_iff]
  exact ⟨fun ⟨W, h, hW, hz⟩ => ⟨W, hW, hz, h⟩, fun ⟨W, hW, hz, h⟩ => ⟨W, h, hW, hz⟩⟩

/-- Step 2: if the film is continuous, then `a` is continuous. -/
theorem continuous_of_film {a : Z → C(K, Y)} (h : Continuous fun p : K × Z => a p.2 p.1) :
    Continuous[_, maxTopology] a := by
  rw [continuous_D_iff]
  intro z₀ ε hε
  have hO : IsOpen {p : K × Z | dist (a p.2 p.1) (a z₀ p.1) < ε} :=
    isOpen_lt (h.dist ((a z₀).continuous.comp continuous_fst)) continuous_const
  obtain ⟨V, W, -, hW, hV, hz, hVW⟩ := Tube.tube isCompact_univ z₀ hO (by
    rintro ⟨x, z⟩ ⟨-, rfl : z = z₀⟩
    simpa using hε)
  exact ⟨W, hW, hz, fun z hzW =>
    D_lt_iff.2 fun x => hVW (show (x, z) ∈ V ×ˢ W from ⟨hV (mem_univ x), hzW⟩)⟩

/-- Step 3: if `a` is continuous, then the film is continuous. -/
theorem film_of_continuous {a : Z → C(K, Y)} (h : Continuous[_, maxTopology] a) :
    Continuous fun p : K × Z => a p.2 p.1 := by
  rw [continuous_D_iff] at h
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, z₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hz₀, hD⟩ := h z₀ (ε / 2) (half_pos hε)
  have hV : IsOpen {x | dist (a z₀ x) (a z₀ x₀) < ε / 2} :=
    isOpen_lt ((a z₀).continuous.dist continuous_const) continuous_const
  have hx₀ : x₀ ∈ {x | dist (a z₀ x) (a z₀ x₀) < ε / 2} := by simpa using half_pos hε
  filter_upwards [(hV.prod hW).mem_nhds ⟨hx₀, hz₀⟩]
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  have hx : dist (a z₀ x) (a z₀ x₀) < ε / 2 := hx
  calc dist (a z x) (a z₀ x₀) ≤ dist (a z x) (a z₀ x) + dist (a z₀ x) (a z₀ x₀) :=
        dist_triangle _ _ _
    _ ≤ D (a z) (a z₀) + dist (a z₀ x) (a z₀ x₀) := by gcongr; exact le_D _ _ x
    _ < ε := by linarith [hD z hz]

/-- `top.mapping.compact-films`, certifies `top.mapping.compact-films.proof`. For a nonempty compact
space `K` and a metric space `Y`: `D f g` is the greatest of the distances `d (f x) (g x)`; (a) it is a
distance on `C(K, Y)`; (b) for every space `Z` a function `a : Z → C(K, Y)` is continuous for the
distance `D` if and only if `(x, z) ↦ a z x` is continuous on `K × Z`. -/
theorem compact_films (K : Type u) (Y : Type v) [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [MetricSpace Y] :
    (∀ f g : C(K, Y), IsGreatest (range fun x => dist (f x) (g x)) (D f g)) ∧
    ((∀ f g : C(K, Y), 0 ≤ D f g) ∧ (∀ f g : C(K, Y), D f g = 0 ↔ f = g) ∧
      (∀ f g : C(K, Y), D f g = D g f) ∧ ∀ f g h : C(K, Y), D f h ≤ D f g + D g h) ∧
    ∀ (Z : Type w) [TopologicalSpace Z] (a : Z → C(K, Y)),
      Continuous[_, maxTopology] a ↔ Continuous fun p : K × Z => a p.2 p.1 :=
  ⟨D_greatest, ⟨fun f g => dist_nonneg.trans (le_D f g (Classical.arbitrary K)),
    fun _ _ => ⟨eq_of_D_eq_zero, fun h => h ▸ D_self _⟩, D_comm, D_triangle⟩,
    fun _ _ _ => ⟨film_of_continuous, continuous_of_film⟩⟩

/-! ### For other files: Mathlib's distance on `C(K, Y)` is `D` -/

/-- Mathlib's distance on `C(K, Y)` is the greatest pointwise distance. -/
theorem dist_eq_D (f g : C(K, Y)) : dist f g = D f g := by
  obtain ⟨x, hx⟩ := (D_greatest f g).1
  exact le_antisymm ((ContinuousMap.dist_le_iff_of_nonempty).2 (le_D f g))
    (hx ▸ ContinuousMap.dist_apply_le_dist x)

theorem dist_greatest (f g : C(K, Y)) :
    IsGreatest (range fun x => dist (f x) (g x)) (dist f g) := dist_eq_D f g ▸ D_greatest f g

/-- Part (b) for the topology that Mathlib puts on `C(K, Y)`, which comes from its distance. -/
theorem continuous_iff_film {a : Z → C(K, Y)} :
    Continuous a ↔ Continuous fun p : K × Z => a p.2 p.1 := by
  refine Iff.trans ?_ ⟨film_of_continuous, continuous_of_film⟩
  rw [continuous_D_iff, Metric.continuous_iff']
  refine forall_congr' fun z₀ => forall₂_congr fun ε _ => ?_
  simp only [dist_eq_D]
  rw [Filter.Eventually, mem_nhds_iff]
  exact ⟨fun ⟨W, h, hW, hz⟩ => ⟨W, hW, hz, h⟩, fun ⟨W, hW, hz, h⟩ => ⟨W, h, hW, hz⟩⟩

end Arche.Lessons.Next.N4Mapping.CompactFilms
