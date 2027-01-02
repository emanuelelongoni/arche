import Arche.Lessons.Next.N4Pieces.Intervals

/-!
The distances from one point of a connected metric space form an interval. So such a space with two
points is not countable, and a countable one is painted with a border at a distance that does not
occur.
-/

namespace Arche.Lessons.Next.N4Pieces.Distances
open Set
open Arche.Lessons.Next.N4Pieces.Intervals
open Arche.Lessons.Topology.MissingDistance (intervalUncountable)

variable {X : Type*} [MetricSpace X]

/-- Step 1, the triangle inequality for the distance from `x`. -/
theorem slow (x z w : X) : |dist x z - dist x w| ≤ dist z w := by
  rw [abs_le]
  constructor
  · linarith [dist_triangle x z w]
  · linarith [dist_triangle x w z, dist_comm w z]

/-- Step 1. The distance from `x` is continuous. -/
theorem continuous_distance (x : X) : Continuous fun z => dist x z :=
  Metric.continuous_iff.mpr fun w ε hε =>
    ⟨ε, hε, fun z hz => (Real.dist_eq _ _).trans_lt ((slow x z w).trans_lt hz)⟩

/-- Step 1, part (a). The set of distances is connected and contains `0` and `d(x,y)`. -/
theorem all_occur (hX : OnePiece X) (x y : X) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ dist x y) :
    ∃ z, dist x z = c := by
  have hg : OnePiece ((fun z => dist x z) '' univ) :=
    image ((onePiece_iff _).mpr (onePiece_univ.mp hX)) (continuous_distance x).continuousOn
  have hx : (0 : ℝ) ∈ (fun z => dist x z) '' univ := ⟨x, mem_univ _, dist_self x⟩
  have hy : dist x y ∈ (fun z => dist x z) '' univ := ⟨y, mem_univ _, rfl⟩
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨x, dist_self x⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨y, rfl⟩
  obtain ⟨z, -, hz⟩ := (intervals.1 _ ⟨_, hx⟩).mp hg _ _ c hx hy h0 h1
  exact ⟨z, hz⟩

/-- Step 2, part (b). The countable image would contain an interval. -/
theorem not_countable (hX : OnePiece X) {x y : X} (hxy : x ≠ y) : ¬ Countable X := fun _ =>
  (intervalUncountable (dist_pos.mpr hxy)).1 <|
    (countable_range fun z => dist x z).mono fun _ hc => all_occur hX x y hc.1.le hc.2.le

/-- Step 3, part (c). Blue (`true`) is nearer to `x` than a distance `c` that does not occur, and
red (`false`) is farther away. -/
theorem painted [Countable X] {x y : X} (hxy : x ≠ y) :
    ∃ c : ℝ, 0 < c ∧ c < dist x y ∧ (∀ z, dist x z ≠ c) ∧
      ∃ k : X → Bool, (∀ z, k z = true ↔ dist x z < c) ∧ (∀ z, k z = false ↔ c < dist x z) ∧
        k x = true ∧ k y = false ∧
        ∀ z, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, k w = k z := by
  obtain ⟨c, ⟨h0, h1⟩, hc⟩ := (intervalUncountable (dist_pos.mpr hxy)).2 _
    (countable_range fun z => dist x z)
  have miss : ∀ z, dist x z ≠ c := fun z hz => hc ⟨z, hz⟩
  let k : X → Bool := fun z => decide (dist x z < c)
  have blue : ∀ z, k z = true ↔ dist x z < c := fun z => decide_eq_true_iff
  have red : ∀ z, k z = false ↔ c < dist x z := fun z =>
    decide_eq_false_iff_not.trans
      ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (miss z).symm, fun h => not_lt.mpr h.le⟩
  refine ⟨c, h0, h1, miss, k, blue, red, (blue x).mpr (by rwa [dist_self]), (red y).mpr h1,
    fun z => ?_⟩
  rcases lt_or_gt_of_ne (miss z) with h | h
  · exact ⟨{w | dist x w < c}, isOpen_lt (continuous_distance x) continuous_const, h,
      fun w hw => ((blue w).mpr hw).trans ((blue z).mpr h).symm⟩
  · exact ⟨{w | c < dist x w}, isOpen_lt continuous_const (continuous_distance x), h,
      fun w hw => ((red w).mpr hw).trans ((red z).mpr h).symm⟩

/-- `x.top.connected.distances.solution`: in a metric space with two points `x ≠ y`, (a) if it is
connected, all numbers from `0` to `d(x,y)` are distances from `x`; (b) if it is connected, it is
not countable; (c) if it is countable, it is painted in two colours by the distance from `x`, with
the border at a distance that does not occur. -/
theorem distances (X : Type*) [MetricSpace X] (x y : X) (hxy : x ≠ y) :
    (OnePiece X → ∀ c : ℝ, 0 ≤ c → c ≤ dist x y → ∃ z, dist x z = c) ∧
    (OnePiece X → ¬ Countable X) ∧
    (Countable X → ∃ c : ℝ, 0 < c ∧ c < dist x y ∧ (∀ z, dist x z ≠ c) ∧
      ∃ k : X → Bool, (∀ z, k z = true ↔ dist x z < c) ∧ (∀ z, k z = false ↔ c < dist x z) ∧
        k x = true ∧ k y = false ∧
        ∀ z, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, k w = k z) :=
  ⟨fun h _ => all_occur h x y, fun h => not_countable h hxy, fun _ => painted hxy⟩

end Arche.Lessons.Next.N4Pieces.Distances
