import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! Two points and one arrow: a dense orbit that has left a point for ever (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.FalseDenseOrbit

/-- The space `X = {a, b}`. -/
inductive Two
  | a
  | b
  deriving DecidableEq

open Two

instance : Finite Two :=
  Finite.of_surjective (fun t : Bool => if t then a else b)
    (by rintro (_ | _); exacts [⟨true, rfl⟩, ⟨false, rfl⟩])

/-- The metric with `d(a, b) = 1`. -/
instance : MetricSpace Two where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp only [eq_comm]
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    by_contra n
    simp [n] at h

/-- The map with `T(a) = b` and `T(b) = b`. -/
def T : Two → Two := fun _ => b

theorem dist_ab : dist a b = 1 := by
  change (if a = b then (0 : ℝ) else 1) = 1
  simp

/-- One-point sets are open: the ball of radius `1`. -/
theorem open_point (p : Two) : IsOpen ({p} : Set Two) := by
  have : ({p} : Set Two) = Metric.ball p 1 := by
    ext x
    change x = p ↔ (if x = p then (0 : ℝ) else 1) < 1
    by_cases h : x = p <;> simp [h]
  rw [this]
  exact Metric.isOpen_ball

/-- The orbit of `a` is all of `X`. -/
theorem orbit_a : Set.range (fun n : ℕ => T^[n] a) = Set.univ := by
  ext x
  cases x
  · exact ⟨fun _ => trivial, fun _ => ⟨0, rfl⟩⟩
  · exact ⟨fun _ => trivial, fun _ => ⟨1, rfl⟩⟩

/-- `T^n(b) = b` for all `n`. -/
theorem stays (n : ℕ) : T^[n] b = b := Function.iterate_fixed rfl n

/-- `top.orbits.false-dense-orbit.witness`: the two-point space with `T(a) = T(b) = b`, and the
failure of the claim that a dense orbit in a nonempty compact metric space joins any two regions. -/
theorem witness :
    (dist a b = 1 ∧ T a = b ∧ T b = b ∧ CompactSpace Two ∧ Continuous T ∧
      Set.range (fun n : ℕ => T^[n] a) = Set.univ ∧
      IsOpen ({b} : Set Two) ∧ IsOpen ({a} : Set Two) ∧ (∀ n : ℕ, T^[n] b = b) ∧
      ¬ ∃ n : ℕ, ∃ u ∈ ({b} : Set Two), T^[n] u ∈ ({a} : Set Two)) ∧
    ¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] (S : X → X), Continuous S →
      (∃ x, Dense (Set.range fun n : ℕ => S^[n] x)) →
      ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
        ∃ n : ℕ, ∃ u ∈ U, S^[n] u ∈ V := by
  have no : ¬ ∃ n : ℕ, ∃ u ∈ ({b} : Set Two), T^[n] u ∈ ({a} : Set Two) := by
    rintro ⟨n, u, hu, h⟩
    rw [Set.mem_singleton_iff] at hu h
    rw [hu, stays n] at h
    cases h
  have co : Continuous T := continuous_const
  refine ⟨⟨dist_ab, rfl, rfl, inferInstance, co, orbit_a, open_point b, open_point a, stays, no⟩, ?_⟩
  intro claim
  have : Nonempty Two := ⟨a⟩
  refine no (claim Two T co ⟨a, ?_⟩ {b} {a} (open_point b) (open_point a) ⟨b, rfl⟩ ⟨a, rfl⟩)
  rw [orbit_a]
  exact dense_univ

end Arche.Lessons.Next.N14Orbits.FalseDenseOrbit
