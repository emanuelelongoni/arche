import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

/-! A dense orbit from a condition on pairs of regions, and back (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.OneOrbitEverywhere

variable {X : Type*} [MetricSpace X]

/-- The condition `(*)`: some power of `T` sends some point of `U` into `V`. -/
def Transitive (T : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ n : ℕ, ∃ u ∈ U, T^[n] u ∈ V

/-- The orbit of `x` is dense in the space. -/
def DenseOrbit (T : X → X) (x : X) : Prop := Dense (Set.range fun n : ℕ => T^[n] x)

/-- Step 1: countably many nonempty open sets such that every nonempty open set contains one. -/
theorem regions [Nonempty X] (sep : ∃ D : Set X, D.Countable ∧ Dense D) :
    ∃ B : ℕ → Set X, (∀ k, IsOpen (B k) ∧ (B k).Nonempty) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → ∃ k, B k ⊆ V := by
  obtain ⟨D, cD, dD⟩ := sep
  have : Countable D := cD.to_subtype
  have : Nonempty D := dD.nonempty.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (D × ℕ)
  refine ⟨fun k => Metric.ball (e k).1.1 (1 / ((e k).2 + 1 : ℝ)), fun k =>
    ⟨Metric.isOpen_ball, _, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  rintro V oV ⟨y, hy⟩
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp oV y hy
  -- choose the radius `1/k` with `2/k ≤ r`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos r0)
  -- a point `z` of the dense set with `d(y, z) < 1/k`
  obtain ⟨z, hz, yz⟩ := dD.exists_dist_lt y (show (0 : ℝ) < 1 / (n + 1) by positivity)
  obtain ⟨k, hk⟩ := he (⟨z, hz⟩, n)
  refine ⟨k, fun w hw => hr ?_⟩
  change dist w (e k).1.1 < 1 / ((e k).2 + 1 : ℝ) at hw
  rw [hk] at hw
  change dist w z < 1 / (n + 1 : ℝ) at hw
  rw [Metric.mem_ball]
  calc dist w y ≤ dist w z + dist z y := dist_triangle _ _ _
    _ < r := by rw [dist_comm z y]; linarith

/-- Step 2: the points whose orbit meets `B` form an open dense set. -/
theorem one_region {T : X → X} (hT : Continuous T) (tr : Transitive T) {B : Set X}
    (oB : IsOpen B) (nB : B.Nonempty) :
    IsOpen {x | ∃ n : ℕ, T^[n] x ∈ B} ∧ Dense {x | ∃ n : ℕ, T^[n] x ∈ B} := by
  constructor
  · have : {x | ∃ n : ℕ, T^[n] x ∈ B} = ⋃ n : ℕ, T^[n] ⁻¹' B := by ext; simp
    rw [this]
    exact isOpen_iUnion fun n => oB.preimage (hT.iterate n)
  · rw [dense_iff_inter_open]
    intro U oU nU
    obtain ⟨n, u, hu, h⟩ := tr U B oU oB nU nB
    exact ⟨u, hu, n, h⟩

/-- Step 3: by Baire's theorem the points with a dense orbit are dense. -/
theorem all_regions [Nonempty X] [CompleteSpace X] {T : X → X} (hT : Continuous T)
    (sep : ∃ D : Set X, D.Countable ∧ Dense D) (tr : Transitive T) :
    Dense {x | DenseOrbit T x} := by
  obtain ⟨B, hB, small⟩ := regions sep
  have G := fun k => one_region hT tr (hB k).1 (hB k).2
  refine (dense_iInter_of_isOpen (fun k => (G k).1) fun k => (G k).2).mono ?_
  intro x hx
  change Dense _
  rw [dense_iff_inter_open]
  intro V oV nV
  obtain ⟨k, hk⟩ := small V oV nV
  obtain ⟨n, hn⟩ := Set.mem_iInter.mp hx k
  exact ⟨_, hk hn, n, rfl⟩

/-- Without isolated points a nonempty open set is infinite. -/
theorem open_infinite (iso : ∀ p : X, ¬ IsOpen ({p} : Set X)) {V : Set X} (oV : IsOpen V)
    (nV : V.Nonempty) : V.Infinite := by
  intro fin
  obtain ⟨p, hp⟩ := nV
  apply iso p
  have : ({p} : Set X) = V \ (V \ {p}) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h => ⟨h ▸ hp, fun _ => h⟩, fun h => h.2 h.1⟩
  rw [this]
  exact oV.sdiff (fin.subset Set.sdiff_subset).isClosed

/-- Step 4: from a dense orbit to the condition. -/
theorem back {T : X → X} (iso : ∀ p : X, ¬ IsOpen ({p} : Set X)) {x : X}
    (hx : DenseOrbit T x) : Transitive T := by
  intro U V oU oV nU nV
  obtain ⟨_, hi, i, rfl⟩ := dense_iff_inter_open.mp hx U oU nU
  -- take the points `x, T x, …, T^i x` out of `V`
  let F : Set X := (fun n : ℕ => T^[n] x) '' Set.Iic i
  have fF : F.Finite := (Set.finite_Iic i).image _
  obtain ⟨_, ⟨hj, nj⟩, j, rfl⟩ := dense_iff_inter_open.mp hx (V \ F) (oV.sdiff fF.isClosed)
    ((open_infinite iso oV nV).sdiff fF).nonempty
  have ij : i < j := by
    by_contra h
    exact nj ⟨j, not_lt.mp h, rfl⟩
  refine ⟨j - i, T^[i] x, hi, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ij.le]
  exact hj

/-- `top.orbits.one-orbit-everywhere.proof`: (a) in a complete separable space the condition `(*)`
gives a dense orbit, and the points with a dense orbit are dense; (b) without isolated points a
dense orbit gives `(*)`. -/
theorem one_orbit_everywhere [Nonempty X] (T : X → X) (hT : Continuous T) :
    (CompleteSpace X → (∃ D : Set X, D.Countable ∧ Dense D) → Transitive T →
      (∃ x, DenseOrbit T x) ∧ Dense {x | DenseOrbit T x}) ∧
    ((∀ p : X, ¬ IsOpen ({p} : Set X)) → (∃ x, DenseOrbit T x) → Transitive T) := by
  refine ⟨fun _ sep tr => ?_, fun iso ⟨x, hx⟩ => back iso hx⟩
  have d := all_regions hT sep tr
  exact ⟨d.nonempty, d⟩

end Arche.Lessons.Next.N14Orbits.OneOrbitEverywhere
