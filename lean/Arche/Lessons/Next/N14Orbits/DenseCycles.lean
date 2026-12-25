import Arche.Lessons.Next.N14Orbits.Shared
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-! Transitivity and dense cycles give sensitive dependence (lane n14). -/

namespace Arche.Lessons.Next.N14Orbits.DenseCycles

open Shared

variable {X : Type*}

/-- `p` comes back to itself after `n ≥ 1` steps. -/
def Periodic (T : X → X) (p : X) : Prop := ∃ n : ℕ, 1 ≤ n ∧ T^[n] p = p

/-- The cycle of a periodic point: its orbit. -/
def orbit (T : X → X) (p : X) : Set X := Set.range fun i : ℕ => T^[i] p

theorem home {T : X → X} {p : X} {n : ℕ} (h : T^[n] p = p) (a : ℕ) : T^[n * a] p = p := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h a

/-- The orbit of a periodic point is finite. -/
theorem orbit_finite {T : X → X} {p : X} (hp : Periodic T p) : (orbit T p).Finite := by
  obtain ⟨n, n1, h⟩ := hp
  refine ((Set.finite_Iio n).image fun i => T^[i] p).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i % n, Nat.mod_lt _ n1, ?_⟩
  change T^[i % n] p = T^[i] p
  conv_rhs => rw [← Nat.mod_add_div i n, Function.iterate_add_apply, home h]

/-- If two cycles have a common point, the second start lies on the first cycle. -/
theorem common {T : X → X} {p q : X} (hq : Periodic T q) {i j : ℕ} (e : T^[i] p = T^[j] q) :
    q ∈ orbit T p := by
  obtain ⟨n, n1, h⟩ := hq
  have le : j ≤ n * j := Nat.le_mul_of_pos_left j n1
  refine ⟨n * j - j + i, ?_⟩
  change T^[n * j - j + i] p = q
  rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel le, home h]

variable [MetricSpace X]

/-- Step 1, first half: there are two cycles without a common point. -/
theorem two_cycles [Infinite X] {T : X → X}
    (per : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ p ∈ U, Periodic T p) :
    ∃ p q, Periodic T p ∧ Periodic T q ∧ ∀ i j : ℕ, T^[i] p ≠ T^[j] q := by
  by_contra no
  push Not at no
  obtain ⟨p, -, hp⟩ := per Set.univ isOpen_univ Set.univ_nonempty
  have fin := orbit_finite hp
  -- the complement of the only cycle is open and has no periodic point, so it is empty
  have empty : ¬ (orbit T p)ᶜ.Nonempty := by
    intro ne
    obtain ⟨q, hq, pq⟩ := per _ fin.isClosed.isOpen_compl ne
    obtain ⟨i, j, e⟩ := no p q hp pq
    exact hq (common pq e)
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at empty
  exact Set.infinite_univ (empty ▸ fin)

/-- Step 1: every point is at least `4c` away from all points of some cycle. -/
theorem distant_cycle [Infinite X] {T : X → X}
    (per : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ p ∈ U, Periodic T p) :
    ∃ c > 0, ∀ x : X, ∃ q, Periodic T q ∧ ∀ i : ℕ, 4 * c ≤ dist x (T^[i] q) := by
  obtain ⟨p, q, hp, hq, apart⟩ := two_cycles per
  -- the least distance `η` between the two cycles
  obtain ⟨⟨a, b⟩, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, least⟩ :=
    Set.exists_min_image (orbit T p ×ˢ orbit T q) (fun z => dist z.1 z.2)
      ((orbit_finite hp).prod (orbit_finite hq)) ⟨(p, q), ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  set η := dist (T^[i] p) (T^[j] q) with hη
  have η0 : 0 < η := dist_pos.mpr (apart i j)
  refine ⟨η / 8, by positivity, fun x => ?_⟩
  by_contra no
  push Not at no
  obtain ⟨k, hk⟩ := no p hp
  obtain ⟨l, hl⟩ := no q hq
  have low : η ≤ dist (T^[k] p) (T^[l] q) := least (T^[k] p, T^[l] q) ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  have tri := dist_triangle_left (T^[k] p) (T^[l] q) x
  linarith

/-- Step 2: a neighbour `y` of `x` that follows the cycle of `q` for `n` steps from a time `k` on. -/
theorem follower {T : X → X} (hT : Continuous T)
    (tr : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, ∃ u ∈ U, T^[n] u ∈ V)
    (x q : X) {ε c : ℝ} (ε0 : 0 < ε) (c0 : 0 < c) (n : ℕ) :
    ∃ y, dist x y < ε ∧ ∃ k : ℕ, ∀ i ≤ n, dist (T^[k + i] y) (T^[i] q) < c := by
  let V : Set X := ⋂ i ∈ Set.Iic n, {z | dist (T^[i] z) (T^[i] q) < c}
  have oV : IsOpen V := (Set.finite_Iic n).isOpen_biInter fun i _ =>
    isOpen_lt ((hT.iterate i).dist continuous_const) continuous_const
  have qV : q ∈ V := Set.mem_iInter₂.mpr fun i _ => by simpa using c0
  obtain ⟨k, y, hy, h⟩ := tr (Metric.ball x ε) V Metric.isOpen_ball oV
    ⟨x, Metric.mem_ball_self ε0⟩ ⟨q, qV⟩
  refine ⟨y, by rwa [dist_comm], k, fun i hi => ?_⟩
  have := Set.mem_iInter₂.mp h i hi
  rwa [Set.mem_ofPred_eq, ← Function.iterate_add_apply, add_comm] at this

/-- Step 3: at some time one of the two neighbours is farther than `c` from the orbit of `x`. -/
theorem moment {T : X → X} {x p q y : X} {ε c : ℝ} (εc : ε ≤ c) {n k : ℕ} (n1 : 1 ≤ n)
    (xp : dist x p < ε) (hp : T^[n] p = p) (far : ∀ i : ℕ, 4 * c ≤ dist x (T^[i] q))
    (near : ∀ i ≤ n, dist (T^[k + i] y) (T^[i] q) < c) :
    ∃ m : ℕ, c < dist (T^[m] x) (T^[m] p) ∨ c < dist (T^[m] x) (T^[m] y) := by
  -- a multiple `m` of `n` with `k ≤ m ≤ k + n`
  obtain ⟨a, l, r⟩ : ∃ a, k ≤ n * a ∧ n * a ≤ k + n := by
    refine ⟨k / n + 1, ?_, ?_⟩
    · exact (Nat.lt_mul_div_succ k n1).le
    · rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le k n) n
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le l
  have pm : T^[n * a] p = p := home hp a
  have yq := near i (by omega)
  rw [← hi] at yq
  have big : 2 * c < dist (T^[n * a] p) (T^[n * a] y) := by
    rw [pm]
    have t1 := dist_triangle4 x p (T^[n * a] y) (T^[i] q)
    have := far i
    linarith
  refine ⟨n * a, ?_⟩
  by_contra no
  push Not at no
  have := dist_triangle_left (T^[n * a] p) (T^[n * a] y) (T^[n * a] x)
  linarith [no.1, no.2]

/-- `top.orbits.dense-cycles.proof` (Banks, Brooks, Cairns, Davis, Stacey): on an infinite metric
space a continuous map that joins any two regions and has a periodic point in every region depends
sensitively on the start. -/
theorem dense_cycles [Infinite X] (T : X → X) (hT : Continuous T)
    (tr : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, ∃ u ∈ U, T^[n] u ∈ V)
    (per : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ p ∈ U, Periodic T p) :
    Sensitive T := by
  obtain ⟨c, c0, hc⟩ := distant_cycle per
  refine ⟨c, c0, fun x ε' ε0' => ?_⟩
  -- for `ε' > c` take the points for `c`
  obtain ⟨ε, ε0, εc, εε⟩ : ∃ ε, 0 < ε ∧ ε ≤ c ∧ ε ≤ ε' :=
    ⟨min ε' c, lt_min ε0' c0, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨p, hp, n, n1, pn⟩ := per (Metric.ball x ε) Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self ε0⟩
  have xp : dist x p < ε := by rwa [dist_comm]
  obtain ⟨q, -, far⟩ := hc x
  obtain ⟨y, xy, k, near⟩ := follower hT tr x q ε0 c0 n
  obtain ⟨m, h | h⟩ := moment εc n1 xp pn far near
  · exact ⟨p, xp.trans_le εε, m, h.le⟩
  · exact ⟨y, xy.trans_le εε, m, h.le⟩

end Arche.Lessons.Next.N14Orbits.DenseCycles
