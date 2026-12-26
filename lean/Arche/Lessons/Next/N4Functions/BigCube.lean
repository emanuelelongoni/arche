import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-! A product of uncountably many copies of `{0,1}` has no distance. -/

open Set Topology

namespace Arche.Lessons.Next.N4Functions.BigCube

universe u

variable {J : Type u}

/-- Step 1. An open set around `x` contains every `y` that agrees with `x` on a certain finite
set of coordinates. -/
theorem finite_part {U : Set (J → Bool)} (hU : IsOpen U) {x : J → Bool} (hx : x ∈ U) :
    ∃ S : Finset J, ∀ y : J → Bool, (∀ j ∈ S, y j = x j) → y ∈ U := by
  obtain ⟨S, W, hW, sub⟩ := isOpen_pi_iff.mp hU x hx
  exact ⟨S, fun y hy => sub fun j hj => by rw [hy j hj]; exact (hW j hj).2⟩

/-- Step 1. Part (a): the union of the finite sets for `1, 1/2, 1/3, …`. -/
theorem countable_part {f : (J → Bool) → ℝ} (hf : Continuous f) (x : J → Bool) :
    ∃ S : Set J, S.Countable ∧ ∀ y : J → Bool, (∀ j ∈ S, y j = x j) → f y = f x := by
  have near (n : ℕ) : ∃ S : Finset J, ∀ y : J → Bool, (∀ j ∈ S, y j = x j) →
      |f y - f x| < 1 / ((n : ℝ) + 1) := by
    have hU : IsOpen {y | |f y - f x| < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (hf.sub continuous_const).abs continuous_const
    have hx : x ∈ {y | |f y - f x| < 1 / ((n : ℝ) + 1)} := by
      change |f x - f x| < 1 / ((n : ℝ) + 1)
      rw [sub_self, abs_zero]; exact Nat.one_div_pos_of_nat
    exact finite_part hU hx
  choose S hS using near
  refine ⟨⋃ n, (S n : Set J), countable_iUnion fun n => (S n).countable_toSet, fun y hy => ?_⟩
  have small (n : ℕ) : |f y - f x| < 1 / ((n : ℝ) + 1) :=
    hS n y fun j hj => hy j (mem_iUnion.mpr ⟨n, hj⟩)
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr ne))
  exact lt_asymm hn (small n)

/-- Step 2. Two different points have different values in some coordinate. -/
theorem hausdorff : T2Space (J → Bool) := by
  refine ⟨fun a b ne => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  have op (c : Bool) : IsOpen {y : J → Bool | y j = c} :=
    (isOpen_discrete ({c} : Set Bool)).preimage
      (continuous_apply j : Continuous fun y : J → Bool => y j)
  exact ⟨_, _, op (a j), op (b j), rfl, rfl,
    disjoint_left.mpr fun y (ha : y j = a j) (hb : y j = b j) => hj (ha.symm.trans hb)⟩

/-- Step 2. If a distance gave the topology, the distance from `x` would not see a change of one
of the coordinates. -/
theorem no_distance [Uncountable J] :
    ¬∃ m : MetricSpace (J → Bool), m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  classical
  rintro ⟨m, hm⟩
  let x : J → Bool := fun _ => false
  have cont : Continuous[Pi.topologicalSpace, _] fun y => m.dist x y := by
    rw [← hm]
    exact @Continuous.dist _ _ m.toPseudoMetricSpace m.toUniformSpace.toTopologicalSpace _ _
      (@continuous_const _ _ m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace x)
      (@continuous_id _ m.toUniformSpace.toTopologicalSpace)
  obtain ⟨S, hS, same⟩ := countable_part cont x
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! all
    exact not_countable_univ (hS.mono fun j _ => all j)
  let y := Function.update x j true
  have ne : x ≠ y := fun h => by
    have := congrFun h j
    simp [x, y] at this
  have zero : m.dist x y = 0 := by
    rw [same y fun i hi => Function.update_of_ne (fun h : i = j => hj (h ▸ hi)) _ _]
    exact m.dist_self x
  exact ne (m.eq_of_dist_eq_zero zero)

/-- Certifies `top.functions.big-cube.proof`. (a) The value at `x` of a continuous function on
`{0,1}^J` depends on countably many coordinates only. (b) If `J` is uncountable, `{0,1}^J` is a
compact Hausdorff space, and no distance gives its topology. -/
theorem big_cube (J : Type u) :
    (∀ f : (J → Bool) → ℝ, Continuous f → ∀ x : J → Bool, ∃ S : Set J, S.Countable ∧
      ∀ y : J → Bool, (∀ j ∈ S, y j = x j) → f y = f x) ∧
    (Uncountable J →
      (¬∃ m : MetricSpace (J → Bool),
        m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) ∧
      CompactSpace (J → Bool) ∧ T2Space (J → Bool)) :=
  ⟨fun _ hf x => countable_part hf x, fun _ => ⟨no_distance, inferInstance, hausdorff⟩⟩

end Arche.Lessons.Next.N4Functions.BigCube
