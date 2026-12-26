import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! Countably many functions that tell the points of a compact space apart add up to a distance. -/

open Set Topology

namespace Arche.Lessons.Next.N4Functions.CountableDistance

universe u

/-- The topology `t` of `X` comes from a distance. -/
def FromDistance (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t

/-- Any two different points have different values under one of the functions. -/
def TellsApart {X : Type u} [TopologicalSpace X] {ι : Type*} (f : ι → C(X, unitInterval)) : Prop :=
  ∀ x y, x ≠ y → ∃ n, f n x ≠ f n y

variable {X : Type u} [t : TopologicalSpace X]

/-- The term with the number `n`, counted from `0`, so that the weights are `1/2, 1/4, 1/8, …`. -/
noncomputable def term (f : ℕ → C(X, unitInterval)) (n : ℕ) (x y : X) : ℝ :=
  |(f n x : ℝ) - f n y| / 2 ^ (n + 1)

/-- The sum of all differences with weights. -/
noncomputable def d (f : ℕ → C(X, unitInterval)) (x y : X) : ℝ := ∑' n, term f n x y

variable (f : ℕ → C(X, unitInterval))

theorem term_nonneg (n : ℕ) (x y : X) : 0 ≤ term f n x y := by unfold term; positivity

/-- Step 1. The terms are at most `1/2, 1/4, 1/8, …`. -/
theorem term_le (n : ℕ) (x y : X) : term f n x y ≤ 1 / 2 ^ (n + 1) := by
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
  have hx := (f n x).2
  have hy := (f n y).2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem weights : Summable fun n : ℕ => (1 : ℝ) / 2 ^ (n + 1) := by
  have := (summable_geometric_two).mul_left (1 / 2 : ℝ)
  refine this.congr fun n => ?_
  rw [pow_succ, one_div_pow]; field_simp

/-- Step 1. The sum converges. -/
theorem summable (x y : X) : Summable fun n => term f n x y :=
  weights.of_nonneg_of_le (fun n => term_nonneg f n x y) fun n => term_le f n x y

/-- Step 1. The sum is `0` only if all functions agree at `x` and `y`, that is, for `x = y`. -/
theorem eq_of_zero {f : ℕ → C(X, unitInterval)} (sep : TellsApart f) {x y : X}
    (h : d f x y = 0) : x = y := by
  by_contra ne
  obtain ⟨n, hn⟩ := sep x y ne
  have total : HasSum (fun n => term f n x y) 0 := by
    have := (summable f x y).hasSum
    rwa [show ∑' n, term f n x y = 0 from h] at this
  have zero := congrFun ((hasSum_zero_iff_of_nonneg fun n => term_nonneg f n x y).mp total) n
  have : |(f n x : ℝ) - f n y| = 0 := by
    have hp : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    simpa [term, hp] using zero
  exact hn (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp this)))

/-- Step 1. The sum is symmetric. -/
theorem symm (x y : X) : d f x y = d f y x :=
  tsum_congr fun n => by unfold term; rw [abs_sub_comm]

/-- Step 1. The triangle inequality holds for every term, so it holds for the sum. -/
theorem triangle (x y z : X) : d f x z ≤ d f x y + d f y z := by
  unfold d
  rw [← (summable f x y).tsum_add (summable f y z)]
  refine (summable f x z).tsum_le_tsum (fun n => ?_) ((summable f x y).add (summable f y z))
  unfold term
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (by positivity)

/-- Step 1. The distance `d`. -/
@[reducible] noncomputable def metric {f : ℕ → C(X, unitInterval)} (sep : TellsApart f) :
    MetricSpace X where
  dist := d f
  dist_self x := by simp [d, term]
  dist_comm := symm f
  dist_triangle := triangle f
  eq_of_dist_eq_zero := eq_of_zero sep

/-- Step 1. For fixed `x` the function `y ↦ d(x,y)` is the sum of a uniformly convergent series of
continuous functions. -/
theorem d_continuous (x : X) : Continuous (d f x) := by
  refine continuous_tsum (fun n => ?_) weights fun n y => ?_
  · exact ((continuous_const.sub (continuous_subtypeVal.comp (f n).continuous)).abs).div_const _
  · rw [Real.norm_of_nonneg (term_nonneg f n x y)]
    exact term_le f n x y

theorem metric_hausdorff {Y : Type*} (m : MetricSpace Y) :
    @T2Space Y m.toUniformSpace.toTopologicalSpace := inferInstance

/-- What is used of `top.infinity.bijection`: a continuous bijection from a compact space to a
Hausdorff space is a homeomorphism, so the open sets of `X` are the inverse images of those of `Y`. -/
theorem induced_of_bijection {Y : Type*} [CompactSpace X] {tY : TopologicalSpace Y}
    (haus : T2Space Y) {g : X → Y} (cont : Continuous g) (bij : Function.Bijective g) :
    t = tY.induced g :=
  (isHomeomorph_iff_continuous_bijective.mpr ⟨cont, bij⟩).isInducing.eq_induced

/-- Step 1. The balls are open in `X`, so the identity from `X` to `(X,d)` is continuous. It is a
bijection from a compact space to a Hausdorff space, hence a homeomorphism. -/
theorem metric_topology [CompactSpace X] {f : ℕ → C(X, unitInterval)} (sep : TellsApart f) :
    (metric sep).toUniformSpace.toTopologicalSpace = t := by
  let m := metric sep
  have ball_open (x : X) (r : ℝ) : IsOpen[t] {y | d f x y < r} :=
    isOpen_lt (d_continuous f x) continuous_const
  have cont : @Continuous X X t m.toUniformSpace.toTopologicalSpace id := by
    refine @Continuous.mk X X t m.toUniformSpace.toTopologicalSpace _ fun U hU => ?_
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨r, hr, sub⟩ := (@Metric.isOpen_iff X m.toPseudoMetricSpace U).mp hU x hx
    refine ⟨{y | d f x y < r}, fun y hy => sub ?_, ball_open x r, ?_⟩
    · change d f y x < r
      rw [symm]; exact hy
    · change d f x x < r
      rw [show d f x x = 0 from m.dist_self x]; exact hr
  have := induced_of_bijection (tY := m.toUniformSpace.toTopologicalSpace) (metric_hausdorff m)
    cont Function.bijective_id
  rw [@induced_id X m.toUniformSpace.toTopologicalSpace] at this
  exact this.symm

/-- Step 2. In a compact metric space some sequence of points comes within `1/k` of every point,
for each `k`: list the centres of finitely many balls of radius `1/k`. -/
theorem centres (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ q : ℕ → X, ∀ k : ℕ, ∀ x, ∃ n, dist x (q n) < 1 / ((k : ℝ) + 1) := by
  have net (k : ℕ) : ∃ T : Finset X, ∀ x, ∃ c ∈ T, dist x c < 1 / ((k : ℝ) + 1) := by
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun c : X => Metric.ball c (1 / ((k : ℝ) + 1))) (fun _ => Metric.isOpen_ball)
      fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
    exact ⟨T, fun x => by simpa using hT (mem_univ x)⟩
  choose T hT using net
  have ne : (⋃ k, (T k : Set X)).Nonempty := by
    obtain ⟨c, hc, _⟩ := hT 0 (Classical.arbitrary X)
    exact ⟨c, mem_iUnion.mpr ⟨0, hc⟩⟩
  obtain ⟨q, hq⟩ := (countable_iUnion fun k => (T k).countable_toSet).exists_eq_range ne
  refine ⟨q, fun k x => ?_⟩
  obtain ⟨c, hc, hd⟩ := hT k x
  have mem : c ∈ range q := hq ▸ mem_iUnion.mpr ⟨k, hc⟩
  obtain ⟨n, rfl⟩ := mem
  exact ⟨n, hd⟩

/-- Step 2. The function `x ↦ min(1, d(x,q))`. -/
noncomputable def near {X : Type u} [MetricSpace X] (q : X) : C(X, unitInterval) where
  toFun x := ⟨min 1 (dist x q), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  continuous_toFun :=
    (continuous_const.min (continuous_id.dist continuous_const)).subtype_mk _

/-- Step 2. (a) implies (b). -/
theorem functions_of_metric (X : Type u) [MetricSpace X] [CompactSpace X] :
    ∃ f : ℕ → C(X, unitInterval), TellsApart f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => ContinuousMap.const X 0, fun x => hX.elim x⟩
  obtain ⟨q, hq⟩ := centres X
  refine ⟨fun n => near (q n), fun x y ne => ?_⟩
  have pos : 0 < min 1 (dist x y / 2) := lt_min one_pos (half_pos (dist_pos.mpr ne))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt pos
  obtain ⟨n, hn⟩ := hq k x
  have small : dist x (q n) < 1 := (hn.trans hk).trans_le (min_le_left _ _)
  have half : dist x (q n) < dist x y / 2 := (hn.trans hk).trans_le (min_le_right _ _)
  have far : dist x (q n) < dist y (q n) := by
    have := dist_triangle_right x y (q n)
    linarith
  refine ⟨n, fun h => ?_⟩
  have h' : min 1 (dist x (q n)) = min 1 (dist y (q n)) := congrArg Subtype.val h
  rw [min_eq_right small.le] at h'
  exact absurd h' (lt_min small far).ne

/-- Certifies `top.functions.countable-distance.proof`. A compact Hausdorff space `X` has a distance
that gives its topology if and only if countably many continuous functions `X → [0,1]` tell its
points apart. For such functions the sum `d` converges, and it is a distance that gives the
topology. (The functions are numbered from `0`, with the weight `1/2^(n+1)`.) -/
theorem countable_distance (X : Type u) [t : TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (FromDistance X ↔ ∃ f : ℕ → C(X, unitInterval), ∀ x y, x ≠ y → ∃ n, f n x ≠ f n y) ∧
    ∀ f : ℕ → C(X, unitInterval), (∀ x y, x ≠ y → ∃ n, f n x ≠ f n y) →
      (∀ x y, Summable fun n => |(f n x : ℝ) - f n y| / 2 ^ (n + 1)) ∧
      ∃ m : MetricSpace X,
        (∀ x y, m.dist x y = ∑' n, |(f n x : ℝ) - f n y| / 2 ^ (n + 1)) ∧
        m.toUniformSpace.toTopologicalSpace = t := by
  refine ⟨⟨?_, fun ⟨f, sep⟩ => ⟨metric sep, metric_topology sep⟩⟩, fun f sep =>
    ⟨summable f, metric sep, fun _ _ => rfl, metric_topology sep⟩⟩
  rintro ⟨m, rfl⟩
  exact functions_of_metric X

end Arche.Lessons.Next.N4Functions.CountableDistance
