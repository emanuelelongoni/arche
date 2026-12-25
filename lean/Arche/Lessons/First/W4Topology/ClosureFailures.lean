import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Three false statements about closures

Certificates for `top.nearness.false-intersection.witness`,
`top.nearness.false-infinite-union.witness` and `top.nearness.false-closed-ball.witness`, each with
its section "What is true".
-/

namespace Arche.Lessons.First.W4Topology.ClosureFailures

open Set

universe u v

/-! ## Intersections -/

/-- What is true: the right side is closed and contains `A ∩ B`. -/
theorem closure_inter_subset {X : Type u} [TopologicalSpace X] (A B : Set X) :
    closure (A ∩ B) ⊆ closure A ∩ closure B :=
  closure_minimal (inter_subset_inter subset_closure subset_closure)
    (isClosed_closure.inter isClosed_closure)

/-- Certifies `top.nearness.false-intersection.witness`: `A = (0,1)` and `B = (1,2)`. -/
theorem false_intersection :
    (Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅ ∧ closure (Ioo (0 : ℝ) 1 ∩ Ioo 1 2) = ∅ ∧
      closure (Ioo (0 : ℝ) 1) = Icc 0 1 ∧ closure (Ioo (1 : ℝ) 2) = Icc 1 2 ∧
      closure (Ioo (0 : ℝ) 1) ∩ closure (Ioo 1 2) = {1}) ∧
    (¬ ∀ (X : Type) [TopologicalSpace X] (A B : Set X),
      closure (A ∩ B) = closure A ∩ closure B) ∧
    ∀ (X : Type u) [TopologicalSpace X] (A B : Set X),
      closure (A ∩ B) ⊆ closure A ∩ closure B := by
  have h0 : Ioo (0 : ℝ) 1 ∩ Ioo 1 2 = ∅ :=
    eq_empty_of_forall_notMem fun x hx => lt_asymm hx.1.2 hx.2.1
  have h1 : closure (Ioo (0 : ℝ) 1 ∩ Ioo 1 2) = ∅ := by rw [h0, closure_empty]
  have hA : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (by norm_num)
  have hB : closure (Ioo (1 : ℝ) 2) = Icc 1 2 := closure_Ioo (by norm_num)
  have h2 : closure (Ioo (0 : ℝ) 1) ∩ closure (Ioo 1 2) = {1} := by
    rw [hA, hB]
    ext x
    constructor
    · intro hx
      exact le_antisymm hx.1.2 hx.2.1
    · rintro rfl
      constructor <;> constructor <;> norm_num
  refine ⟨⟨h0, h1, hA, hB, h2⟩, fun h => ?_, fun X _ A B => closure_inter_subset A B⟩
  have := h ℝ (Ioo 0 1) (Ioo 1 2)
  rw [h1, h2] at this
  exact (singleton_nonempty (1 : ℝ)).ne_empty this.symm

/-! ## Infinite unions -/

/-- What is true: the right side is a closed set that contains each `A i`. -/
theorem iUnion_closure_subset {X : Type u} [TopologicalSpace X] {ι : Type v} (A : ι → Set X) :
    ⋃ i, closure (A i) ⊆ closure (⋃ i, A i) :=
  iUnion_subset fun i => closure_minimal ((subset_iUnion A i).trans subset_closure)
    isClosed_closure

/-- The set `{1/(n+1)}`, for `n = 0, 1, 2, …`. -/
noncomputable def point (n : ℕ) : Set ℝ := {1 / ((n : ℝ) + 1)}

/-- Certifies `top.nearness.false-infinite-union.witness`. The third line is the remark on the
argument for finitely many sets: the ball around `0` with the radius `1/(n+1)` is the largest that
avoids the point, and only `0` lies in all these balls. -/
theorem false_infinite_union :
    ((∀ n, IsClosed (point n)) ∧ ⋃ n, closure (point n) = range (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∧
      (0 : ℝ) ∉ ⋃ n, closure (point n) ∧ (0 : ℝ) ∈ closure (⋃ n, point n)) ∧
    ((∀ (n : ℕ) (r : ℝ), Disjoint (Metric.ball 0 r) (point n) ↔ r ≤ 1 / ((n : ℝ) + 1)) ∧
      ⋂ n : ℕ, Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)) = {0}) ∧
    (¬ ∀ (X : Type) [TopologicalSpace X] (ι : Type) (A : ι → Set X),
      closure (⋃ i, A i) = ⋃ i, closure (A i)) ∧
    ∀ (X : Type u) [TopologicalSpace X] (ι : Type v) (A : ι → Set X),
      ⋃ i, closure (A i) ⊆ closure (⋃ i, A i) := by
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hc : ∀ n, IsClosed (point n) := fun n => isClosed_singleton
  have hU : ⋃ n, closure (point n) = range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    simp_rw [fun n => (hc n).closure_eq]
    exact iUnion_singleton_eq_range _
  have h0 : (0 : ℝ) ∉ ⋃ n, closure (point n) := by
    rw [hU]
    rintro ⟨n, hn⟩
    exact (pos n).ne' hn
  have h1 : (0 : ℝ) ∈ closure (⋃ n, point n) := by
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨_, mem_iUnion.2 ⟨n, rfl⟩, ?_⟩
    rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_pos (pos n)]
  refine ⟨⟨hc, hU, h0, h1⟩, ⟨fun n r => ?_, ?_⟩, fun h => ?_,
    fun X _ ι A => iUnion_closure_subset A⟩
  · rw [point, disjoint_singleton_right, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (pos n), not_lt]
  · ext x
    simp only [mem_iInter, Metric.mem_ball, Real.dist_eq, sub_zero, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      exact lt_asymm hn (h n)
    · rintro rfl n
      rw [abs_zero]
      exact pos n
  · exact h0 (h ℝ ℕ point ▸ h1)

/-! ## Closed balls -/

/-- What is true: `{y | d(y,x) ≤ r}` is closed, since `B(z, d(z,x) - r)` avoids it. -/
theorem isClosed_rim {X : Type u} [MetricSpace X] (x : X) (r : ℝ) :
    IsClosed {y | dist y x ≤ r} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  have hz' : r < dist z x := not_le.1 hz
  refine ⟨dist z x - r, sub_pos.2 hz', fun y hy hyr => ?_⟩
  have h1 : dist z y < dist z x - r := Metric.mem_ball'.1 hy
  have h2 : dist y x ≤ r := hyr
  linarith [dist_triangle z y x]

/-- What is true: so it contains the closure of the ball. -/
theorem closure_ball_subset {X : Type u} [MetricSpace X] (x : X) (r : ℝ) :
    closure (Metric.ball x r) ⊆ {y | dist y x ≤ r} :=
  closure_minimal (fun _ hy => (Metric.mem_ball.1 hy).le) (isClosed_rim x r)

/-- What is true: in `ℝⁿ` the two sets are equal, by the points `x + t(y - x)`. -/
theorem closure_ball_euclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball x r) = {y | dist y x ≤ r} := by
  apply Subset.antisymm (closure_ball_subset x r)
  intro y hy
  rcases lt_or_eq_of_le (show dist y x ≤ r from hy) with h | h
  · exact subset_closure h
  rw [dist_eq_norm] at h
  refine Metric.mem_closure_iff.2 fun e he => ?_
  -- choose `t` with `0 < t < 1` and `(1 - t) r < e`
  obtain ⟨t, ht, ht1⟩ := exists_between (show max 0 (1 - e / r) < 1 from
    max_lt one_pos (by linarith [div_pos he hr]))
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have hte : (1 - t) * r < e := by
    rw [← lt_div_iff₀ hr]
    linarith [(le_max_right 0 (1 - e / r)).trans_lt ht]
  refine ⟨x + t • (y - x), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, h, Real.norm_of_nonneg ht0.le]
    nlinarith
  · have : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
    rw [dist_eq_norm, this, norm_smul, h, Real.norm_of_nonneg (by linarith)]
    exact hte

/-- The distance with the values `0` and `1`. -/
noncomputable abbrev zeroOne (X : Type u) : MetricSpace X := by
  classical
  exact
  { dist := fun x y => if x = y then 0 else 1
    dist_self := fun x => ite_eq_left rfl
    dist_comm := fun x y => by simp only [eq_comm]
    dist_triangle := fun x y z => by
      by_cases h1 : x = y
      · subst h1; simp
      · by_cases h2 : y = z
        · subst h2; simp
        · simp only [ite_eq_right h1, ite_eq_right h2]
          split_ifs <;> norm_num
    eq_of_dist_eq_zero := fun {x y} h => by
      by_contra hne
      simp [hne] at h }

/-- The witness: with this distance `B(x,1) = {x}` is its own closure, and all points have distance
at most `1` from `x`. -/
theorem zeroOne_ball (X : Type u) (x : X) :
    letI := zeroOne X
    (∀ y, y ≠ x → dist y x = 1) ∧ Metric.ball x 1 = {x} ∧ closure (Metric.ball x 1) = {x} ∧
      {y | dist y x ≤ 1} = univ := by
  let _ := zeroOne X
  have d1 : ∀ y z : X, y ≠ z → dist y z = 1 := fun y z h => ite_eq_right h
  have hball : ∀ z : X, Metric.ball z 1 = {z} := fun z => by
    ext y
    rw [Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      exact (d1 y z hne ▸ h).false
    · rintro rfl
      rw [dist_self]
      exact one_pos
  refine ⟨fun y => d1 y x, hball x, ?_, ?_⟩
  · apply Subset.antisymm _ (by rw [hball x]; exact subset_closure)
    intro y hy
    -- the ball `B(y,1) = {y}` meets `B(x,1) = {x}` only for `y = x`
    obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.1 hy 1 one_pos
    rw [hball x] at ha
    have : a ∈ Metric.ball y 1 := Metric.mem_ball'.2 hya
    rw [hball y] at this
    exact (mem_singleton_iff.1 this).symm.trans ha
  · refine eq_univ_of_forall fun y => ?_
    change dist y x ≤ 1
    by_cases h : y = x
    · rw [h, dist_self]
      exact zero_le_one
    · exact (d1 y x h).le

/-- Certifies `top.nearness.false-closed-ball.witness`: every set with two points refutes the claim
with the distance `0` or `1`; and the section "What is true". -/
theorem false_closed_ball :
    (∀ (X : Type u) (x y : X), y ≠ x →
      letI := zeroOne X
      Metric.ball x 1 = {x} ∧ closure (Metric.ball x 1) = {x} ∧ {z | dist z x ≤ 1} = univ ∧
        closure (Metric.ball x 1) ≠ {z | dist z x ≤ 1}) ∧
    (¬ ∀ (X : Type) [MetricSpace X] (x : X) (r : ℝ), 0 < r →
      closure (Metric.ball x r) = {y | dist y x ≤ r}) ∧
    (∀ (X : Type u) [MetricSpace X] (x : X) (r : ℝ),
      IsClosed {y | dist y x ≤ r} ∧ closure (Metric.ball x r) ⊆ {y | dist y x ≤ r}) ∧
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      closure (Metric.ball x r) = {y | dist y x ≤ r} := by
  have key : ∀ (X : Type _) (x y : X), y ≠ x →
      letI := zeroOne X
      closure (Metric.ball x 1) ≠ {z | dist z x ≤ 1} := by
    intro X x y hy h
    let _ := zeroOne X
    obtain ⟨-, -, h2, h3⟩ := zeroOne_ball X x
    rw [h2, h3] at h
    exact hy (h ▸ mem_univ y : y ∈ ({x} : Set X))
  refine ⟨fun X x y hy => ?_, fun h => ?_, fun X _ x r => ⟨isClosed_rim x r,
    closure_ball_subset x r⟩, fun n x r hr => closure_ball_euclidean n x hr⟩
  · obtain ⟨-, h1, h2, h3⟩ := zeroOne_ball X x
    exact ⟨h1, h2, h3, key X x y hy⟩
  · let _ := zeroOne Bool
    obtain ⟨-, -, h2, h3⟩ := zeroOne_ball Bool true
    have := h Bool true 1 one_pos
    rw [h2, h3] at this
    exact Bool.false_ne_true (this ▸ mem_univ false : false ∈ ({true} : Set Bool))

end Arche.Lessons.First.W4Topology.ClosureFailures
