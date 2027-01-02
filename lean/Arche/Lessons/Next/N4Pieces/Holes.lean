import Arche.Lessons.Topology.MissingDistance
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Countably many holes do not stop a walker in a space of dimension at least two. There is one route
for every real number, two routes meet only at the ends, and each hole spoils at most one.
-/

namespace Arche.Lessons.Next.N4Pieces.Holes
open Set
open scoped RealInnerProductSpace

/-- The space `ℝⁿ` with its usual distance. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p q v x : Space n} {t t' : ℝ}

/-- The point `m_t = (p + q) / 2 + t v`. -/
noncomputable def middle (p q v : Space n) (t : ℝ) : Space n := (1 / 2 : ℝ) • (p + q) + t • v

/-- The route from `p` to `m_t` to `q`. -/
noncomputable def route (p q v : Space n) (t : ℝ) : Set (Space n) :=
  segment ℝ p (middle p q v t) ∪ segment ℝ (middle p q v t) q

/-- Since `n ≥ 2`, there is a vector `v ≠ 0` orthogonal to a given one. -/
theorem exists_orthogonal (hn : 2 ≤ n) (u : Space n) : ∃ v : Space n, v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ {u}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({u} : Set (Space n))
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨v, h0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv⟩

/-- Step 1. The two coordinates `α`, `β` of a point of the plane through `p`, `q` and `p + v` are
determined by the point. -/
theorem coordinates {u : Space n} (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫ = 0) {α β α' β' : ℝ}
    (h : p + α • u + β • v = p + α' • u + β' • v) : α = α' ∧ β = β' := by
  have h' : α • u + β • v = α' • u + β' • v := by
    rw [add_assoc, add_assoc] at h
    exact add_left_cancel h
  constructor
  · have := congrArg (fun z => ⟪u, z⟫) h'
    simp only [inner_add_right, inner_smul_right, huv, mul_zero, add_zero] at this
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hu) this
  · have := congrArg (fun z => ⟪v, z⟫) h'
    simp only [inner_add_right, inner_smul_right, real_inner_comm u v, huv, mul_zero,
      zero_add] at this
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) this

/-- Step 1. The points of the segment from `p` to `m_t`. -/
theorem first_half : x ∈ segment ℝ p (middle p q v t) ↔
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 / 2 ∧ x = p + α • (q - p) + (2 * α * t) • v := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨θ / 2, by linarith, by linarith, ?_⟩
    simp only [middle]
    module
  · rintro ⟨α, h0, h1, rfl⟩
    refine ⟨2 * α, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [middle]
    module

/-- Step 1. The points of the segment from `m_t` to `q`. -/
theorem second_half : x ∈ segment ℝ (middle p q v t) q ↔
    ∃ α : ℝ, 1 / 2 ≤ α ∧ α ≤ 1 ∧ x = p + α • (q - p) + (2 * (1 - α) * t) • v := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨(1 + θ) / 2, by linarith, by linarith, ?_⟩
    simp only [middle]
    module
  · rintro ⟨α, h0, h1, rfl⟩
    refine ⟨2 * α - 1, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [middle]
    module

/-- Step 1. A point of a route other than `p` and `q` has `0 < α < 1`, and then `β` is `t` times a
positive number that depends only on `α`. -/
theorem on_route (hx : x ∈ route p q v t) (hp : x ≠ p) (hq : x ≠ q) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ x = p + α • (q - p) + (2 * min α (1 - α) * t) • v := by
  rcases hx with h | h
  · obtain ⟨α, h0, h1, rfl⟩ := first_half.mp h
    refine ⟨α, lt_of_le_of_ne h0 ?_, by linarith, by rw [min_eq_left (by linarith)]⟩
    rintro rfl
    exact hp (by module)
  · obtain ⟨α, h0, h1, rfl⟩ := second_half.mp h
    refine ⟨α, by linarith, lt_of_le_of_ne h1 ?_, by rw [min_eq_right (by linarith)]⟩
    rintro rfl
    exact hq (by module)

/-- Step 1. A point other than `p` and `q` lies on at most one route. -/
theorem one_route (hpq : p ≠ q) (hv : v ≠ 0) (huv : ⟪q - p, v⟫ = 0) (hx : x ∈ route p q v t)
    (hx' : x ∈ route p q v t') (hp : x ≠ p) (hq : x ≠ q) : t = t' := by
  obtain ⟨α, h0, h1, e⟩ := on_route hx hp hq
  obtain ⟨α', _, _, e'⟩ := on_route hx' hp hq
  obtain ⟨rfl, h⟩ := coordinates (sub_ne_zero.mpr hpq.symm) hv huv (e.symm.trans e')
  have : 0 < min α (1 - α) := lt_min h0 (by linarith)
  exact mul_left_cancel₀ (by positivity) h

/-- Step 1. Two different routes have only `p` and `q` in common. -/
theorem routes_meet (hpq : p ≠ q) (hv : v ≠ 0) (huv : ⟪q - p, v⟫ = 0) (h : t ≠ t') :
    route p q v t ∩ route p q v t' = {p, q} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact h (one_route hpq hv huv h1 h2 hx.1 hx.2)
  · rintro (rfl | rfl)
    · exact ⟨.inl (left_mem_segment ..), .inl (left_mem_segment ..)⟩
    · exact ⟨.inr (right_mem_segment ..), .inr (right_mem_segment ..)⟩

/-- Step 2. The numbers whose route meets `D` form a countable set, so some route misses `D`. -/
theorem free_route (hn : 2 ≤ n) {D : Set (Space n)} (hD : D.Countable) (hp : p ∉ D) (hq : q ∉ D)
    (hpq : p ≠ q) : ∃ m, Disjoint (segment ℝ p m) D ∧ Disjoint (segment ℝ m q) D := by
  obtain ⟨v, hv, huv⟩ := exists_orthogonal hn (q - p)
  let S : Set ℝ := {t | (route p q v t ∩ D).Nonempty}
  have hS : S.Countable := by
    choose! hole hh using fun t (ht : t ∈ S) => ht
    refine MapsTo.countable_of_injOn (f := hole) (fun t ht => (hh t ht).2) ?_ hD
    intro t ht t' ht' e
    have h1 := hh t ht
    have h2 := hh t' ht'
    rw [← e] at h2
    exact one_route hpq hv huv h1.1 h2.1 (fun e => hp (e ▸ h1.2)) (fun e => hq (e ▸ h1.2))
  obtain ⟨t, -, ht⟩ :=
    (Arche.Lessons.Topology.MissingDistance.intervalUncountable zero_lt_one).2 S hS
  refine ⟨middle p q v t, ?_, ?_⟩ <;> refine disjoint_left.mpr fun x hx hxD => ht ⟨x, ?_, hxD⟩
  · exact .inl hx
  · exact .inr hx

/-- Step 2. The space is not countable, so something is left. -/
theorem something_left (hn : 2 ≤ n) {D : Set (Space n)} (hD : D.Countable) : Dᶜ.Nonempty := by
  obtain ⟨v, hv, -⟩ := exists_orthogonal hn 0
  have h : ((fun t : ℝ => t • v) ⁻¹' D).Countable :=
    hD.preimage_of_injOn (smul_left_injective ℝ hv).injOn
  obtain ⟨t, -, ht⟩ :=
    (Arche.Lessons.Topology.MissingDistance.intervalUncountable zero_lt_one).2 _ h
  exact ⟨t • v, ht⟩

/-- Step 2. Two points outside `D` are joined by a path outside `D`. -/
theorem joined (hn : 2 ≤ n) {D : Set (Space n)} (hD : D.Countable) (hp : p ∉ D) (hq : q ∉ D) :
    JoinedIn Dᶜ p q := by
  by_cases hpq : p = q
  · exact hpq ▸ JoinedIn.refl hp
  obtain ⟨m, h1, h2⟩ := free_route hn hD hp hq hpq
  exact (JoinedIn.of_segment_subset h1.subset_compl_right).trans
    (JoinedIn.of_segment_subset h2.subset_compl_right)

/-- Step 2, the last sentence of part (a). -/
theorem path_connected (hn : 2 ≤ n) {D : Set (Space n)} (hD : D.Countable) :
    IsPathConnected Dᶜ := by
  obtain ⟨p, hp⟩ := something_left hn hD
  exact ⟨p, hp, fun {_} hq => joined hn hD hp hq⟩

/-- Step 3, part (b). A path around the points of height `c` would jump over the height `c`. -/
theorem heights (hn : 2 ≤ n) {f : Space n → ℝ} (hf : Continuous f) {c : ℝ} (hp : f p < c)
    (hq : c < f q) : ¬ {x | f x = c}.Countable := by
  intro hD
  obtain ⟨γ, hγ⟩ := joined (p := p) (q := q) hn hD (fun h : f p = c => hp.ne h)
    (fun h : f q = c => hq.ne' h)
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (hf.comp γ.continuous)
    ⟨0, by simpa using hp.le⟩ ⟨1, by simpa using hq.le⟩
  exact hγ s hs

/-- Step 4, part (c). An injective function would take a value between two values only once. -/
theorem not_injective (hn : 2 ≤ n) {f : Space n → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  intro inj
  obtain ⟨v, hv, -⟩ := exists_orthogonal hn 0
  have key : ∀ p q : Space n, f p < f q → False := fun p q h => by
    obtain ⟨c, h1, h2⟩ := exists_between h
    refine heights hn hf h1 h2 (Subsingleton.countable (s := {x | f x = c}) ?_)
    exact fun x (hx : f x = c) y (hy : f y = c) => inj (hx.trans hy.symm)
  rcases lt_or_gt_of_ne (inj.ne hv) with h | h
  · exact key _ _ h
  · exact key _ _ h

/-- `top.connected.countable-holes.proof`: for `n ≥ 2`, (a) two points outside a countable set `D`
are joined by two segments outside `D`, and the rest is path connected, (b) a continuous function
takes each value strictly between two of its values uncountably often, (c) no continuous function is
injective, and the space is not homeomorphic to the line. -/
theorem countable_holes (n : ℕ) (hn : 2 ≤ n) :
    (∀ D : Set (Space n), D.Countable →
      (∀ p q, p ∉ D → q ∉ D → p ≠ q →
        ∃ m, Disjoint (segment ℝ p m) D ∧ Disjoint (segment ℝ m q) D) ∧
      IsPathConnected Dᶜ) ∧
    (∀ f : Space n → ℝ, Continuous f → ∀ c, (∃ p, f p < c) → (∃ q, c < f q) →
      ¬ {x | f x = c}.Countable) ∧
    (∀ f : Space n → ℝ, Continuous f → ¬ Function.Injective f) ∧
    IsEmpty (Space n ≃ₜ ℝ) :=
  ⟨fun _ hD => ⟨fun _ _ hp hq hpq => free_route hn hD hp hq hpq, path_connected hn hD⟩,
    fun _ hf _ ⟨_, hp⟩ ⟨_, hq⟩ => heights hn hf hp hq,
    fun _ hf => not_injective hn hf,
    ⟨fun h => not_injective hn h.continuous h.injective⟩⟩

end Arche.Lessons.Next.N4Pieces.Holes
