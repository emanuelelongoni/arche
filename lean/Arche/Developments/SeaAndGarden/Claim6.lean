import Arche.Lessons.First.G1Between.ClosedHull

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.between.wall.sea-and-garden`, stated in the section "All
differences at once": the nearest point, finitely many differences, and the step to all of them.

`ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with the usual dot product `⟪u, x⟫` and length.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Arche.Developments.SeaAndGarden.Claim6

open Arche.Lessons.First.G1Between.Separation (differences differences_closed)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right-hand side of the inequality of the page. -/
theorem expand (p m : E) (t : ℝ) :
    ‖p + t • (m - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, m - p⟫ + t ^ 2 * ‖m - p‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- If `0 ≤ 2 t x + t² y` for all `0 < t ≤ 1`, then `x ≥ 0`: divide by `t` and let `t` become
small. -/
theorem small {x y : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * t * x + t ^ 2 * y) : 0 ≤ x := by
  have hl : Tendsto (fun t : ℝ => 2 * x + t * y) (𝓝[>] 0) (𝓝 (2 * x + 0 * y)) :=
    ((by fun_prop : Continuous fun t : ℝ => 2 * x + t * y).tendsto 0).mono_left nhdsWithin_le_nhds
  have : 0 ≤ 2 * x + 0 * y := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    refine nonneg_of_mul_nonneg_right (a := t) ?_ ht.1
    linarith [h t ht.1 ht.2]
  linarith

/-- The nearest point `p` of a convex set: no point of the set is on the near side of the line through
`p` at right angles to `p`. -/
theorem nearest {K : Set E} (cK : Convex ℝ K) (h0 : (0 : E) ∉ K) {p : E} (hp : p ∈ K)
    (hn : ∀ q ∈ K, ‖p‖ ≤ ‖q‖) {m : E} (hm : m ∈ K) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (m - p) ∈ K ∧ ‖p‖ ^ 2 ≤ ‖p + t • (m - p)‖ ^ 2 ∧
      ‖p + t • (m - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, m - p⟫ + t ^ 2 * ‖m - p‖ ^ 2) ∧
    0 ≤ ⟪p, m - p⟫ ∧ ‖p‖ ^ 2 ≤ ⟪p, m⟫ ∧ 0 < ‖p‖ ^ 2 := by
  have h1 : ∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (m - p) ∈ K ∧ ‖p‖ ^ 2 ≤ ‖p + t • (m - p)‖ ^ 2 ∧
      ‖p + t • (m - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, m - p⟫ + t ^ 2 * ‖m - p‖ ^ 2 :=
    fun t ht ht1 => by
      have hK := cK.add_smul_sub_mem hp hm ⟨ht.le, ht1⟩
      exact ⟨hK, pow_le_pow_left₀ (norm_nonneg _) (hn _ hK) 2, expand p m t⟩
  have h2 : 0 ≤ ⟪p, m - p⟫ := small (y := ‖m - p‖ ^ 2) fun t ht ht1 => by
    obtain ⟨-, h, e⟩ := h1 t ht ht1
    linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_self_eq_norm_sq] at h2
    linarith
  · have : p ≠ 0 := by rintro rfl; exact h0 hp
    positivity

variable [FiniteDimensional ℝ E]

/-- A closed set that is not empty has a point nearest to 0. -/
theorem exists_nearest {K : Set E} (hK : IsClosed K) (nK : K.Nonempty) :
    ∃ p ∈ K, ∀ q ∈ K, ‖p‖ ≤ ‖q‖ := by
  obtain ⟨p, hp, h⟩ := Arche.Lessons.Convex.Separation.attain hK nK 0
  exact ⟨p, hp, fun q hq => by simpa using h q hq⟩

/-- For a non-empty finite list of points of `M`, the nearest point of the hull gives `u`. -/
theorem finite_direction {M : Set E} (cM : Convex ℝ M) (h0 : (0 : E) ∉ M) {k : ℕ} (hk : 0 < k)
    (m : Fin k → E) (hm : ∀ i, m i ∈ M) : ∃ u : E, ‖u‖ = 1 ∧ ∀ i, 0 ≤ ⟪u, m i⟫ := by
  have sub : convexHull ℝ (range m) ⊆ M := convexHull_min (range_subset_iff.2 hm) cM
  have mem : ∀ i, m i ∈ convexHull ℝ (range m) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨p, hp, hn⟩ := exists_nearest ((finite_range m).isCompact_convexHull (𝕜 := ℝ)).isClosed
    ⟨_, mem ⟨0, hk⟩⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact h0 (sub hp)
  refine ⟨‖p‖⁻¹ • p, ?_, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
  · obtain ⟨-, -, h1, h2⟩ := nearest (convex_convexHull ℝ _) (fun h => h0 (sub h)) hp hn (mem i)
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (h2.le.trans h1)

/-- The theorem about the sphere: from "any finitely many" to "all". -/
theorem sphere_family {ι : Type*} [Nonempty ι] (F : ι → Set E) (hF : ∀ i, IsClosed (F i))
    (hS : ∀ i, F i ⊆ sphere 0 1)
    (h : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, F i).Nonempty) : (⋂ i, F i).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, -, hx⟩ := (isCompact_sphere (0 : E) 1).inter_iInter_nonempty F hF fun s => by
    obtain ⟨x, hx⟩ := h (insert i₀ s) (Finset.insert_nonempty _ _)
    rw [mem_iInter₂] at hx
    exact ⟨x, hS i₀ (hx i₀ (Finset.mem_insert_self _ _)),
      mem_iInter₂.2 fun i hi => hx i (Finset.mem_insert_of_mem hi)⟩
  exact ⟨x, hx⟩

/-- One vector `u` for all of `M`: the sets `{u : |u| = 1, u · m ≥ 0}` have a common point. -/
theorem direction {M : Set E} (cM : Convex ℝ M) (h0 : (0 : E) ∉ M) (nM : M.Nonempty) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ m ∈ M, 0 ≤ ⟪u, m⟫ := by
  have := nM.to_subtype
  obtain ⟨u, hu⟩ := sphere_family (fun m : M => sphere (0 : E) 1 ∩ {u : E | 0 ≤ ⟪u, (m : E)⟫})
    (fun m => isClosed_sphere.inter (isClosed_le continuous_const (by fun_prop)))
    (fun m => inter_subset_left) fun s hs => by
      let e := s.equivFin.symm
      obtain ⟨u, hu, h⟩ := finite_direction cM h0 hs.card_pos (fun i => ((e i : M) : E))
        fun i => (e i : M).2
      refine ⟨u, mem_iInter₂.2 fun m hm => ⟨by simpa using hu, ?_⟩⟩
      simpa [e] using h (s.equivFin ⟨m, hm⟩)
  rw [mem_iInter] at hu
  obtain ⟨m₀, h₀⟩ := nM
  exact ⟨u, by simpa using (hu ⟨m₀, h₀⟩).1, fun m hm => (hu ⟨m, hm⟩).2⟩

end

/-- The claim `m6`. -/
theorem certificate (n : ℕ) :
    -- a closed set that is not empty has a point nearest to 0
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsClosed K → K.Nonempty →
      ∃ p ∈ K, ∀ q ∈ K, ‖p‖ ≤ ‖q‖) ∧
    -- if `K` is convex, 0 is not in `K` and `p` is such a point, then for all `m` in `K` ...
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → 0 ∉ K → ∀ p ∈ K, (∀ q ∈ K, ‖p‖ ≤ ‖q‖) →
      ∀ m ∈ K,
      -- ... the inequality of the page holds for `0 < t ≤ 1`
      (∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (m - p) ∈ K ∧ ‖p‖ ^ 2 ≤ ‖p + t • (m - p)‖ ^ 2 ∧
        ‖p + t • (m - p)‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, m - p⟫ + t ^ 2 * ‖m - p‖ ^ 2) ∧
      -- ... and so `p · (m - p) ≥ 0` and `p · m ≥ |p|² > 0`
      0 ≤ ⟪p, m - p⟫ ∧ ‖p‖ ^ 2 ≤ ⟪p, m⟫ ∧ 0 < ‖p‖ ^ 2) ∧
    -- finitely many points `m_1, ..., m_k` (`k ≥ 1`) of a convex set `M` that does not contain 0
    (∀ M : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ M → 0 ∉ M → ∀ k : ℕ, 0 < k →
      ∀ m : Fin k → EuclideanSpace ℝ (Fin n), (∀ i, m i ∈ M) →
      IsCompact (convexHull ℝ (range m)) ∧ convexHull ℝ (range m) ⊆ M ∧
      0 ∉ convexHull ℝ (range m) ∧ ∃ u, ‖u‖ = 1 ∧ ∀ i, 0 ≤ ⟪u, m i⟫) ∧
    -- closed subsets of the unit sphere, any finitely many of which have a common point
    (∀ (ι : Type*) [Nonempty ι] (F : ι → Set (EuclideanSpace ℝ (Fin n))), (∀ i, IsClosed (F i)) →
      (∀ i, F i ⊆ sphere 0 1) → (∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, F i).Nonempty) →
      (⋂ i, F i).Nonempty) ∧
    -- one vector `u` for all of `M`
    (∀ M : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ M → 0 ∉ M → M.Nonempty →
      ∃ u, ‖u‖ = 1 ∧ ∀ m ∈ M, 0 ≤ ⟪u, m⟫) ∧
    -- the set of the differences is closed if `A` is closed and `B` compact
    ∀ A B : Set (EuclideanSpace ℝ (Fin n)), IsClosed A → IsCompact B →
      IsClosed (differences A B) := by
  refine ⟨fun K => exists_nearest, fun K cK h0 p hp hn m hm => nearest cK h0 hp hn hm,
    fun M cM h0 k hk m hm => ?_, fun ι _ F => sphere_family F, fun M => direction,
    fun A B => differences_closed⟩
  have sub : convexHull ℝ (range m) ⊆ M := convexHull_min (range_subset_iff.2 hm) cM
  exact ⟨(finite_range m).isCompact_convexHull (𝕜 := ℝ), sub, fun h => h0 (sub h),
    finite_direction cM h0 hk m hm⟩

end Arche.Developments.SeaAndGarden.Claim6
