import Arche.Lessons.IntegralGeometry.HadwigerPolygon

/-!
# Hadwiger's theorem in the plane (`geo.integral.hadwiger`)

Every continuous invariant valuation on the compact convex sets of the plane is `a χ + b P + c A`
with unique numbers `a`, `b`, `c`.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Hadwiger

open Lines Body SharedA Perimeter Polygon

variable {K : Set Plane} {Φ Ω : Set Plane → ℝ}

/-- The unit square has the area `1`. -/
lemma A_square : A (rect 0 1 1) = 1 := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have h2 : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' rect 0 1 1 =
      Icc (0 : Fin 2 → ℝ) 1 := by
    ext x
    simp only [mem_preimage, rect, mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_two]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨h1, h2, h3, h4⟩
  have h3 := h1.measure_preimage (isBody_rect 0 1 1).measurableSet.nullMeasurableSet
  rw [A, ← h3]
  change (volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' rect 0 1 1)).toReal = 1
  rw [h2, Real.volume_Icc_pi]
  simp

/-- A segment has the area `0`. -/
lemma A_segment (x y : Plane) : A (segment ℝ x y) = 0 := by
  -- it lies on a line, so it has no inner points
  obtain ⟨φ, hφ⟩ := exists_polar (y - x)
  refine A_eq_zero (isBody_segment x y) fun ⟨z, hz⟩ => ?_
  obtain ⟨ε, hε, h1, -⟩ := exists_add_mem hz (φ + π / 2)
  have hline : ∀ q ∈ segment ℝ x y, ⟪q, u (φ + π / 2)⟫ = ⟪x, u (φ + π / 2)⟫ := by
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have h2 : ⟪y - x, u (φ + π / 2)⟫ = 0 := by
      rw [hφ, real_inner_smul_left, inner_u]
      simp [cos_add_pi_div_two, sin_add_pi_div_two]
      right; ring
    have h3 : s • x + t • y = x + t • (y - x) := by
      rw [show s = 1 - t by linarith]; module
    rw [h3, inner_add_left, real_inner_smul_left, h2, mul_zero, add_zero]
  have h2 := hline _ h1
  rw [inner_add_left, hline _ (interior_subset hz), real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h2
  simp at h2
  exact hε.ne' h2

/-! ### Step 6 -/

/-- Every nonempty body is a limit of convex hulls of finitely many of its points. -/
theorem exists_polygons (hK : IsBody K) (hne : K.Nonempty) :
    ∃ S : ℕ → Set Plane, (∀ n, (S n).Finite ∧ (S n).Nonempty) ∧
      Tendsto (fun n => hausdorffDist (convexHull ℝ (S n)) K) atTop (𝓝 0) := by
  have key : ∀ n : ℕ, ∃ S : Set Plane, S ⊆ K ∧ S.Finite ∧
      ∀ x ∈ K, ∃ y ∈ S, dist x y ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨S, h1, h2, h3⟩ := hK.1.finite_cover_balls (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    refine ⟨S, h1, h2, fun x hx => ?_⟩
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (h3 hx)
    exact ⟨y, hy, (mem_ball.1 hd).le⟩
  choose S h1 h2 h3 using key
  refine ⟨S, fun n => ⟨h2 n, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := h3 n x hx
    exact ⟨y, hy⟩
  · refine tendsto_dist_of_le (d := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
      (fun n x hx => ⟨x, convexHull_min (h1 n) hK.2 hx, ?_⟩) (fun n x hx => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [dist_self]; positivity
    · obtain ⟨y, hy, hd⟩ := h3 n x hx
      exact ⟨y, subset_convexHull ℝ _ hy, hd⟩

/-- A continuous invariant valuation that vanishes on segments and on the unit square is `0`. -/
theorem eq_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hK : IsBody K) : Ω K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact hΩ.civ.val.empty
  obtain ⟨S, hS, hlim⟩ := exists_polygons hK hne
  have h2 := hΩ.civ.cont _ K (fun n => isBody_convexHull (hS n).1) hK
    (fun n => (hS n).2.convexHull) hne hlim
  simp_rw [fun n => hull_zero hΩ h1 (hS n).1] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- Part (b), existence. -/
theorem exists_coefficients (hΦ : IsCIV Φ) :
    ∃ a b c : ℝ, ∀ K, IsBody K → Φ K = a * χ K + b * P K + c * A K := by
  obtain ⟨a, b, hΨ, hseg⟩ := exists_correction hΦ
  set c := Φ (rect 0 1 1) - a * χ (rect 0 1 1) - b * P (rect 0 1 1) with hc
  have hΩ : IsSimple fun K => Φ K - a * χ K - b * P K - c * A K :=
    ⟨hΨ.sub_mul isCIV_A c, fun x y => by rw [hseg, A_segment]; ring⟩
  refine ⟨a, b, c, fun K hK => ?_⟩
  have := eq_zero hΩ (by rw [A_square, ← hc]; ring) hK
  linarith

/-- Part (b), uniqueness: the values on a point, a segment and a square. -/
theorem coefficients_unique {a b c a' b' c' : ℝ}
    (h : ∀ K, IsBody K → a * χ K + b * P K + c * A K = a' * χ K + b' * P K + c' * A K) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 := h _ (isBody_singleton 0)
  have h1A : A {(0 : Plane)} = 0 := by rw [← segment_same ℝ (0 : Plane), A_segment]
  rw [χ_of_nonempty (singleton_nonempty _), P_singleton, h1A] at h1
  have ha : a = a' := by linarith
  subst ha
  have h2 := h _ (isBody_segment 0 (u 0))
  rw [P_segment, A_segment, dist_zero_left, norm_u] at h2
  have hb : b = b' := by linarith
  subst hb
  have h3 := h _ (isBody_rect 0 1 1)
  rw [A_square] at h3
  exact ⟨rfl, rfl, by linarith⟩

/-- `geo.integral.hadwiger.proof`: (a) `χ`, `P` and `A` are continuous invariant valuations, and
(b) every continuous invariant valuation is `a χ + b P + c A` with unique `a`, `b`, `c`. -/
theorem hadwiger :
    (IsCIV χ ∧ IsCIV P ∧ IsCIV A) ∧
    ∀ Φ : Set Plane → ℝ, IsCIV Φ →
      ∃! q : ℝ × ℝ × ℝ, ∀ K, IsBody K → Φ K = q.1 * χ K + q.2.1 * P K + q.2.2 * A K := by
  refine ⟨⟨isCIV_χ, isCIV_P, isCIV_A⟩, fun Φ hΦ => ?_⟩
  obtain ⟨a, b, c, h⟩ := exists_coefficients hΦ
  refine ⟨(a, b, c), h, ?_⟩
  rintro ⟨a', b', c'⟩ h'
  obtain ⟨rfl, rfl, rfl⟩ := coefficients_unique fun K hK => (h K hK).symm.trans (h' K hK)
  rfl

end Arche.Lessons.IntegralGeometry.Hadwiger
