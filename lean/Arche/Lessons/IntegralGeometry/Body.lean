import Arche.Lessons.IntegralGeometry.Lines
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Width, perimeter, area and distance of plane convex sets (`geo.integral.body`)

`IsBody K` says that the set `K` of the plane is compact and convex; the empty set is allowed.
`h K`, `w K`, `P K`, `A K` are the support function, the width, the perimeter and the area.
All of them are `0` for the empty set. The distance of two nonempty bodies is
`Metric.hausdorffDist`; `isLeast_dist` shows that this is the number `δ` of the text.
-/

open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace ENNReal Pointwise

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Body

open Lines

/-- `K` belongs to `𝒦`: it is a compact convex set of the plane, possibly empty. -/
def IsBody (K : Set Plane) : Prop := IsCompact K ∧ Convex ℝ K

/-- The support function `h_K(θ) = max ⟪x, u θ⟫` over `x ∈ K`. -/
def h (K : Set Plane) (θ : ℝ) : ℝ := sSup ((fun x => ⟪x, u θ⟫) '' K)

/-- The width in the direction `u θ`. -/
def w (K : Set Plane) (θ : ℝ) : ℝ := h K θ + h K (θ + π)

/-- The perimeter. -/
def P (K : Set Plane) : ℝ := ∫ θ in (0 : ℝ)..π, w K θ

/-- The area. -/
def A (K : Set Plane) : ℝ := (volume K).toReal

variable {K L : Set Plane} {θ r c : ℝ} {x : Plane}

lemma IsBody.measurableSet (hK : IsBody K) : MeasurableSet K := hK.1.isClosed.measurableSet

lemma IsBody.volume_ne_top (hK : IsBody K) : volume K ≠ ∞ := hK.1.measure_lt_top.ne

lemma A_nonneg (K : Set Plane) : 0 ≤ A K := ENNReal.toReal_nonneg

lemma ofReal_A (hK : IsBody K) : ENNReal.ofReal (A K) = volume K :=
  ENNReal.ofReal_toReal hK.volume_ne_top

lemma A_mono (hKL : K ⊆ L) (hL : IsBody L) : A K ≤ A L :=
  ENNReal.toReal_mono hL.volume_ne_top (measure_mono hKL)

lemma continuous_inner_u (θ : ℝ) : Continuous fun x : Plane => ⟪x, u θ⟫ := by fun_prop

/-! ### The support function -/

/-- The support function is a maximum. -/
lemma isGreatest_h (hK : IsBody K) (hne : K.Nonempty) (θ : ℝ) :
    IsGreatest ((fun x => ⟪x, u θ⟫) '' K) (h K θ) :=
  (hK.1.image (continuous_inner_u θ)).isGreatest_sSup (hne.image _)

lemma inner_le_h (hK : IsBody K) (hx : x ∈ K) (θ : ℝ) : ⟪x, u θ⟫ ≤ h K θ :=
  (isGreatest_h hK ⟨x, hx⟩ θ).2 ⟨x, hx, rfl⟩

lemma exists_inner_eq_h (hK : IsBody K) (hne : K.Nonempty) (θ : ℝ) :
    ∃ x ∈ K, ⟪x, u θ⟫ = h K θ := (isGreatest_h hK hne θ).1

lemma h_le (hK : IsBody K) (hne : K.Nonempty) (hc : ∀ x ∈ K, ⟪x, u θ⟫ ≤ c) : h K θ ≤ c := by
  obtain ⟨x, hx, he⟩ := exists_inner_eq_h hK hne θ
  exact he ▸ hc x hx

lemma h_eq (hK : IsBody K) (hx : x ∈ K) (hmax : ∀ y ∈ K, ⟪y, u θ⟫ ≤ ⟪x, u θ⟫) :
    h K θ = ⟪x, u θ⟫ :=
  le_antisymm (h_le hK ⟨x, hx⟩ hmax) (inner_le_h hK hx θ)

@[simp] lemma h_empty : h ∅ θ = 0 := by simp [h]
@[simp] lemma w_empty : w ∅ θ = 0 := by simp [w]
@[simp] lemma P_empty : P ∅ = 0 := by simp [P]
@[simp] lemma A_empty : A ∅ = 0 := by simp [A]

lemma h_add_two_pi (K : Set Plane) (θ : ℝ) : h K (θ + 2 * π) = h K θ := by
  simp [h, u_add_two_pi]

lemma h_add_pi (hK : IsBody K) (hx : x ∈ K) (θ : ℝ) : -⟪x, u θ⟫ ≤ h K (θ + π) := by
  simpa [u_add_pi] using inner_le_h hK hx (θ + π)

lemma w_nonneg (hK : IsBody K) (θ : ℝ) : 0 ≤ w K θ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have := inner_le_h hK hx θ
    have := h_add_pi hK hx θ
    unfold w; linarith

lemma h_mono (hL : IsBody L) (hK : IsBody K) (hne : K.Nonempty) (hKL : K ⊆ L) (θ : ℝ) :
    h K θ ≤ h L θ := h_le hK hne fun _ hx => inner_le_h hL (hKL hx) θ

/-- The Lipschitz estimate for the support function. -/
lemma abs_h_sub_le {R : ℝ} (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hR0 : 0 ≤ R) (θ θ' : ℝ) :
    |h K θ - h K θ'| ≤ R * ‖u θ - u θ'‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using mul_nonneg hR0 (norm_nonneg _)
  have key : ∀ α β : ℝ, h K α - h K β ≤ R * ‖u α - u β‖ := fun α β => by
    obtain ⟨x, hx, he⟩ := exists_inner_eq_h hK hne α
    have h1 := inner_le_h hK hx β
    have h2 : ⟪x, u α - u β⟫ ≤ ‖x‖ * ‖u α - u β‖ := real_inner_le_norm _ _
    rw [inner_sub_right] at h2
    have h3 := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg (u α - u β))
    linarith
  rw [abs_sub_le_iff]
  exact ⟨key θ θ', by simpa [norm_sub_rev] using key θ' θ⟩

lemma IsBody.exists_bound (hK : IsBody K) : ∃ R, 0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, h0, hR⟩ := hK.1.isBounded.exists_pos_norm_le
  exact ⟨R, h0, hR⟩

lemma continuous_h (hK : IsBody K) : Continuous (h K) := by
  obtain ⟨R, h0, hR⟩ := hK.exists_bound
  rw [continuous_iff_continuousAt]
  intro θ
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Filter.Tendsto (fun θ' => R * ‖u θ' - u θ‖) (nhds θ) (nhds 0) := by
    have : Continuous fun θ' => R * ‖u θ' - u θ‖ := by
      have := continuous_u
      fun_prop
    simpa using this.tendsto θ
  exact squeeze_zero (fun _ => dist_nonneg) (fun θ' => by
    rw [Real.dist_eq]; exact abs_h_sub_le hK hR h0.le θ' θ) hc

lemma continuous_w (hK : IsBody K) : Continuous (w K) :=
  (continuous_h hK).add ((continuous_h hK).comp (continuous_id.add continuous_const))

/-- The second formula for the perimeter. -/
theorem P_eq (hK : IsBody K) : P K = ∫ θ in (0 : ℝ)..(2 * π), h K θ := by
  have hc := continuous_h hK
  have h1 : ∫ θ in (0 : ℝ)..π, h K (θ + π) = ∫ θ in π..(2 * π), h K θ := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => h K θ) π]
    congr 1 <;> ring
  have hc' : Continuous fun θ => h K (θ + π) := hc.comp (by fun_prop)
  unfold P w
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _)]
  rw [h1, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]

lemma P_nonneg (hK : IsBody K) : 0 ≤ P K :=
  intervalIntegral.integral_nonneg pi_pos.le fun θ _ => w_nonneg hK θ

/-- The width is the length of the shadow. -/
theorem image_inner (hK : IsBody K) (hne : K.Nonempty) (θ : ℝ) :
    (fun x => ⟪x, u θ⟫) '' K = Icc (-h K (θ + π)) (h K θ) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by linarith [h_add_pi hK hx θ], inner_le_h hK hx θ⟩
  · have hc : Convex ℝ ((fun x : Plane => ⟪x, u θ⟫) '' K) :=
      hK.2.is_linear_image (f := fun x : Plane => ⟪x, u θ⟫)
        ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩
    have ho : (Set.image (fun x : Plane => ⟪x, u θ⟫) K).OrdConnected := hc.ordConnected
    obtain ⟨x, hx, he⟩ := exists_inner_eq_h hK hne (θ + π)
    refine ho.out ⟨x, hx, ?_⟩ (exists_inner_eq_h hK hne θ)
    simp only
    rw [← he, u_add_pi, inner_neg_right, neg_neg]

/-! ### Sums and multiples -/

lemma isBody_empty : IsBody ∅ := ⟨isCompact_empty, convex_empty⟩
lemma isBody_singleton (x : Plane) : IsBody {x} := ⟨isCompact_singleton, convex_singleton x⟩
lemma isBody_closedBall (x : Plane) (r : ℝ) : IsBody (closedBall x r) :=
  ⟨isCompact_closedBall x r, convex_closedBall x r⟩
lemma isBody_segment (x y : Plane) : IsBody (segment ℝ x y) := by
  refine ⟨?_, convex_segment x y⟩
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)
lemma IsBody.inter (hK : IsBody K) (hL : IsBody L) : IsBody (K ∩ L) :=
  ⟨hK.1.inter hL.1, hK.2.inter hL.2⟩
lemma IsBody.add (hK : IsBody K) (hL : IsBody L) : IsBody (K + L) :=
  ⟨hK.1.add hL.1, hK.2.add hL.2⟩
lemma IsBody.smul (hK : IsBody K) (r : ℝ) : IsBody (r • K) :=
  ⟨hK.1.smul r, hK.2.smul r⟩
lemma IsBody.neg (hK : IsBody K) : IsBody (-K) := ⟨hK.1.neg, hK.2.neg⟩

lemma isBody_convexHull {S : Set Plane} (hS : S.Finite) : IsBody (convexHull ℝ S) :=
  ⟨hS.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ S⟩

theorem h_add (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) (θ : ℝ) :
    h (K + L) θ = h K θ + h L θ := by
  obtain ⟨x, hx, hxe⟩ := exists_inner_eq_h hK hKn θ
  obtain ⟨y, hy, hye⟩ := exists_inner_eq_h hL hLn θ
  rw [← hxe, ← hye, ← inner_add_left]
  refine h_eq (hK.add hL) (add_mem_add hx hy) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [inner_add_left]
  linarith [inner_le_h hK ha θ, inner_le_h hL hb θ]

theorem h_smul (hK : IsBody K) (hKn : K.Nonempty) (hr : 0 ≤ r) (θ : ℝ) :
    h (r • K) θ = r * h K θ := by
  obtain ⟨x, hx, hxe⟩ := exists_inner_eq_h hK hKn θ
  have hi : ∀ z : Plane, ⟪r • z, u θ⟫ = r * ⟪z, u θ⟫ := fun z => by simp [inner_smul_left]
  rw [← hxe, ← hi]
  refine h_eq (hK.smul r) (smul_mem_smul_set hx) ?_
  rintro _ ⟨a, ha, rfl⟩
  simp only [hi]
  rw [hxe]
  exact mul_le_mul_of_nonneg_left (inner_le_h hK ha θ) hr

@[simp] lemma h_singleton (x : Plane) (θ : ℝ) : h {x} θ = ⟪x, u θ⟫ := by simp [h]

lemma h_closedBall (hr : 0 ≤ r) (θ : ℝ) : h (closedBall 0 r) θ = r := by
  have hm : r • u θ ∈ closedBall (0 : Plane) r := by
    simp [norm_smul, abs_of_nonneg hr]
  have he : ⟪r • u θ, u θ⟫ = r := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
  rw [h_eq (isBody_closedBall 0 r) hm, he]
  intro y hy
  rw [he]
  have := real_inner_le_norm y (u θ)
  rw [norm_u, mul_one] at this
  exact this.trans (by simpa using hy)

/-! ### Perimeters -/

theorem P_add (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    P (K + L) = P K + P L := by
  rw [P_eq (hK.add hL), P_eq hK, P_eq hL, ← intervalIntegral.integral_add
    ((continuous_h hK).intervalIntegrable _ _) ((continuous_h hL).intervalIntegrable _ _)]
  simp_rw [h_add hK hL hKn hLn]

theorem P_smul (hK : IsBody K) (hKn : K.Nonempty) (hr : 0 ≤ r) : P (r • K) = r * P K := by
  rw [P_eq (hK.smul r), P_eq hK, ← intervalIntegral.integral_const_mul]
  simp_rw [h_smul hK hKn hr]

@[simp] lemma P_singleton (x : Plane) : P {x} = 0 := by
  simp [P, w, u_add_pi]

theorem P_closedBall (hr : 0 ≤ r) : P (closedBall 0 r) = 2 * π * r := by
  rw [P_eq (isBody_closedBall 0 r)]
  simp_rw [h_closedBall hr]
  simp

/-- Every function `θ ↦ |⟪v, u θ⟫|` has the integral `2 ‖v‖` over a half turn. -/
theorem integral_abs_inner (v : Plane) : ∫ θ in (0 : ℝ)..π, |⟪v, u θ⟫| = 2 * ‖v‖ := by
  obtain ⟨φ, hφ⟩ := exists_polar v
  have h1 : ∀ θ, |⟪v, u θ⟫| = ‖v‖ * |cos (θ - φ)| := fun θ => by
    conv_lhs => rw [hφ]
    rw [real_inner_smul_left, abs_mul, abs_norm, inner_u, cos_sub]
    simp only [u_zero, u_one]
    ring_nf
  have hper : Function.Periodic (fun x : ℝ => |cos x|) π := fun x => by simp [cos_add_pi]
  have h2 : ∫ θ in (0 : ℝ)..π, |cos (θ - φ)| = 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => |cos x|) φ]
    have := hper.intervalIntegral_add_eq (0 - φ) (-(π / 2))
    rw [show π - φ = 0 - φ + π by ring, this, show -(π / 2) + π = π / 2 by ring]
    rw [intervalIntegral.integral_congr (g := cos)]
    · rw [integral_cos]; simp; norm_num
    · intro x hx
      rw [uIcc_of_le (by linarith [pi_pos])] at hx
      exact abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, h2, mul_comm]

lemma w_segment (x y : Plane) (θ : ℝ) : w (segment ℝ x y) θ = |⟪y - x, u θ⟫| := by
  have key : ∀ α, h (segment ℝ x y) α = max ⟪x, u α⟫ ⟪y, u α⟫ := fun α => by
    apply le_antisymm
    · refine h_le (isBody_segment x y) ⟨x, left_mem_segment ℝ x y⟩ ?_
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left ⟪x, u α⟫ ⟪y, u α⟫) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right ⟪x, u α⟫ ⟪y, u α⟫) hb
      have h3 : a * max ⟪x, u α⟫ ⟪y, u α⟫ + b * max ⟪x, u α⟫ ⟪y, u α⟫ = max ⟪x, u α⟫ ⟪y, u α⟫ := by
        rw [← add_mul, hab, one_mul]
      linarith
    · exact max_le (inner_le_h (isBody_segment x y) (left_mem_segment ℝ x y) α)
        (inner_le_h (isBody_segment x y) (right_mem_segment ℝ x y) α)
  rw [w, key, key, u_add_pi, inner_neg_right, inner_neg_right, max_neg_neg, inner_sub_left,
    ← sub_eq_add_neg, max_sub_min_eq_abs]

/-- The perimeter of a segment is twice its length. -/
theorem P_segment (x y : Plane) : P (segment ℝ x y) = 2 * dist x y := by
  unfold P
  simp_rw [w_segment]
  rw [integral_abs_inner, dist_comm, dist_eq_norm]

/-! ### Areas -/

theorem A_closedBall (x : Plane) (hr : 0 ≤ r) : A (closedBall x r) = π * r ^ 2 := by
  rw [A, EuclideanSpace.volume_closedBall_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm]
  rw [ENNReal.toReal_ofReal pi_pos.le]

/-! ### The distance -/

lemma mem_add_closedBall {y : Plane} : y ∈ L + closedBall 0 r ↔ ∃ x ∈ L, dist y x ≤ r := by
  constructor
  · rintro ⟨x, hx, b, hb, rfl⟩
    exact ⟨x, hx, by simpa [dist_eq_norm] using hb⟩
  · rintro ⟨x, hx, hd⟩
    exact ⟨x, hx, y - x, by simpa [dist_eq_norm] using hd, by simp⟩

theorem dist_le_iff (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty)
    (hr : 0 ≤ r) :
    hausdorffDist K L ≤ r ↔ K ⊆ L + closedBall 0 r ∧ L ⊆ K + closedBall 0 r := by
  have hfin : hausdorffEDist K L ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hKn hLn hK.1.isBounded hL.1.isBounded
  constructor
  · intro hd
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, he⟩ := hL.1.exists_infDist_eq_dist hLn x
      exact mem_add_closedBall.2 ⟨y, hy, he ▸ (infDist_le_hausdorffDist_of_mem hx hfin).trans hd⟩
    · obtain ⟨y, hy, he⟩ := hK.1.exists_infDist_eq_dist hKn x
      rw [hausdorffDist_comm] at hd
      rw [hausdorffEDist_comm] at hfin
      exact mem_add_closedBall.2 ⟨y, hy, he ▸ (infDist_le_hausdorffDist_of_mem hx hfin).trans hd⟩
  · rintro ⟨h1, h2⟩
    exact hausdorffDist_le_of_mem_dist hr (fun x hx => mem_add_closedBall.1 (h1 hx))
      (fun x hx => mem_add_closedBall.1 (h2 hx))

/-- The Hausdorff distance is the number `δ(K, L)` of the text. -/
theorem isLeast_dist (hK : IsBody K) (hL : IsBody L) (hKn : K.Nonempty) (hLn : L.Nonempty) :
    IsLeast {r : ℝ | 0 ≤ r ∧ K ⊆ L + closedBall 0 r ∧ L ⊆ K + closedBall 0 r}
      (hausdorffDist K L) :=
  ⟨⟨hausdorffDist_nonneg, (dist_le_iff hK hL hKn hLn hausdorffDist_nonneg).1 le_rfl⟩,
    fun _ hr => (dist_le_iff hK hL hKn hLn hr.1).2 hr.2⟩

/-! ### Separation -/

/-- A closed convex set contains every body whose support function is not greater. -/
theorem subset_of_h_le (hK : IsBody K) (hL : IsBody L) (hLn : L.Nonempty)
    (hle : ∀ θ, h K θ ≤ h L θ) : K ⊆ L := by
  intro x hx
  by_contra hxL
  obtain ⟨f, s, hs1, hs2⟩ := geometric_hahn_banach_closed_point hL.2 hL.1.isClosed hxL
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hs1 hs2
  obtain ⟨φ, hφ⟩ := exists_polar v
  obtain ⟨y, hy, hye⟩ := exists_inner_eq_h hL hLn φ
  have h1 := (inner_le_h hK hx φ).trans (hle φ)
  rw [← hye] at h1
  have h2 := (hs1 y hy).trans hs2
  rw [hφ, real_inner_smul_left, real_inner_smul_left, real_inner_comm, real_inner_comm x] at h2
  exact absurd (mul_le_mul_of_nonneg_left h1 (norm_nonneg v)) (not_le.2 h2)

end Arche.Lessons.IntegralGeometry.Body
