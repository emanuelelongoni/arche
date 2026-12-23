import Arche.Lessons.IntegralGeometry.Perimeter

/-!
# Valuations on plane convex bodies

Definitions of `geo.integral.hadwiger` and part (a): the functions `χ`, `P`, `A` are continuous
invariant valuations. A function on `𝒦` is given as a function on all sets of the plane, of which
only the values on compact convex sets are used.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Hadwiger

open Lines Body SharedA Perimeter

variable {K L : Set Plane} {x y : Plane} {Φ Ψ : Set Plane → ℝ}

/-- `Φ` is a valuation on the compact convex sets. -/
structure IsValuation (Φ : Set Plane → ℝ) : Prop where
  empty : Φ ∅ = 0
  union : ∀ K L, IsBody K → IsBody L → IsBody (K ∪ L) → Φ (K ∪ L) + Φ (K ∩ L) = Φ K + Φ L

/-- `Φ` is invariant under all motions. -/
def IsInvariant (Φ : Set Plane → ℝ) : Prop :=
  ∀ K, IsBody K → ∀ (ψ : ℝ) (a : Plane), Φ (motion ψ a '' K) = Φ K

/-- `Φ` is continuous for the distance `δ` on the nonempty compact convex sets. -/
def IsContinuous (Φ : Set Plane → ℝ) : Prop :=
  ∀ (K : ℕ → Set Plane) (K₀ : Set Plane), (∀ n, IsBody (K n)) → IsBody K₀ →
    (∀ n, (K n).Nonempty) → K₀.Nonempty →
    Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0) →
    Tendsto (fun n => Φ (K n)) atTop (𝓝 (Φ K₀))

/-- A continuous invariant valuation. -/
structure IsCIV (Φ : Set Plane → ℝ) : Prop where
  val : IsValuation Φ
  inv : IsInvariant Φ
  cont : IsContinuous Φ

open Classical in
/-- `χ K = 1` for nonempty `K`, and `χ ∅ = 0`. -/
def χ (K : Set Plane) : ℝ := if K.Nonempty then 1 else 0

lemma χ_empty : χ ∅ = 0 := by simp [χ]
lemma χ_of_nonempty (h : K.Nonempty) : χ K = 1 := by simp [χ, h]

/-! ### Step 1 -/

/-- If `K ∪ L` is convex, the segment from `x ∈ K` to `y ∈ L` contains a point of `K ∩ L`. -/
theorem exists_mem_inter (hK : IsBody K) (hL : IsBody L) (hU : Convex ℝ (K ∪ L)) (hx : x ∈ K)
    (hy : y ∈ L) : ∃ z ∈ segment ℝ x y, z ∈ K ∩ L := by
  have hs : segment ℝ x y ⊆ K ∪ L := hU.segment_subset (Or.inl hx) (Or.inr hy)
  have hc : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  obtain ⟨z, hz, hzKL⟩ := isPreconnected_closed_iff.1 hc K L hK.1.isClosed hL.1.isClosed hs
    ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
  exact ⟨z, hz, hzKL⟩

/-! ### Step 2: part (a) -/

theorem isCIV_χ : IsCIV χ := by
  refine ⟨⟨χ_empty, fun K L hK hL hU => ?_⟩, fun K _ ψ a => ?_, ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKn
    · simp [χ_empty, add_comm]
    rcases L.eq_empty_or_nonempty with rfl | hLn
    · simp [χ_empty]
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨y, hy⟩ := hLn
    obtain ⟨z, -, hz⟩ := exists_mem_inter hK hL hU.2 hx hy
    rw [χ_of_nonempty ⟨x, Or.inl hx⟩, χ_of_nonempty ⟨z, hz⟩, χ_of_nonempty ⟨x, hx⟩,
      χ_of_nonempty ⟨y, hy⟩]
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · rw [image_empty]
    · rw [χ_of_nonempty hne, χ_of_nonempty (hne.image _)]
  · intro K K₀ _ _ hn hn₀ _
    simp_rw [χ_of_nonempty hn₀, fun n => χ_of_nonempty (hn n)]
    exact tendsto_const_nhds

lemma h_union (hK : IsBody K) (hL : IsBody L) (hU : IsBody (K ∪ L)) (hKn : K.Nonempty)
    (hLn : L.Nonempty) (θ : ℝ) : h (K ∪ L) θ = max (h K θ) (h L θ) := by
  apply le_antisymm
  · refine h_le hU (hKn.mono subset_union_left) ?_
    rintro x (hx | hx)
    · exact (inner_le_h hK hx θ).trans (le_max_left _ _)
    · exact (inner_le_h hL hx θ).trans (le_max_right _ _)
  · exact max_le (h_mono hU hK hKn subset_union_left θ) (h_mono hU hL hLn subset_union_right θ)

lemma h_inter (hK : IsBody K) (hL : IsBody L) (hU : IsBody (K ∪ L)) (hKn : K.Nonempty)
    (hLn : L.Nonempty) (θ : ℝ) : h (K ∩ L) θ = min (h K θ) (h L θ) := by
  obtain ⟨x, hx, hxe⟩ := exists_inner_eq_h hK hKn θ
  obtain ⟨y, hy, hye⟩ := exists_inner_eq_h hL hLn θ
  obtain ⟨z, ⟨s, t, hs, ht, hst, rfl⟩, hz⟩ := exists_mem_inter hK hL hU.2 hx hy
  have hI := hK.inter hL
  apply le_antisymm
  · exact le_min (h_mono hK hI ⟨_, hz⟩ inter_subset_left θ)
      (h_mono hL hI ⟨_, hz⟩ inter_subset_right θ)
  · refine le_trans ?_ (inner_le_h hI hz θ)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxe, hye]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (h K θ) (h L θ)) hs
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (h K θ) (h L θ)) ht
    have h3 : s * min (h K θ) (h L θ) + t * min (h K θ) (h L θ) = min (h K θ) (h L θ) := by
      rw [← add_mul, hst, one_mul]
    linarith

theorem isCIV_P : IsCIV P := by
  refine ⟨⟨P_empty, fun K L hK hL hU => ?_⟩, fun K hK ψ a => P_motion hK ψ a, ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKn
    · simp [add_comm]
    rcases L.eq_empty_or_nonempty with rfl | hLn
    · simp
    have hI := hK.inter hL
    rw [P_eq hU, P_eq hI, P_eq hK, P_eq hL,
      ← intervalIntegral.integral_add ((continuous_h hU).intervalIntegrable _ _)
        ((continuous_h hI).intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((continuous_h hK).intervalIntegrable _ _)
        ((continuous_h hL).intervalIntegrable _ _)]
    simp_rw [h_union hK hL hU hKn hLn, h_inter hK hL hU hKn hLn, max_add_min]
  · intro K K₀ hK hK₀ hn hn₀ hlim
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hlim.const_mul (2 * π))
    rw [Real.dist_eq]
    exact abs_P_sub_le (hK n) hK₀ (hn n) hn₀

theorem isCIV_A : IsCIV A := by
  refine ⟨⟨A_empty, fun K L hK hL _ => ?_⟩, fun K _ ψ a => A_motion ψ a K,
    fun K K₀ hK hK₀ hn hn₀ => tendsto_A hK hK₀ hn hn₀⟩
  have h1 := measure_union_add_inter (μ := (volume : Measure Plane)) K hL.measurableSet
  have h2 : volume (K ∪ L) ≠ ∞ :=
    ((measure_union_le K L).trans_lt
      (ENNReal.add_lt_top.2 ⟨hK.1.measure_lt_top, hL.1.measure_lt_top⟩)).ne
  rw [A, A, A, A, ← ENNReal.toReal_add h2 (hK.inter hL).volume_ne_top, h1,
    ENNReal.toReal_add hK.volume_ne_top hL.volume_ne_top]

/-- The difference of a continuous invariant valuation and a multiple of another one. -/
lemma IsCIV.sub_mul (hΦ : IsCIV Φ) (hΨ : IsCIV Ψ) (c : ℝ) : IsCIV fun K => Φ K - c * Ψ K := by
  refine ⟨⟨by simp [hΦ.val.empty, hΨ.val.empty], fun K L hK hL hU => ?_⟩, fun K hK ψ a => ?_,
    fun K K₀ hK hK₀ hn hn₀ hl => ?_⟩
  · linear_combination hΦ.val.union K L hK hL hU - c * hΨ.val.union K L hK hL hU
  · simp only [hΦ.inv K hK ψ a, hΨ.inv K hK ψ a]
  · exact (hΦ.cont K K₀ hK hK₀ hn hn₀ hl).sub ((hΨ.cont K K₀ hK hK₀ hn hn₀ hl).const_mul c)

end Arche.Lessons.IntegralGeometry.Hadwiger
