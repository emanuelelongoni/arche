import Arche.Lessons.IntegralGeometry.Body

/-!
# Auxiliary facts on plane convex sets

The lines that meet a set, the images under motions, and the area under translations, rotations
and changes of scale.
-/

open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace ENNReal Pointwise

noncomputable section

namespace Arche.Lessons.IntegralGeometry.SharedA

open Lines Body

variable {K L : Set Plane} {θ p r : ℝ} {x y : Plane}

/-- The set of the lines that meet `K`. -/
def meets (K : Set Plane) : Set Line := {l | (l.1 ∩ K).Nonempty}

lemma lineSet_inter_iff : (lineSet θ p ∩ K).Nonempty ↔ p ∈ (fun x => ⟪x, u θ⟫) '' K :=
  ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

/-- `ℓ_{θ,p}` meets `K` exactly for `p` in the shadow. -/
lemma mk_mem_meets (hK : IsBody K) (hne : K.Nonempty) :
    mk θ p ∈ meets K ↔ p ∈ Icc (-h K (θ + π)) (h K θ) := by
  rw [← image_inner hK hne θ]; exact lineSet_inter_iff

lemma volume_shadow (θ : ℝ) (K : Set Plane) :
    volume (Icc (-h K (θ + π)) (h K θ)) = ENNReal.ofReal (w K θ) := by
  rw [Real.volume_Icc, w, sub_neg_eq_add]

lemma continuous_mk_coords (hK : IsBody K) : Continuous fun θ => h K (θ + π) :=
  (continuous_h hK).comp (by fun_prop)

lemma measurableSet_meets (hK : IsBody K) : MeasurableSet (meets K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have : meets (∅ : Set Plane) = ∅ := by ext; simp [meets]
    rw [this]; exact MeasurableSet.empty
  have : {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ meets K} =
      {q | q.1 ∈ Ico 0 π} ∩ ({q | -h K (q.1 + π) ≤ q.2} ∩ {q | q.2 ≤ h K q.1}) := by
    ext q
    exact and_congr_right fun _ => mk_mem_meets hK hne
  rw [measurableSet_iff, this]
  have h1 := continuous_h hK
  have h2 := continuous_mk_coords hK
  refine (measurable_fst measurableSet_Ico).inter (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_le ((h2.comp continuous_fst).neg) continuous_snd).measurableSet
  · exact (isClosed_le continuous_snd (h1.comp continuous_fst)).measurableSet

/-! ### Images under motions -/

lemma motion_eq (ψ : ℝ) (a : Plane) : motion ψ a = (IsometryEquiv.addRight a) ∘ (rot ψ) := rfl

lemma continuous_motion (ψ : ℝ) (a : Plane) : Continuous (motion ψ a) :=
  (rot ψ).continuous.add continuous_const

lemma isometry_motion (ψ : ℝ) (a : Plane) : Isometry (motion ψ a) :=
  (IsometryEquiv.addRight a).isometry.comp (rot ψ).isometry

lemma motion_comb (ψ : ℝ) (a x y : Plane) {s t : ℝ} (h : s + t = 1) :
    motion ψ a (s • x + t • y) = s • motion ψ a x + t • motion ψ a y := by
  simp only [motion, map_add, map_smul, smul_add]
  have : a = s • a + t • a := by rw [← add_smul, h, one_smul]
  nth_rewrite 1 [this]
  abel

lemma motion_segment (ψ : ℝ) (a x y : Plane) :
    motion ψ a '' segment ℝ x y = segment ℝ (motion ψ a x) (motion ψ a y) := by
  ext z
  constructor
  · rintro ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, hst, (motion_comb ψ a x y hst).symm⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, motion_comb ψ a x y hst⟩

lemma isBody_motion (hK : IsBody K) (ψ : ℝ) (a : Plane) : IsBody (motion ψ a '' K) := by
  refine ⟨hK.1.image (continuous_motion ψ a), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  exact ⟨_, hK.2 hx hy hs ht hst, motion_comb ψ a x y hst⟩

lemma motion_convexHull (ψ : ℝ) (a : Plane) (S : Set Plane) :
    motion ψ a '' convexHull ℝ S = convexHull ℝ (motion ψ a '' S) := by
  have : motion ψ a '' S = (fun x => x + a) '' (rot ψ '' S) := by rw [image_image]; rfl
  have h2 : motion ψ a '' convexHull ℝ S = (fun x => x + a) '' (rot ψ '' convexHull ℝ S) := by
    rw [image_image]; rfl
  have h3 : ∀ T : Set Plane, (fun x => x + a) '' T = a +ᵥ T := fun T => by
    ext z; simp only [mem_vadd_set, mem_image, vadd_eq_add, add_comm]
  have h4 : rot ψ '' convexHull ℝ S = convexHull ℝ (rot ψ '' S) :=
    (rot ψ).toLinearEquiv.toLinearMap.image_convexHull S
  rw [this, h2, h3, h3, convexHull_vadd, h4]

lemma volume_motion (ψ : ℝ) (a : Plane) (K : Set Plane) :
    volume (motion ψ a '' K) = volume K := by
  have : motion ψ a '' K = (fun x => x + a) '' (rot ψ '' K) := by rw [image_image]; rfl
  rw [this, image_add_right, measure_preimage_add_right]
  have h1 := (rot ψ).measurePreserving.measure_preimage_emb
    (rot ψ).toHomeomorph.toMeasurableEquiv.measurableEmbedding (rot ψ '' K)
  rw [← h1, preimage_image_eq _ (rot ψ).injective]

theorem A_motion (ψ : ℝ) (a : Plane) (K : Set Plane) : A (motion ψ a '' K) = A K := by
  rw [A, volume_motion, A]

theorem A_smul (hr : 0 ≤ r) (K : Set Plane) : A (r • K) = r ^ 2 * A K := by
  rw [A, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), A]
  simp

/-- A motion shifts the support function and adds `⟪a, u θ⟫`. -/
theorem h_motion (hK : IsBody K) (hne : K.Nonempty) (ψ : ℝ) (a : Plane) (θ : ℝ) :
    h (motion ψ a '' K) θ = h K (θ - ψ) + ⟪a, u θ⟫ := by
  have key : ∀ x, ⟪motion ψ a x, u θ⟫ = ⟪x, u (θ - ψ)⟫ + ⟪a, u θ⟫ := fun x => by
    have : u θ = rot ψ (u (θ - ψ)) := by rw [rot_u, sub_add_cancel]
    rw [motion, inner_add_left]
    conv_lhs => rw [this, (rot ψ).inner_map_map, ← this]
  obtain ⟨x, hx, he⟩ := exists_inner_eq_h hK hne (θ - ψ)
  rw [h_eq (isBody_motion hK ψ a) (mem_image_of_mem _ hx), key, he]
  rintro _ ⟨y, hy, rfl⟩
  rw [key, key, he]
  linarith [inner_le_h hK hy (θ - ψ)]

lemma intervalIntegral_inner (a : Plane) : ∫ θ in (0 : ℝ)..(2 * π), ⟪a, u θ⟫ = 0 := by
  simp_rw [inner_u]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp

theorem P_motion (hK : IsBody K) (ψ : ℝ) (a : Plane) : P (motion ψ a '' K) = P K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc := continuous_h hK
  rw [P_eq (isBody_motion hK ψ a), P_eq hK]
  simp_rw [h_motion hK hne]
  have h1 : Continuous fun θ => ⟪a, u θ⟫ := continuous_const.inner continuous_u
  have h2 : Continuous fun θ => h K (θ - ψ) := hc.comp (by fun_prop)
  rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _)
    (h1.intervalIntegrable _ _), intervalIntegral_inner, add_zero,
    intervalIntegral.integral_comp_sub_right (fun θ => h K θ) ψ]
  have hper : Function.Periodic (h K) (2 * π) := h_add_two_pi K
  have := hper.intervalIntegral_add_eq (0 - ψ) 0
  rw [show 2 * π - ψ = 0 - ψ + 2 * π by ring, this, zero_add]

lemma dist_motion (ψ : ℝ) (a : Plane) (K L : Set Plane) :
    hausdorffDist (motion ψ a '' K) (motion ψ a '' L) = hausdorffDist K L :=
  hausdorffDist_image (isometry_motion ψ a)

end Arche.Lessons.IntegralGeometry.SharedA
