import Arche.Lessons.IntegralGeometry.SharedA
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Extreme

/-!
# The sides of a convex polygon

Auxiliary facts for `geo.integral.perimeter` (b). For a direction `u θ` the *face* of `K` is the
set of the points of `K` with the greatest scalar product with `u θ`. A *side* is a face that is a
segment with two different end points.
-/

open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace ENNReal Pointwise

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Polygon

open Lines Body SharedA

variable {K L S F F' : Set Plane} {θ α p : ℝ} {x y z a b : Plane}

/-- The points of `K` in which `⟪x, u θ⟫` is greatest. -/
def face (K : Set Plane) (θ : ℝ) : Set Plane := {x ∈ K | ⟪x, u θ⟫ = h K θ}

/-- The sides of `K`: the faces that are segments with two different end points. -/
def sides (K : Set Plane) : Set (Set Plane) :=
  {F | (∃ θ, F = face K θ) ∧ ∃ x y, x ≠ y ∧ F = segment ℝ x y}

lemma face_subset : face K θ ⊆ K := fun _ hx => hx.1

lemma sides_subset (hF : F ∈ sides K) : F ⊆ K := by
  obtain ⟨⟨θ, rfl⟩, -⟩ := hF; exact face_subset

lemma isBody_face (hK : IsBody K) (θ : ℝ) : IsBody (face K θ) := by
  refine ⟨hK.1.inter_right (isClosed_eq (continuous_inner_u θ) continuous_const), ?_⟩
  rintro x ⟨hx, hxe⟩ y ⟨hy, hye⟩ s t hs ht hst
  refine ⟨hK.2 hx hy hs ht hst, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxe, hye, ← add_mul, hst,
    one_mul]

/-! ### Bodies on a line are segments -/

lemma eq_coords (x : Plane) (θ : ℝ) :
    x = ⟪x, u θ⟫ • u θ + ⟪x, u (θ + π / 2)⟫ • u (θ + π / 2) := by
  have h := sin_sq_add_cos_sq θ
  apply plane_ext
  · simp [inner_u, cos_add_pi_div_two, sin_add_pi_div_two]; linear_combination -(x 0) * h
  · simp [inner_u, cos_add_pi_div_two, sin_add_pi_div_two]; linear_combination -(x 1) * h

lemma ext_coords (θ : ℝ) (h1 : ⟪x, u θ⟫ = ⟪y, u θ⟫)
    (h2 : ⟪x, u (θ + π / 2)⟫ = ⟪y, u (θ + π / 2)⟫) : x = y := by
  rw [eq_coords x θ, eq_coords y θ, h1, h2]

/-- A nonempty body on a line is a segment, and its end points are the extreme points in the
direction of the line. -/
lemma eq_segment_of_subset_line (hL : IsBody L) (hne : L.Nonempty) (hsub : L ⊆ lineSet θ p) :
    ∃ a ∈ L, ∃ b ∈ L, L = segment ℝ a b ∧
      (∀ x ∈ L, ⟪a, u (θ + π / 2)⟫ ≤ ⟪x, u (θ + π / 2)⟫) ∧
      ∀ x ∈ L, ⟪x, u (θ + π / 2)⟫ ≤ ⟪b, u (θ + π / 2)⟫ := by
  obtain ⟨a, ha, hamin⟩ := hL.1.exists_isMinOn hne (continuous_inner_u (θ + π / 2)).continuousOn
  obtain ⟨b, hb, hbmax⟩ := hL.1.exists_isMaxOn hne (continuous_inner_u (θ + π / 2)).continuousOn
  have h1 : ∀ x ∈ L, ⟪a, u (θ + π / 2)⟫ ≤ ⟪x, u (θ + π / 2)⟫ := fun x hx => hamin hx
  have h2 : ∀ x ∈ L, ⟪x, u (θ + π / 2)⟫ ≤ ⟪b, u (θ + π / 2)⟫ := fun x hx => hbmax hx
  refine ⟨a, ha, b, hb, ?_, h1, h2⟩
  refine Subset.antisymm (fun x hx => ?_) (hL.2.segment_subset ha hb)
  have hxp := hsub hx
  have hap := hsub ha
  have hbp := hsub hb
  rw [mem_lineSet] at hxp hap hbp
  have hx1 := h1 x hx
  have hx2 := h2 x hx
  rcases eq_or_lt_of_le (hx1.trans hx2) with h | h
  · have : x = a := ext_coords θ (by rw [hxp, hap]) (by linarith)
    rw [this]; exact left_mem_segment ℝ a b
  · have hd : 0 < ⟪b, u (θ + π / 2)⟫ - ⟪a, u (θ + π / 2)⟫ := by linarith
    refine ⟨(⟪b, u (θ + π / 2)⟫ - ⟪x, u (θ + π / 2)⟫) / (⟪b, u (θ + π / 2)⟫ - ⟪a, u (θ + π / 2)⟫),
      (⟪x, u (θ + π / 2)⟫ - ⟪a, u (θ + π / 2)⟫) / (⟪b, u (θ + π / 2)⟫ - ⟪a, u (θ + π / 2)⟫),
      div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
    · apply ext_coords θ
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hap, hbp, hxp]
        generalize ⟪b, u (θ + π / 2)⟫ = B at *
        generalize ⟪a, u (θ + π / 2)⟫ = A at *
        have := hd.ne'
        field_simp; ring
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        generalize ⟪b, u (θ + π / 2)⟫ = B at *
        generalize ⟪a, u (θ + π / 2)⟫ = A at *
        have := hd.ne'
        field_simp; ring

/-! ### Faces of a convex hull -/

lemma inner_openSegment (hz : z ∈ openSegment ℝ x y) (α : ℝ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ ⟪z, u α⟫ = s * ⟪x, u α⟫ + t * ⟪y, u α⟫ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  exact ⟨s, t, hs, ht, hst, by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]⟩

/-- If a face contains an inner point of a segment in `K`, it contains the segment. -/
lemma mem_face_of_openSegment (hK : IsBody K) (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ openSegment ℝ x y) (hzf : z ∈ face K α) : x ∈ face K α ∧ y ∈ face K α := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := inner_openSegment hz α
  rw [hzf.2] at he
  have h1 := inner_le_h hK hx α
  have h2 := inner_le_h hK hy α
  have h3 := mul_le_mul_of_nonneg_left h1 hs.le
  have h4 := mul_le_mul_of_nonneg_left h2 ht.le
  have h5 : s * h K α + t * h K α = h K α := by rw [← add_mul, hst, one_mul]
  refine ⟨⟨hx, le_antisymm h1 ?_⟩, ⟨hy, le_antisymm h2 ?_⟩⟩
  · exact le_of_mul_le_mul_left (by linarith) hs
  · exact le_of_mul_le_mul_left (by linarith) ht

/-- A face of the convex hull of `S` is the convex hull of its points in `S`. -/
lemma face_eq_convexHull (hK : IsBody (convexHull ℝ S)) (θ : ℝ) :
    face (convexHull ℝ S) θ = convexHull ℝ (S ∩ face (convexHull ℝ S) θ) := by
  set K := convexHull ℝ S
  have hSK : S ⊆ K := subset_convexHull ℝ S
  refine Subset.antisymm (fun x hx => ?_)
    (convexHull_min inter_subset_right (isBody_face hK θ).2)
  have hlt : ∀ y ∈ convexHull ℝ (S \ face K θ), ⟪y, u θ⟫ < h K θ := by
    have hc : Convex ℝ {y : Plane | ⟪y, u θ⟫ < h K θ} :=
      convex_halfSpace_lt (f := fun y : Plane => ⟪y, u θ⟫)
        ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩ _
    refine fun y hy => convexHull_min (fun y hy => ?_) hc hy
    exact lt_of_le_of_ne (inner_le_h hK (hSK hy.1) θ) fun he => hy.2 ⟨hSK hy.1, he⟩
  have hU : S = (S ∩ face K θ) ∪ (S \ face K θ) := (inter_union_sdiff S _).symm
  have hxK : x ∈ convexHull ℝ ((S ∩ face K θ) ∪ (S \ face K θ)) := by rw [← hU]; exact hx.1
  rcases (S ∩ face K θ).eq_empty_or_nonempty with h1 | h1
  · rw [h1, empty_union] at hxK
    exact absurd hx.2 (hlt x hxK).ne
  rcases (S \ face K θ).eq_empty_or_nonempty with h2 | h2
  · rwa [h2, union_empty] at hxK
  rw [_root_.convexHull_union h1 h2, _root_.mem_convexJoin] at hxK
  obtain ⟨y, hy, z, hz, s, t, hs, ht, hst, rfl⟩ := hxK
  have hy' := inner_le_h hK (convexHull_mono inter_subset_left hy) θ
  have he := hx.2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at he
  have h3 := mul_le_mul_of_nonneg_left hy' hs
  have h5 : s * h K θ + t * h K θ = h K θ := by rw [← add_mul, hst, one_mul]
  have ht0 : t = 0 := by
    by_contra h0
    have := mul_lt_mul_of_pos_left (hlt z hz) (lt_of_le_of_ne ht (Ne.symm h0))
    linarith
  subst ht0
  rw [add_zero] at hst
  subst hst
  simpa using hy

lemma finite_sides (hS : S.Finite) : (sides (convexHull ℝ S)).Finite := by
  have hK := isBody_convexHull hS
  refine (hS.finite_subsets.image (convexHull ℝ)).subset ?_
  rintro F ⟨⟨θ, rfl⟩, -⟩
  exact ⟨_, inter_subset_left, (face_eq_convexHull hK θ).symm⟩

lemma left_mem_extremePoints (a b : Plane) : a ∈ extremePoints ℝ (segment ℝ a b) := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨left_mem_segment ℝ a b, ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · intro x hx y hy _
    rw [segment_same] at hx
    exact Or.inl hx
  have key : ∀ x ∈ segment ℝ a b, ∃ s : ℝ, 0 ≤ s ∧ x = a + s • (b - a) := by
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [show s = 1 - t by linarith]; module
  intro x hx y hy hxy
  obtain ⟨s, hs, rfl⟩ := key x hx
  obtain ⟨t, ht, rfl⟩ := key y hy
  obtain ⟨c, d, hc, hd, hcd, he⟩ := hxy
  have h1 : (c * s + d * t) • (b - a) = 0 := by
    have : c • (a + s • (b - a)) + d • (a + t • (b - a)) =
        (c + d) • a + (c * s + d * t) • (b - a) := by module
    rw [this, hcd, one_smul] at he
    simpa using he
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have h3 : c * s = 0 := by nlinarith [mul_nonneg hc hs, mul_nonneg hd ht]
    have h4 : d * t = 0 := by nlinarith [mul_nonneg hc hs, mul_nonneg hd ht]
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h4 with h' | h'
      · simp [h, h'] at hcd
      · right; simp [h']
    · left; simp [h]
  · exact absurd (sub_eq_zero.1 h2).symm hab

/-- A point of a side that is not in `S` is an inner point of the side. -/
lemma mem_openSegment_of_side (hS : S.Finite) (he : face (convexHull ℝ S) θ = segment ℝ a b)
    (hx : x ∈ segment ℝ a b) (hxS : x ∉ S) : x ∈ openSegment ℝ a b := by
  have hF := face_eq_convexHull (isBody_convexHull hS) θ
  have key : ∀ c, c ∈ extremePoints ℝ (segment ℝ a b) → c ∈ S := fun c hc => by
    rw [← he, hF] at hc
    exact (extremePoints_convexHull_subset hc).1
  have ha := key a (left_mem_extremePoints a b)
  have hb := key b (by rw [segment_symm]; exact left_mem_extremePoints b a)
  exact mem_openSegment_of_ne_left_right (fun h => hxS (h ▸ ha)) (fun h => hxS (h ▸ hb)) hx

/-- Two sides with a common point outside `S` are equal. -/
lemma side_unique (hS : S.Finite) (hF : F ∈ sides (convexHull ℝ S))
    (hF' : F' ∈ sides (convexHull ℝ S)) (hx : x ∈ F) (hx' : x ∈ F') (hxS : x ∉ S) : F = F' := by
  have hK := isBody_convexHull hS
  have key : ∀ F ∈ sides (convexHull ℝ S), ∀ F' ∈ sides (convexHull ℝ S), x ∈ F → x ∈ F' →
      F ⊆ F' := by
    rintro F ⟨⟨θ, hθ⟩, a, b, -, he⟩ F' ⟨⟨θ', rfl⟩, -⟩ hx hx'
    have ho := mem_openSegment_of_side hS (hθ ▸ he) (he ▸ hx) hxS
    have haK : a ∈ convexHull ℝ S := (hθ ▸ face_subset : F ⊆ _) (he ▸ left_mem_segment ℝ a b)
    have hbK : b ∈ convexHull ℝ S := (hθ ▸ face_subset : F ⊆ _) (he ▸ right_mem_segment ℝ a b)
    obtain ⟨h1, h2⟩ := mem_face_of_openSegment hK haK hbK ho hx'
    rw [he]
    exact (isBody_face hK θ').2.segment_subset h1 h2
  exact Subset.antisymm (key F hF F' hF' hx hx') (key F' hF' F hF hx' hx)

/-! ### Points on the border -/

/-- Through every point of `K` that is not an inner point there is a supporting line. -/
lemma exists_face (hK : IsBody K) (hi : (interior K).Nonempty) (hx : x ∈ K)
    (hxi : x ∉ interior K) : ∃ θ, x ∈ face K θ := by
  obtain ⟨f, hf⟩ := _root_.geometric_hahn_banach_open_point hK.2.interior isOpen_interior hxi
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hf
  obtain ⟨φ, hφ⟩ := exists_polar v
  have hv : 0 < ‖v‖ := by
    rw [norm_pos_iff]; rintro rfl
    obtain ⟨c, hc⟩ := hi
    simpa using hf c hc
  have h1 : ∀ y ∈ interior K, ⟪y, u φ⟫ ≤ ⟪x, u φ⟫ := fun y hy => by
    have := hf y hy
    rw [hφ, real_inner_smul_left, real_inner_smul_left, real_inner_comm,
      real_inner_comm x] at this
    exact (lt_of_mul_lt_mul_left this hv.le).le
  have hcl : closure (interior K) = K := by
    rw [hK.2.closure_interior_eq_closure_of_nonempty_interior hi, hK.1.isClosed.closure_eq]
  have h2 : ∀ y ∈ K, ⟪y, u φ⟫ ≤ ⟪x, u φ⟫ := fun y hy => by
    have hc : IsClosed {y : Plane | ⟪y, u φ⟫ ≤ ⟪x, u φ⟫} :=
      isClosed_le (continuous_inner_u φ) continuous_const
    have h3 : interior K ⊆ {y : Plane | ⟪y, u φ⟫ ≤ ⟪x, u φ⟫} := h1
    exact closure_minimal h3 hc (hcl.symm ▸ hy)
  exact ⟨φ, hx, (h_eq hK hx h2).symm⟩

lemma exists_add_mem {z : Plane} (hz : z ∈ interior K) (v : ℝ) :
    ∃ ε : ℝ, ε > 0 ∧ z + ε • u v ∈ K ∧ z - ε • u v ∈ K := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hn : ‖(ε / 2) • u v‖ < ε := by rw [norm_smul]; simp [abs_of_pos hε, hε]
  exact ⟨ε / 2, by positivity, interior_subset (hb (by simpa [dist_eq_norm] using hn)),
    interior_subset (hb (by simpa [dist_eq_norm] using hn))⟩

/-- A face contains no inner points of `K`. -/
lemma notMem_face (hK : IsBody K) (hz : z ∈ interior K) (θ : ℝ) : z ∉ face K θ := by
  intro hf
  obtain ⟨ε, hε, h1, -⟩ := exists_add_mem hz θ
  have := inner_le_h hK h1 θ
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hf.2] at this
  simp at this
  linarith

/-- A point of `K` on the border that is not in `S` lies on a side. -/
lemma exists_side (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty)
    (hx : x ∈ convexHull ℝ S) (hxi : x ∉ interior (convexHull ℝ S)) (hxS : x ∉ S) :
    ∃ F ∈ sides (convexHull ℝ S), x ∈ F := by
  have hK := isBody_convexHull hS
  obtain ⟨θ, hθ⟩ := exists_face hK hi hx hxi
  refine ⟨face _ θ, ⟨⟨θ, rfl⟩, ?_⟩, hθ⟩
  obtain ⟨a, ha, b, hb, he, -⟩ := eq_segment_of_subset_line (isBody_face hK θ) ⟨x, hθ⟩
    (fun y hy => hy.2)
  refine ⟨a, b, ?_, he⟩
  rintro rfl
  rw [segment_same] at he
  have hF := face_eq_convexHull hK θ
  have hne : (S ∩ face (convexHull ℝ S) θ).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), ← hF]; exact ⟨x, hθ⟩
  obtain ⟨y, hyS, hy⟩ := hne
  rw [he] at hy hθ
  exact hxS (by rw [show x = a from hθ, ← show y = a from hy]; exact hyS)

/-- If `p` is an inner point of the shadow, `ℓ_{θ,p}` contains an inner point of `K`. -/
lemma exists_interior_point (hK : IsBody K) (hi : (interior K).Nonempty)
    (hp : p ∈ Ioo (-h K (θ + π)) (h K θ)) : ∃ z ∈ interior K, ⟪z, u θ⟫ = p := by
  have hne : K.Nonempty := hi.mono interior_subset
  have hcl : closure (interior K) = K := by
    rw [hK.2.closure_interior_eq_closure_of_nonempty_interior hi, hK.1.isClosed.closure_eq]
  have hcont := continuous_inner_u θ
  obtain ⟨x, hx, hxe⟩ := exists_inner_eq_h hK hne (θ + π)
  obtain ⟨y, hy, hye⟩ := exists_inner_eq_h hK hne θ
  rw [u_add_pi, inner_neg_right] at hxe
  have h1 : ∃ x' ∈ interior K, ⟪x', u θ⟫ < p := by
    rw [← hcl] at hx
    obtain ⟨x', h1, h2⟩ := mem_closure_iff.1 hx {x | ⟪x, u θ⟫ < p}
      (isOpen_lt hcont continuous_const) (by simp only [mem_ofPred_eq]; linarith [hp.1])
    exact ⟨x', h2, h1⟩
  have h2 : ∃ y' ∈ interior K, p < ⟪y', u θ⟫ := by
    rw [← hcl] at hy
    obtain ⟨x', h1, h2⟩ := mem_closure_iff.1 hy {x | p < ⟪x, u θ⟫}
      (isOpen_lt continuous_const hcont) (by simp only [mem_ofPred_eq]; linarith [hp.2])
    exact ⟨x', h2, h1⟩
  obtain ⟨x', hx', hx'p⟩ := h1
  obtain ⟨y', hy', hy'p⟩ := h2
  have hpre : IsPreconnected (interior K) := hK.2.interior.isPreconnected
  obtain ⟨z, hz, hze⟩ := hpre.intermediate_value hx' hy' hcont.continuousOn ⟨hx'p.le, hy'p.le⟩
  exact ⟨z, hz, hze⟩

/-- If `u θ` is not orthogonal to any side and `p` is an inner point of the shadow, but not the
projection of a point of `S`, then `ℓ_{θ,p}` meets exactly two sides. -/
theorem two_sides (hS : S.Finite) (hi : (interior (convexHull ℝ S)).Nonempty)
    (hθ : ∀ x y, x ≠ y → segment ℝ x y ∈ sides (convexHull ℝ S) → ⟪y - x, u θ⟫ ≠ 0)
    (hp : p ∈ Ioo (-h (convexHull ℝ S) (θ + π)) (h (convexHull ℝ S) θ))
    (hpS : p ∉ (fun x => ⟪x, u θ⟫) '' S) :
    ∃ F₁ ∈ sides (convexHull ℝ S), ∃ F₂ ∈ sides (convexHull ℝ S), F₁ ≠ F₂ ∧
      ∀ F ∈ sides (convexHull ℝ S), (lineSet θ p ∩ F).Nonempty ↔ F = F₁ ∨ F = F₂ := by
  have hK := isBody_convexHull hS
  set K := convexHull ℝ S
  obtain ⟨z, hz, hzp⟩ := exists_interior_point hK hi hp
  have hLb : IsBody (K ∩ lineSet θ p) := by
    refine ⟨hK.1.inter_right (isClosed_eq (continuous_inner_u θ) continuous_const),
      hK.2.inter ?_⟩
    exact convex_hyperplane (f := fun y : Plane => ⟪y, u θ⟫)
        ⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩ _
  have hzL : z ∈ K ∩ lineSet θ p := ⟨interior_subset hz, hzp⟩
  obtain ⟨a, ha, b, hb, hab, hamin, hbmax⟩ :=
    eq_segment_of_subset_line hLb ⟨z, hzL⟩ inter_subset_right
  have hperp : ⟪u (θ + π / 2), u θ⟫ = 0 := by
    simp [inner_u, cos_add_pi_div_two, sin_add_pi_div_two]; ring
  have hself : ⟪u (θ + π / 2), u (θ + π / 2)⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  -- the end points are not inner points
  have hbi : b ∉ interior K := fun hbi => by
    obtain ⟨ε, hε, h1, -⟩ := exists_add_mem hbi (θ + π / 2)
    have := hbmax _ ⟨h1, by
      rw [mem_lineSet, inner_add_left, real_inner_smul_left, hperp, mul_zero, add_zero]
      exact hb.2⟩
    rw [inner_add_left, real_inner_smul_left, hself] at this
    linarith
  have hai : a ∉ interior K := fun hai => by
    obtain ⟨ε, hε, -, h1⟩ := exists_add_mem hai (θ + π / 2)
    have := hamin _ ⟨h1, by
      rw [mem_lineSet, inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero]
      exact ha.2⟩
    rw [inner_sub_left, real_inner_smul_left, hself] at this
    linarith
  have hSn : ∀ y ∈ lineSet θ p, y ∉ S := fun y hy hyS => hpS ⟨y, hyS, hy⟩
  obtain ⟨F₁, hF₁, haF⟩ := exists_side hS hi ha.1 hai (hSn a ha.2)
  obtain ⟨F₂, hF₂, hbF⟩ := exists_side hS hi hb.1 hbi (hSn b hb.2)
  have hzo : z ∈ openSegment ℝ a b :=
    mem_openSegment_of_ne_left_right (fun h => hai (h ▸ hz)) (fun h => hbi (h ▸ hz))
      (hab ▸ hzL)
  have hne : a ≠ b := by
    rintro rfl
    rw [openSegment_same] at hzo
    exact hai ((show z = a from hzo) ▸ hz)
  -- a side meets the line in at most one point
  have hone : ∀ F ∈ sides K, ∀ y ∈ F, ∀ y' ∈ F, y ∈ lineSet θ p → y' ∈ lineSet θ p → y = y' := by
    rintro F ⟨hf, c, d, hcd, rfl⟩ y hy y' hy' hyl hyl'
    have hn := hθ c d hcd ⟨hf, c, d, hcd, rfl⟩
    have key : ∀ y ∈ segment ℝ c d, ∃ t : ℝ, y = c + t • (d - c) := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨t, ?_⟩
      rw [show s = 1 - t by linarith]; module
    obtain ⟨t, rfl⟩ := key y hy
    obtain ⟨t', rfl⟩ := key y' hy'
    rw [mem_lineSet, inner_add_left, real_inner_smul_left] at hyl hyl'
    have : t * ⟪d - c, u θ⟫ = t' * ⟪d - c, u θ⟫ := by linarith
    rw [mul_right_cancel₀ hn this]
  refine ⟨F₁, hF₁, F₂, hF₂, ?_, ?_⟩
  · rintro rfl
    exact hne (hone F₁ hF₁ a haF b hbF ha.2 hb.2)
  · intro F hF
    constructor
    · rintro ⟨y, hyl, hyF⟩
      have hyL : y ∈ segment ℝ a b := hab ▸ ⟨sides_subset hF hyF, hyl⟩
      by_cases h1 : a = y
      · exact Or.inl (side_unique hS hF hF₁ hyF (h1 ▸ haF) (hSn y hyl))
      by_cases h2 : b = y
      · exact Or.inr (side_unique hS hF hF₂ hyF (h2 ▸ hbF) (hSn y hyl))
      exfalso
      have hyo := mem_openSegment_of_ne_left_right h1 h2 hyL
      obtain ⟨⟨α, rfl⟩, -⟩ := hF
      obtain ⟨h3, h4⟩ := mem_face_of_openSegment hK ha.1 hb.1 hyo hyF
      exact notMem_face hK hz α ((isBody_face hK α).2.segment_subset h3 h4 (hab ▸ hzL))
    · rintro (rfl | rfl)
      · exact ⟨a, ha.2, haF⟩
      · exact ⟨b, hb.2, hbF⟩

end Arche.Lessons.IntegralGeometry.Polygon
