import Arche.Lessons.IntegralGeometry.HadwigerCut

/-!
# Hadwiger's theorem: polygons

Step 5 of `geo.integral.hadwiger.proof`. A triangle is moved so that its longest side is
horizontal. A polygon with at least four corners is cut by a diagonal, and an induction on the
number of points shows that the valuation is `0` on the convex hull of every finite set.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Hadwiger

open Lines Body SharedA Perimeter Polygon

variable {K L S : Set Plane} {a b c d x y z : Plane} {Ω : Set Plane → ℝ} {θ p r s t : ℝ}

/-- The determinant of two vectors. -/
def det (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

/-! ### Triangles in general position -/

/-- A triangle with positive orientation whose side from `a` to `b` is not shorter than the
other two. -/
lemma triangle_zero_aux (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hd : 0 < det (b - a) (c - a))
    (hl : ‖c - a‖ ≤ ‖b - a‖) : Ω (convexHull ℝ {a, b, c}) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_polar (b - a)
  set s := ‖b - a‖
  have hs : 0 < s := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_smul] at hφ
    simp [det, hφ] at hd
  -- the coordinates of `c` after the motion
  set r := ⟪c - a, u φ⟫ with hr
  set t := ⟪c - a, u (φ + π / 2)⟫ with ht
  have hc : c - a = r • u φ + t • u (φ + π / 2) := eq_coords (c - a) φ
  have hsc := sin_sq_add_cos_sq φ
  have hdet : det (b - a) (c - a) = s * t := by
    rw [det, hφ, hc]
    simp [cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination s * t * hsc
  have ht0 : 0 < t := by rw [hdet] at hd; exact pos_of_mul_pos_right hd hs.le
  have hnorm : ‖c - a‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_sq, hc]
    simp [cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination (r ^ 2 + t ^ 2) * hsc
  have hrs : |r| < s := by
    refine (sq_lt_sq₀ (abs_nonneg _) hs.le).1 ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hl 2
    rw [sq_abs]
    nlinarith
  have hm : convexHull ℝ {a, b, c} = motion φ a '' tri s t r := by
    rw [tri_eq hs ht0, motion_convexHull]
    congr 1
    rw [image_insert_eq, image_insert_eq, image_singleton]
    have e1 : motion φ a 0 = a := by rw [motion, map_zero, zero_add]
    have e2 : motion φ a (s • u 0) = b := by
      rw [motion, map_smul, rot_u, zero_add, ← hφ, sub_add_cancel]
    have e3 : motion φ a !₂[r, t] = c := by
      have : rot φ !₂[r, t] = c - a := by
        rw [hc]
        apply plane_ext
        · simp [cos_add_pi_div_two]; ring
        · simp [sin_add_pi_div_two]; ring
      rw [motion, this, sub_add_cancel]
    rw [e1, e2, e3]
  have hT : IsBody (tri s t r) := by rw [tri_eq hs ht0]; exact isBody_convexHull (by simp)
  rw [hm, hΩ.civ.inv _ hT, tri_zero hΩ h1 hs ht0 hrs]

/-- `Ω` is `0` on every triangle with positive orientation. -/
lemma triangle_zero_pos (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0)
    (hd : 0 < det (b - a) (c - a)) : Ω (convexHull ℝ {a, b, c}) = 0 := by
  have d2 : det (c - b) (a - b) = det (b - a) (c - a) := by simp [det]; ring
  have d3 : det (a - c) (b - c) = det (b - a) (c - a) := by simp [det]; ring
  have p2 : ({a, b, c} : Set Plane) = {b, c, a} := by ext; simp; tauto
  have p3 : ({a, b, c} : Set Plane) = {c, a, b} := by ext; simp; tauto
  have n1 := norm_sub_rev a b
  have n2 := norm_sub_rev b c
  have n3 := norm_sub_rev c a
  -- choose the longest side
  rcases le_total ‖c - a‖ ‖b - a‖ with h | h
  · exact triangle_zero_aux hΩ h1 hd h
  · rcases le_total ‖b - c‖ ‖a - c‖ with h' | h'
    · rw [p3]; exact triangle_zero_aux hΩ h1 (d3 ▸ hd) h'
    · rw [p2]; exact triangle_zero_aux hΩ h1 (d2 ▸ hd) (by linarith)

/-- `Ω` is `0` on every triangle. -/
theorem triangle_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0)
    (hd : det (b - a) (c - a) ≠ 0) : Ω (convexHull ℝ {a, b, c}) = 0 := by
  rcases lt_or_gt_of_ne hd with h | h
  · have p1 : ({a, b, c} : Set Plane) = {a, c, b} := by ext; simp; tauto
    rw [p1]
    exact triangle_zero_pos hΩ h1 (by have : det (c - a) (b - a) = -det (b - a) (c - a) := by
                                        simp [det]; ring
                                      linarith)
  · exact triangle_zero_pos hΩ h1 h

/-! ### Corners -/

/-- `b` is a corner of the convex hull of `S`. -/
def IsCorner (S : Set Plane) (b : Plane) : Prop := b ∈ S ∧ b ∉ convexHull ℝ (S \ {b})

/-- A corner is not an inner point of a segment in the convex hull. -/
lemma IsCorner.eq_of_openSegment (hb : IsCorner S b) (hx : x ∈ convexHull ℝ S)
    (hy : y ∈ convexHull ℝ S) (h : b ∈ openSegment ℝ x y) : x = b ∧ y = b := by
  have hins : S = insert b (S \ {b}) := by rw [insert_sdiff_singleton, insert_eq_of_mem hb.1]
  rcases (S \ {b}).eq_empty_or_nonempty with h0 | h0
  · rw [h0] at hins
    rw [hins] at hx hy
    have hx' : x ∈ ({b} : Set Plane) := by simpa using hx
    have hy' : y ∈ ({b} : Set Plane) := by simpa using hy
    exact ⟨hx', hy'⟩
  have key : ∀ x ∈ convexHull ℝ S, ∃ z ∈ convexHull ℝ (S \ {b}), ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
      x = b + τ • (z - b) := by
    intro x hx
    rw [hins, convexHull_insert h0, _root_.mem_convexJoin] at hx
    obtain ⟨b', hb', z, hz, α, β, hα, hβ, hαβ, rfl⟩ := hx
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact ⟨z, hz, β, hβ, by linarith, by rw [show α = 1 - β by linarith]; module⟩
  obtain ⟨z, hz, τ, hτ, -, rfl⟩ := key x hx
  obtain ⟨z', hz', τ', hτ', -, rfl⟩ := key y hy
  obtain ⟨α, β, hα, hβ, hαβ, he⟩ := h
  have h2 : (α * τ) • (z - b) + (β * τ') • (z' - b) = 0 := by
    have : α • (b + τ • (z - b)) + β • (b + τ' • (z' - b)) =
        (α + β) • b + ((α * τ) • (z - b) + (β * τ') • (z' - b)) := by module
    rw [this, hαβ, one_smul] at he
    simpa using he
  have h3 : 0 ≤ α * τ := by positivity
  have h4 : 0 ≤ β * τ' := by positivity
  rcases eq_or_lt_of_le (add_nonneg h3 h4) with h5 | h5
  · have h6 : α * τ = 0 := by linarith
    have h7 : β * τ' = 0 := by linarith
    have h8 : τ = 0 := (mul_eq_zero.1 h6).resolve_left hα.ne'
    have h9 : τ' = 0 := (mul_eq_zero.1 h7).resolve_left hβ.ne'
    simp [h8, h9]
  · exfalso
    apply hb.2
    have : b = (α * τ / (α * τ + β * τ')) • z + (β * τ' / (α * τ + β * τ')) • z' := by
      have h6 : (α * τ + β * τ') • b = (α * τ) • z + (β * τ') • z' := by
        have : (α * τ) • z + (β * τ') • z' - (α * τ + β * τ') • b =
            (α * τ) • (z - b) + (β * τ') • (z' - b) := by module
        rw [h2] at this
        exact (sub_eq_zero.1 this).symm
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul _ _ z, mul_smul _ _ z', ← smul_add, ← h6, smul_smul,
        inv_mul_cancel₀ h5.ne', one_smul]
    have hm := convex_convexHull ℝ (S \ {b}) hz hz'
      (show 0 ≤ α * τ / (α * τ + β * τ') by positivity)
      (show 0 ≤ β * τ' / (α * τ + β * τ') by positivity) (by rw [← add_div, div_self h5.ne'])
    rwa [← this] at hm

lemma eq_add_smul_of_det (hab : a ≠ b) (h : det (b - a) (x - a) = 0) :
    ∃ τ : ℝ, x = a + τ • (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h' : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := h
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := fun h1 => hne (plane_ext h0 h1)
    refine ⟨(x 1 - a 1) / (b 1 - a 1), plane_ext ?_ ?_⟩
    · rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h'
      have := h'.resolve_left h1
      simp [h0]; linarith
    · simp; field_simp; ring
  · refine ⟨(x 0 - a 0) / (b 0 - a 0), plane_ext ?_ ?_⟩
    · simp; field_simp; ring
    · simp; field_simp; linarith

/-- The points of the polygon on the line through two corners lie between the corners. -/
lemma mem_segment_of_det (ha : IsCorner S a) (hb : IsCorner S b) (hab : a ≠ b)
    (hx : x ∈ convexHull ℝ S) (h : det (b - a) (x - a) = 0) : x ∈ segment ℝ a b := by
  have haS := subset_convexHull ℝ S ha.1
  have hbS := subset_convexHull ℝ S hb.1
  obtain ⟨τ, rfl⟩ := eq_add_smul_of_det hab h
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rcases lt_or_ge τ 0 with h0 | h0
  · exfalso
    -- `a` lies between `x` and `b`
    have hd : 0 < 1 - τ := by linarith
    have : a ∈ openSegment ℝ (a + τ • (b - a)) b := by
      refine ⟨1 / (1 - τ), -τ / (1 - τ), by positivity, div_pos (by linarith) hd, by field_simp; ring,
        ?_⟩
      have : (1 - τ) • ((1 / (1 - τ)) • (a + τ • (b - a)) + (-τ / (1 - τ)) • b) = (1 - τ) • a := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
        module
      exact smul_right_injective _ hd.ne' this
    exact hab (ha.eq_of_openSegment hx hbS this).2.symm
  rcases le_or_gt τ 1 with h1 | h1
  · exact ⟨1 - τ, τ, by linarith, h0, by ring, by module⟩
  · exfalso
    have hτ : 0 < τ := by linarith
    have : b ∈ openSegment ℝ a (a + τ • (b - a)) := by
      refine ⟨(τ - 1) / τ, 1 / τ, div_pos (by linarith) hτ, by positivity, by field_simp; ring, ?_⟩
      have : τ • (((τ - 1) / τ) • a + (1 / τ) • (a + τ • (b - a))) = τ • b := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne']
        module
      exact smul_right_injective _ hτ.ne' this
    exact hab (hb.eq_of_openSegment haS hx this).1

/-- Three corners do not lie on a line. -/
lemma det_ne_zero (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : det (b - a) (c - a) ≠ 0 := by
  intro h
  have h1 := mem_segment_of_det ha hb hab (subset_convexHull ℝ S hc.1) h
  have h2 := mem_openSegment_of_ne_left_right hac hbc h1
  exact hac (hc.eq_of_openSegment (subset_convexHull ℝ S ha.1) (subset_convexHull ℝ S hb.1) h2).1

/-! ### The cut by a diagonal -/

/-- Let `x` lie between `y ∈ C` and `z`, on the side `⟪·, u θ⟫ ≤ p`. If the segment from `y` to
`z` meets the line only in points of `C`, then `x ∈ C`. -/
lemma mem_of_cut {C : Set Plane} (hC : Convex ℝ C) (hy : y ∈ C) (hyp : ⟪y, u θ⟫ ≤ p)
    (hzp : p ≤ ⟪z, u θ⟫) (hq : ∀ q ∈ segment ℝ y z, ⟪q, u θ⟫ = p → q ∈ C)
    (hx : x ∈ segment ℝ y z) (hxp : ⟪x, u θ⟫ ≤ p) : x ∈ C := by
  -- the point `q` of the line between `x` and `z`
  have hc : IsPreconnected (segment ℝ x z) := (convex_segment x z).isPreconnected
  obtain ⟨q, hqs, hqp⟩ := hc.intermediate_value (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    (continuous_inner_u θ).continuousOn ⟨hxp, hzp⟩
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
  obtain ⟨γ, δ, hγ, hδ, hγδ, rfl⟩ := hqs
  have hqyz : γ • (α • y + β • z) + δ • z ∈ segment ℝ y z :=
    (convex_segment y z) ⟨α, β, hα, hβ, hαβ, rfl⟩ (right_mem_segment ℝ y z) hγ hδ hγδ
  have hqC := hq _ hqyz hqp
  -- `q = y + σ (z - y)` with `σ = γ β + δ ≥ β`
  have hσ : β ≤ γ * β + δ := by nlinarith
  rcases eq_or_lt_of_le (hβ.trans hσ) with h0 | h0
  · have h1 : β = 0 := by linarith
    have h2 : α = 1 := by linarith
    rw [h1, h2, one_smul, zero_smul, add_zero]
    exact hy
  · have h1 : α • y + β • z = (1 - β / (γ * β + δ)) • y +
        (β / (γ * β + δ)) • (γ • (α • y + β • z) + δ • z) := by
      have e1 : α = 1 - β := by linarith
      have e2 : γ • (α • y + β • z) + δ • z = y + (γ * β + δ) • (z - y) := by
        rw [e1, show δ = 1 - γ by linarith]; module
      rw [e2, smul_add, smul_smul, div_mul_cancel₀ _ h0.ne', e1]
      module
    rw [h1]
    exact hC hy hqC (by rw [sub_nonneg, div_le_one h0]; exact hσ) (by positivity) (by ring)

/-- A diagonal from `a` to `b` with corners strictly on both sides cuts the polygon. -/
lemma cut_diagonal (hΩ : IsSimple Ω) (hS : S.Finite) (ha : IsCorner S a) (hb : IsCorner S b)
    (hab : a ≠ b) (hc : c ∈ S) (hd : d ∈ S)
    (hneg : det (b - a) (c - a) * det (b - a) (d - a) < 0) :
    ∃ S₁ S₂, S₁ ⊂ S ∧ S₂ ⊂ S ∧
      Ω (convexHull ℝ S) = Ω (convexHull ℝ S₁) + Ω (convexHull ℝ S₂) := by
  obtain ⟨φ, hφ⟩ := exists_polar (b - a)
  set l := ‖b - a‖
  have hl : 0 < l := by
    refine norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set θ := φ + π / 2 with hθ
  set p := ⟪a, u θ⟫ with hp
  have hdet : ∀ x, det (b - a) (x - a) = l * (⟪x, u θ⟫ - p) := fun x => by
    rw [hp, ← inner_sub_left, det, hφ, inner_u, hθ]
    simp [cos_add_pi_div_two, sin_add_pi_div_two]; ring
  have haS := subset_convexHull ℝ S ha.1
  have hbp : ⟪b, u θ⟫ = p := by
    have h1 := hdet b
    have h2 : det (b - a) (b - a) = 0 := by simp [det]; ring
    rw [h2] at h1
    have := (mul_eq_zero.1 h1.symm).resolve_left hl.ne'
    linarith
  have hline : ∀ q ∈ convexHull ℝ S, ⟪q, u θ⟫ = p → q ∈ segment ℝ a b := fun q hq hqp =>
    mem_segment_of_det ha hb hab hq (by rw [hdet, hqp, sub_self, mul_zero])
  set S₁ := {x ∈ S | ⟪x, u θ⟫ ≤ p}
  set S₂ := {x ∈ S | p ≤ ⟪x, u θ⟫}
  have hs1 : S₁ ⊆ S := fun x hx => hx.1
  have hs2 : S₂ ⊆ S := fun x hx => hx.1
  have hb1 : IsBody (convexHull ℝ S₁) := isBody_convexHull (hS.subset hs1)
  have hb2 : IsBody (convexHull ℝ S₂) := isBody_convexHull (hS.subset hs2)
  have hlin := (⟨fun x y => inner_add_left _ _ _, fun c x => by simp [inner_smul_left]⟩ :
    IsLinearMap ℝ fun x : Plane => ⟪x, u θ⟫)
  have h1 : convexHull ℝ S₁ ⊆ {x | ⟪x, u θ⟫ ≤ p} :=
    convexHull_min (fun x hx => hx.2) (convex_halfSpace_le hlin p)
  have h2 : convexHull ℝ S₂ ⊆ {x | p ≤ ⟪x, u θ⟫} :=
    convexHull_min (fun x hx => hx.2) (convex_halfSpace_ge hlin p)
  have a1 : a ∈ convexHull ℝ S₁ := subset_convexHull ℝ _ ⟨ha.1, le_rfl⟩
  have b1 : b ∈ convexHull ℝ S₁ := subset_convexHull ℝ _ ⟨hb.1, hbp.le⟩
  have a2 : a ∈ convexHull ℝ S₂ := subset_convexHull ℝ _ ⟨ha.1, le_rfl⟩
  have b2 : b ∈ convexHull ℝ S₂ := subset_convexHull ℝ _ ⟨hb.1, hbp.ge⟩
  have hU : convexHull ℝ S₁ ∪ convexHull ℝ S₂ = convexHull ℝ S := by
    refine Subset.antisymm (union_subset (convexHull_mono hs1) (convexHull_mono hs2)) ?_
    intro x hx
    have hSU : S = S₁ ∪ S₂ := by
      ext x
      exact ⟨fun h => (le_total ⟪x, u θ⟫ p).elim (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inr ⟨h, h'⟩,
        fun h => h.elim (fun h => hs1 h) fun h => hs2 h⟩
    have hx' := hx
    have n1 : S₁.Nonempty := ⟨a, ha.1, le_rfl⟩
    have n2 : S₂.Nonempty := ⟨a, ha.1, le_rfl⟩
    rw [hSU, _root_.convexHull_union n1 n2,
      _root_.mem_convexJoin] at hx'
    obtain ⟨y, hy, z, hz, hxyz⟩ := hx'
    have hsub : segment ℝ y z ⊆ convexHull ℝ S := (convex_convexHull ℝ S).segment_subset
      (convexHull_mono hs1 hy) (convexHull_mono hs2 hz)
    rcases le_total ⟪x, u θ⟫ p with h | h
    · left
      exact mem_of_cut hb1.2 hy (h1 hy) (h2 hz)
        (fun q hq hqp => hb1.2.segment_subset a1 b1 (hline q (hsub hq) hqp)) hxyz h
    · right
      have hn : ∀ x : Plane, ⟪x, u (θ + π)⟫ = -⟪x, u θ⟫ := fun x => by
        rw [u_add_pi, inner_neg_right]
      refine mem_of_cut (θ := θ + π) (p := -p) hb2.2 hz (by rw [hn]; exact neg_le_neg (h2 hz))
        (by rw [hn]; exact neg_le_neg (h1 hy)) (fun q hq hqp => ?_) (segment_symm ℝ y z ▸ hxyz)
        (by rw [hn]; exact neg_le_neg h)
      rw [hn] at hqp
      exact hb2.2.segment_subset a2 b2 (hline q (hsub (segment_symm ℝ y z ▸ hq)) (by linarith))
  have hI : convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ lineSet θ p := fun x hx =>
    le_antisymm (h1 hx.1) (h2 hx.2)
  have hΩ' := hΩ.cut (isBody_convexHull hS) hb1 hb2 hU hI
  rw [hdet, hdet] at hneg
  have hneg' : (⟪c, u θ⟫ - p) * (⟪d, u θ⟫ - p) < 0 := by
    have : l * (⟪c, u θ⟫ - p) * (l * (⟪d, u θ⟫ - p)) =
        l ^ 2 * ((⟪c, u θ⟫ - p) * (⟪d, u θ⟫ - p)) := by ring
    rw [this] at hneg
    exact neg_of_mul_neg_right hneg (by positivity)
  refine ⟨S₁, S₂, ⟨hs1, fun h => ?_⟩, ⟨hs2, fun h => ?_⟩, hΩ'⟩
  · nlinarith [(h hc).2, (h hd).2]
  · nlinarith [(h hc).2, (h hd).2]

/-- Among four corners there are two whose line separates the other two. -/
lemma exists_diagonal (ha : IsCorner S a) (hb : IsCorner S b) (hc : IsCorner S c)
    (hd : IsCorner S d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ∃ a' b' c' d', IsCorner S a' ∧ IsCorner S b' ∧ a' ≠ b' ∧ c' ∈ S ∧ d' ∈ S ∧
      det (b' - a') (c' - a') * det (b' - a') (d' - a') < 0 := by
  have h1 := det_ne_zero ha hb hc hab hac hbc
  have h2 := det_ne_zero ha hc hd hac had hcd
  have h3 := det_ne_zero ha hd hb had hab hbd.symm
  have e : ∀ v w, det v w = -det w v := fun v w => by simp [det]; ring
  have key : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < x * z ∨ 0 < x * y ∨ 0 < y * z := by
    intro x y z hx hy hz
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
      rcases lt_or_gt_of_ne hz with hz | hz
    · exact Or.inl (mul_pos_of_neg_of_neg hx hz)
    · exact Or.inr (Or.inl (mul_pos_of_neg_of_neg hx hy))
    · exact Or.inl (mul_pos_of_neg_of_neg hx hz)
    · exact Or.inr (Or.inr (mul_pos hy hz))
    · exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hy hz))
    · exact Or.inl (mul_pos hx hz)
    · exact Or.inr (Or.inl (mul_pos hx hy))
    · exact Or.inl (mul_pos hx hz)
  rcases key _ _ _ h1 h2 h3 with h | h | h
  · exact ⟨a, b, c, d, ha, hb, hab, hc.1, hd.1, by rw [e (b - a) (d - a)]; linarith⟩
  · exact ⟨a, c, b, d, ha, hc, hac, hb.1, hd.1, by rw [e (c - a) (b - a)]; linarith⟩
  · exact ⟨a, d, b, c, ha, hd, had, hb.1, hc.1, by rw [e (d - a) (c - a)]; linarith⟩

/-- Step 5: `Ω` is `0` on the convex hull of every finite set. -/
theorem hull_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hS : S.Finite) :
    Ω (convexHull ℝ S) = 0 := by
  classical
  -- induction on the number of points
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  have ih' : ∀ T, T ⊂ S → Ω (convexHull ℝ T) = 0 := fun T hT =>
    ih _ (ncard_lt_ncard hT hS) (hS.subset hT.1) rfl
  by_cases hcor : ∀ x ∈ S, IsCorner S x
  swap
  · -- a point that is not a corner can be left out
    push Not at hcor
    obtain ⟨x, hx, hnc⟩ := hcor
    have hx' : x ∈ convexHull ℝ (S \ {x}) := by
      by_contra h; exact hnc ⟨hx, h⟩
    have he : convexHull ℝ S = convexHull ℝ (S \ {x}) := by
      refine Subset.antisymm (convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _))
        (convexHull_mono sdiff_subset)
      by_cases h : y = x
      · rw [h]; exact hx'
      · exact subset_convexHull ℝ _ ⟨hy, h⟩
    rw [he]
    exact ih' _ ⟨sdiff_subset, fun h => (h hx).2 rfl⟩
  rcases lt_or_ge S.ncard 4 with h4 | h4
  · have : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
    rcases this with h | h | h | h
    · rw [(ncard_eq_zero hS).1 h, convexHull_empty, hΩ.civ.val.empty]
    · obtain ⟨a, rfl⟩ := ncard_eq_one.1 h
      rw [convexHull_singleton, ← segment_same ℝ a, hΩ.segment]
    · obtain ⟨a, b, -, rfl⟩ := ncard_eq_two.1 h
      rw [convexHull_pair, hΩ.segment]
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.1 h
      exact triangle_zero hΩ h1 (det_ne_zero (hcor a (by simp)) (hcor b (by simp))
        (hcor c (by simp)) hab hac hbc)
  · obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq h4
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := ncard_eq_four.1 hT
    obtain ⟨a', b', c', d', ha', hb', hab', hc', hd', hneg⟩ :=
      exists_diagonal (hcor a (hTS (by simp))) (hcor b (hTS (by simp))) (hcor c (hTS (by simp)))
        (hcor d (hTS (by simp))) hab hac had hbc hbd hcd
    obtain ⟨S₁, S₂, hS₁, hS₂, he⟩ := cut_diagonal hΩ hS ha' hb' hab' hc' hd' hneg
    rw [he, ih' S₁ hS₁, ih' S₂ hS₂, add_zero]

end Arche.Lessons.IntegralGeometry.Hadwiger
