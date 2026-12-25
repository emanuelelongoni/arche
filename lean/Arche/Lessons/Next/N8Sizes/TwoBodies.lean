import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.GroupTheory.CosetCover
import Arche.Lessons.Next.N8Sizes.TwoParts

/-! Any two figures, cut into two parts (`x.set.match.two-bodies`). -/

namespace Arche.Lessons.Next.N8Sizes.TwoBodies

open Function Set Metric

/-- The plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- A similarity of the plane: a map that multiplies all distances by the same positive factor. -/
def IsSimilarity (s : P → P) : Prop := ∃ k > 0, ∀ x y, dist (s x) (s y) = k * dist x y

theorem IsSimilarity.injective {s : P → P} (h : IsSimilarity s) : Injective s := by
  obtain ⟨k, hk, h⟩ := h
  intro x y e
  have := h x y
  rw [e, dist_self, eq_comm, mul_eq_zero] at this
  exact dist_eq_zero.1 (this.resolve_left hk.ne')

/-- Step 1. If `M` is bounded and `N` contains a disc, the similarity `s(x) = q + (r/ϱ)(x - p)` maps
`M` into `N`. -/
theorem shrink {M N : Set P} (hM : Bornology.IsBounded M) {q : P} {r : ℝ} (hr : 0 < r)
    (hN : closedBall q r ⊆ N) : ∃ s, IsSimilarity s ∧ MapsTo s M N := by
  obtain ⟨R, hR, hMR⟩ := hM.subset_closedBall_lt 0 (0 : P)
  have hk : 0 < r / R := div_pos hr hR
  have hs : ∀ x y : P, dist (q + (r / R) • (x - 0)) (q + (r / R) • (y - 0)) = r / R * dist x y := by
    intro x y
    rw [dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hk.le]
  refine ⟨fun x => q + (r / R) • (x - 0), ⟨r / R, hk, hs⟩, fun x hx => hN ?_⟩
  have h1 : dist x 0 ≤ R := hMR hx
  have h2 := hs x 0
  rw [sub_self, smul_zero, add_zero] at h2
  rw [mem_closedBall, h2]
  calc r / R * dist x 0 ≤ r / R * R := mul_le_mul_of_nonneg_left h1 hk.le
    _ = r := div_mul_cancel₀ r hR.ne'

/-- Part (a). -/
theorem part_a {M N : Set P} (hM : Bornology.IsBounded M) (hN : Bornology.IsBounded N)
    (hMd : ∃ p, ∃ r > 0, closedBall p r ⊆ M) (hNd : ∃ q, ∃ r > 0, closedBall q r ⊆ N) :
    ∃ (M₁ M₂ N₁ N₂ : Set P) (s t : P → P), Disjoint M₁ M₂ ∧ M = M₁ ∪ M₂ ∧ Disjoint N₁ N₂ ∧
      N = N₁ ∪ N₂ ∧ IsSimilarity s ∧ IsSimilarity t ∧ s '' M₁ = N₁ ∧ t '' N₂ = M₂ := by
  obtain ⟨q, r, hr, hq⟩ := hNd
  obtain ⟨p, r', hr', hp⟩ := hMd
  obtain ⟨s, hs, hsM⟩ := shrink hM hr hq
  obtain ⟨t, ht, htN⟩ := shrink hN hr' hp
  -- the theorem on two parts, for the restrictions of `s` to `M` and of `t` to `N`
  obtain ⟨X₁, X₂, Y₁, Y₂, hX, hXu, hY, hYu, h1, h2, -⟩ :=
    TwoParts.two_parts (hsM.restrict_inj.2 hs.injective.injOn) (htN.restrict_inj.2 ht.injective.injOn)
  refine ⟨(↑) '' X₁, (↑) '' X₂, (↑) '' Y₁, (↑) '' Y₂, s, t,
    (disjoint_image_iff Subtype.val_injective).2 hX, ?_,
    (disjoint_image_iff Subtype.val_injective).2 hY, ?_, hs, ht, ?_, ?_⟩
  · rw [← image_union, hXu, image_univ, Subtype.range_coe]
  · rw [← image_union, hYu, image_univ, Subtype.range_coe]
  · rw [← h1, image_image, image_image]; rfl
  · rw [← h2, image_image, image_image]; rfl

/-- The line through `p` with the direction `v`. -/
def line (p v : P) : Set P := {x | ∃ c : ℝ, x = p + c • v}

/-- Step 2. A similarity is an injective affine map. -/
theorem affine {s : P → P} (h : IsSimilarity s) :
    ∃ L : P →ₗ[ℝ] P, Injective L ∧ ∀ x, s x = s 0 + L x := by
  obtain ⟨k, hk, hs⟩ := h
  have hi : Isometry fun x => k⁻¹ • s x := Isometry.of_dist_eq fun x y => by
    rw [dist_smul₀, hs, Real.norm_of_nonneg (inv_pos.2 hk).le, inv_mul_cancel_left₀ hk.ne']
  let g := hi.affineIsometryOfStrictConvexSpace
  have hg : ∀ x, g x = k⁻¹ • s x := fun x => rfl
  have hsx : ∀ x, s x = s 0 + (k • g.linear) x := by
    intro x
    have h1 : g x = g.linear x + g 0 := by
      have := g.toAffineMap.map_vadd 0 x
      simpa using this
    rw [hg, hg] at h1
    have h2 : k • (k⁻¹ • s x) = k • (g.linear x + k⁻¹ • s 0) := by rw [h1]
    rw [smul_add, smul_inv_smul₀ hk.ne', smul_inv_smul₀ hk.ne'] at h2
    rw [h2, add_comm]; rfl
  refine ⟨k • g.linear, fun x y e => IsSimilarity.injective ⟨k, hk, hs⟩ ?_, hsx⟩
  rw [hsx x, hsx y, e]

/-- Step 2. A similarity maps lines to lines. -/
theorem maps_lines {s : P → P} (h : IsSimilarity s) (p : P) {v : P} (hv : v ≠ 0) :
    ∃ p' v', v' ≠ 0 ∧ s '' line p v = line p' v' := by
  obtain ⟨L, hL, hs⟩ := affine h
  refine ⟨s p, L v, fun e => hv (hL (e.trans L.map_zero.symm)), ?_⟩
  have key : ∀ c : ℝ, s (p + c • v) = s p + c • L v := by
    intro c
    rw [hs (p + c • v), hs p, map_add, map_smul, add_assoc]
  ext x
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, key c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, key c⟩

/-- Step 2. A similarity has an inverse, and this is a similarity. -/
theorem inverse {s : P → P} (h : IsSimilarity s) :
    ∃ t, IsSimilarity t ∧ LeftInverse t s ∧ RightInverse t s := by
  obtain ⟨L, hL, hs⟩ := affine h
  have hsurj : Surjective s := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hL (y - s 0)
    exact ⟨x, by rw [hs, hx]; abel⟩
  obtain ⟨t, hl, hr⟩ := bijective_iff_has_inverse.1 ⟨h.injective, hsurj⟩
  obtain ⟨k, hk, hd⟩ := h
  refine ⟨t, ⟨k⁻¹, inv_pos.2 hk, fun x y => ?_⟩, hl, hr⟩
  have := hd (t x) (t y)
  rw [hr x, hr y] at this
  rw [this, inv_mul_cancel_left₀ hk.ne']

/-- Step 2. Finitely many lines do not cover a disc: take a chord whose direction belongs to none of
the lines. -/
theorem lines_miss {k : ℕ} (p v : Fin k → P) (q : P) {r : ℝ} (hr : 0 < r) :
    ¬ ball q r ⊆ ⋃ i, line (p i) (v i) := by
  classical
  intro hcov
  -- the direction `w`
  obtain ⟨w, hw0, hw⟩ : ∃ w : P, w ≠ 0 ∧ ∀ i, w ∉ Submodule.span ℝ {v i} := by
    have hfin : Module.finrank ℝ P = 2 := by simp
    have hne : ∀ u : P, Submodule.span ℝ {u} ≠ ⊤ := by
      intro u e
      have h1 := finrank_span_le_card (R := ℝ) ({u} : Set P)
      rw [e, finrank_top, hfin] at h1
      simp at h1
    let S : Finset (Subspace ℝ P) :=
      insert (Submodule.span ℝ {0}) (Finset.univ.image fun i => Submodule.span ℝ {v i})
    have hS : ⊤ ∉ S := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hne _ h.symm
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact hne _ hi
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hS)
    simp only [mem_iUnion, not_exists] at hw
    refine ⟨w, fun e => hw _ (Finset.mem_insert_self _ _) (by rw [e]; exact Submodule.zero_mem _), fun i hi => ?_⟩
    exact hw _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hi
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- the chord of the points `q + c w` with `0 < c < r / ‖w‖`
  have hchord : ∀ c : Ioo 0 (r / ‖w‖), ∃ i, q + (c : ℝ) • w ∈ line (p i) (v i) := by
    intro c
    refine mem_iUnion.1 (hcov ?_)
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg c.2.1.le]
    exact (lt_div_iff₀ hwn).1 c.2.2
  choose i hi using hchord
  have : Infinite (Ioo 0 (r / ‖w‖)) := (Ioo_infinite (div_pos hr hwn)).to_subtype
  -- two points of the chord lie on one line
  obtain ⟨c, d, hcd, e⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨a, ha⟩ := hi c
  obtain ⟨b, hb⟩ := hi d
  rw [← e] at hb
  have hsub : ((c : ℝ) - d) • w = (a - b) • v (i c) := by
    rw [sub_smul, sub_smul]
    have := congrArg₂ (· - ·) ha hb
    simpa using this
  have hne : (c : ℝ) - d ≠ 0 := sub_ne_zero.2 fun h => hcd (Subtype.ext h)
  refine hw (i c) (Submodule.mem_span_singleton.2 ⟨((c : ℝ) - d)⁻¹ * (a - b), ?_⟩)
  rw [mul_smul, ← hsub, inv_smul_smul₀ hne]

/-- Part (b), for a set `M` on a segment and a set `N` that contains an open disc. The parts need not
be disjoint, and for each part the similarity may lead in either direction. -/
theorem part_b {M N : Set P} {a b : P} (hab : a ≠ b) (hM : M ⊆ segment ℝ a b) {q : P} {r : ℝ}
    (hr : 0 < r) (hN : ball q r ⊆ N) (k : ℕ) :
    ¬ ∃ M' N' : Fin k → Set P, M = ⋃ i, M' i ∧ N = ⋃ i, N' i ∧
      ∀ i, ∃ s, IsSimilarity s ∧ (s '' M' i = N' i ∨ s '' N' i = M' i) := by
  rintro ⟨M', N', hM', hN', hs⟩
  have hdir : ∀ i, ∃ s, IsSimilarity s ∧ s '' M' i = N' i := by
    intro i
    obtain ⟨s, h, e | e⟩ := hs i
    · exact ⟨s, h, e⟩
    · obtain ⟨t, ht, hl, -⟩ := inverse h
      exact ⟨t, ht, by rw [← e, hl.image_image]⟩
  have hseg : ∀ i, M' i ⊆ line a (b - a) := by
    intro i x hx
    have hx' : x ∈ segment ℝ a b := hM (hM' ▸ mem_iUnion.2 ⟨i, hx⟩)
    rw [segment_eq_image'] at hx'
    obtain ⟨c, -, rfl⟩ := hx'
    exact ⟨c, rfl⟩
  have hline : ∀ i, ∃ p v, N' i ⊆ line p v := by
    intro i
    obtain ⟨s, h, e⟩ := hdir i
    obtain ⟨p, v, -, hl⟩ := maps_lines h a (sub_ne_zero.2 hab.symm)
    exact ⟨p, v, e ▸ hl ▸ image_mono (hseg i)⟩
  choose p v hpv using hline
  exact lines_miss p v q hr ((hN.trans hN'.subset).trans (iUnion_mono hpv))

/-- `x.set.match.two-bodies.solution`. (a) Two bounded sets of the plane that contain discs can be cut
into two parts each, such that the parts are similar in pairs. (b) A segment and a disc cannot be cut
into finitely many parts that are similar in pairs. -/
theorem two_bodies :
    (∀ M N : Set P, Bornology.IsBounded M → Bornology.IsBounded N →
      (∃ p, ∃ r > 0, closedBall p r ⊆ M) → (∃ q, ∃ r > 0, closedBall q r ⊆ N) →
      ∃ (M₁ M₂ N₁ N₂ : Set P) (s t : P → P), Disjoint M₁ M₂ ∧ M = M₁ ∪ M₂ ∧ Disjoint N₁ N₂ ∧
        N = N₁ ∪ N₂ ∧ IsSimilarity s ∧ IsSimilarity t ∧ s '' M₁ = N₁ ∧ t '' N₂ = M₂) ∧
    ∀ (a b q : P) (r : ℝ), a ≠ b → 0 < r → ∀ N, N = ball q r ∨ N = closedBall q r → ∀ k : ℕ,
      ¬ ∃ M' N' : Fin k → Set P, segment ℝ a b = ⋃ i, M' i ∧ N = ⋃ i, N' i ∧
        ∀ i, ∃ s, IsSimilarity s ∧ (s '' M' i = N' i ∨ s '' N' i = M' i) := by
  refine ⟨fun M N hM hN hMd hNd => part_a hM hN hMd hNd, fun a b q r hab hr N hN k => ?_⟩
  refine part_b (q := q) hab Subset.rfl hr ?_ k
  rcases hN with rfl | rfl
  · exact Subset.rfl
  · exact ball_subset_closedBall

end Arche.Lessons.Next.N8Sizes.TwoBodies
