import Arche.Lessons.Rigidity.ConvexSigns

/-! Edges and facets at a vertex, for geo.rigidity.convex.proof. A polytope is given by the finite
set `V` of its vertices, and a face by the set of the vertices on it. The plane `H` with `u = 1`
(seen from `v`) cuts the edges at `v` in the corners and the facets at `v` in the sides of `Q`. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexFaces
open ConvexPolygon ConvexVertex ConvexSigns

/-- The vertex set of a polytope that is not contained in a plane: each `v` can be separated from
the other points by a plane. -/
structure Body (V : Finset E) : Prop where
  exposed : ∀ v ∈ V, ∃ u : D, ∀ w ∈ V, w ≠ v → u v < u w
  solid : ∀ (l : D) (m : ℝ), (∀ v ∈ V, l v = m) → l = 0

/-- `v` and `w` are the ends of an edge: some linear function is largest exactly there. -/
def Adj (V : Finset E) (v w : E) : Prop :=
  v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ ∃ c : D, c v = c w ∧ ∀ x ∈ V, x ≠ v → x ≠ w → c x < c v

/-- The vertex sets of the facets. -/
def IsFacet (V f : Finset E) : Prop :=
  ∃ (c : D) (m : ℝ), c ≠ 0 ∧ (∀ x ∈ V, c x ≤ m) ∧ f = V.filter (fun x => c x = m) ∧ 3 ≤ f.card

def facets (V : Finset E) : Finset (Finset E) := V.powerset.filter (IsFacet V)

/-- The point in which the ray from `v` through `w` meets `H`. -/
def ray (u : D) (v w : E) : E := (u (w - v))⁻¹ • (w - v)

/-- There is a change at `(v,f)`: one of the two edges of `f` at `v` has the sign `+`. -/
def Change (V : Finset E) (σ : E → Prop) (v : E) (f : Finset E) : Prop :=
  (f.filter fun w => Adj V v w ∧ σ w).card = 1

variable {V : Finset E} {v : E} {u : D}

lemma Adj.symm {w : E} (h : Adj V v w) : Adj V w v := by
  obtain ⟨h1, h2, h3, c, h4, h5⟩ := h
  exact ⟨h2, h1, h3.symm, c, h4.symm, fun x hx a b => h4 ▸ h5 x hx b a⟩

lemma mem_facets {f : Finset E} : f ∈ facets V ↔ IsFacet V f := by
  simp only [facets, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, _, -, -, rfl, -⟩
  exact Finset.filter_subset _ _

lemma facet_subset {f : Finset E} (hf : f ∈ facets V) : f ⊆ V :=
  Finset.mem_powerset.1 (Finset.mem_filter.1 hf).1

section
variable (hu : ∀ w ∈ V, w ≠ v → u v < u w)
include hu

/-- A linear function has the same sign on `w - v` and at the point of the ray in `H`. -/
lemma ray_sign (c : D) {w : E} (hw : w ∈ V) (hwv : w ≠ v) :
    (c (ray u v w) = 0 ↔ c w = c v) ∧ (c (ray u v w) < 0 ↔ c w < c v) ∧
      (0 < c (ray u v w) ↔ c v < c w) := by
  have h : 0 < (u (w - v))⁻¹ := inv_pos.2 (by simpa using hu w hw hwv)
  simp only [ray, map_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_eq_zero, or_iff_right h.ne', map_sub, sub_eq_zero]
  · rw [← not_le, mul_nonneg_iff_of_pos_left h, not_le, map_sub, sub_neg]
  · rw [mul_pos_iff_of_pos_left h, map_sub, sub_pos]

lemma isSection (hV : Body V) (hv : v ∈ V) : Section (V.erase v) (ray u v) u where
  one := by
    intro w hw
    rw [Finset.mem_erase] at hw
    have : u (w - v) ≠ 0 := by simpa using (sub_pos.2 (hu w hw.2 hw.1)).ne'
    simp only [ray, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ this
  inj := by
    intro w hw w' hw' e
    rw [Finset.mem_erase] at hw hw'
    by_contra hne
    have a1 : 0 < u (w - v) := by simpa using hu w hw.2 hw.1
    have a2 : 0 < u (w' - v) := by simpa using hu w' hw'.2 hw'.1
    -- one of the two points would lie between `v` and the other
    have key : ∀ {w w' : E}, w ∈ V → w ≠ v → w' ∈ V → w' ≠ w → 0 < u (w - v) → 0 < u (w' - v) →
        ray u v w = ray u v w' → u (w' - v) < u (w - v) := by
      intro w w' hw hwv hw' hne a1 a2 e
      obtain ⟨c, hc⟩ := hV.exposed w hw
      have h1 := hc v hv hwv.symm
      have h2 := hc w' hw' hne
      have e' := congrArg c e
      simp only [ray, map_smul, smul_eq_mul] at e'
      rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff a1.ne' a2.ne'] at e'
      rw [map_sub c, map_sub c] at e'
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_pos.2 h1).le,
        mul_pos a1 (sub_pos.2 h2)]
    exact lt_asymm (key hw.2 hw.1 hw'.2 (Ne.symm hne) a1 a2 e)
      (key hw'.2 hw'.1 hw.2 hne a2 a1 e.symm)
  span := by
    intro l hl
    refine hV.solid l (l v) fun w hw => ?_
    by_cases h : w = v
    · rw [h]
    · exact (ray_sign hu l hw h).1.1 (hl w (Finset.mem_erase.2 ⟨h, hw⟩))

/-- The corners of `Q` are the points of the edges. -/
lemma corner_iff (hv : v ∈ V) {w : E} : IsCorner (V.erase v) (ray u v) w ↔ Adj V v w := by
  constructor
  · rintro ⟨hw, c, h0, hc⟩
    rw [Finset.mem_erase] at hw
    exact ⟨hv, hw.2, hw.1.symm, c, ((ray_sign hu c hw.2 hw.1).1.1 h0).symm, fun x hx h1 h2 =>
      (ray_sign hu c hx h1).2.1.1 (hc x (Finset.mem_erase.2 ⟨h1, hx⟩) h2)⟩
  · rintro ⟨-, hw, hne, c, h0, hc⟩
    refine ⟨Finset.mem_erase.2 ⟨hne.symm, hw⟩, c, (ray_sign hu c hw hne.symm).1.2 h0.symm, ?_⟩
    intro x hx hxw
    rw [Finset.mem_erase] at hx
    exact (ray_sign hu c hx.2 hx.1).2.1.2 (hc x hx.2 hx.1 hxw)

/-- The sides of `Q` are the sections of the facets. -/
lemma side_iff (hv : v ∈ V) {s : Finset E} (hs : v ∉ s) :
    IsSide (V.erase v) (ray u v) s ↔ IsFacet V (insert v s) := by
  constructor
  · rintro ⟨c, hc, hle, e, hcard⟩
    refine ⟨c, c v, hc, fun x hx => ?_, ?_, by rw [Finset.card_insert_of_notMem hs]; omega⟩
    · by_cases h : x = v
      · rw [h]
      · by_contra k
        exact absurd ((ray_sign hu c hx h).2.2.2 (not_le.1 k))
          (hle x (Finset.mem_erase.2 ⟨h, hx⟩)).not_gt
    · ext x
      by_cases h : x = v
      · simp [h, hv]
      · simp only [e, Finset.mem_insert, h, Finset.mem_filter, Finset.mem_erase, false_or, ne_eq,
          not_false_iff, true_and]
        exact and_congr_right fun hx => (ray_sign hu c hx h).1
  · rintro ⟨c, m, hc, hle, e, hcard⟩
    rw [Finset.card_insert_of_notMem hs] at hcard
    have hm : c v = m := by
      have := Finset.mem_insert_self v s
      rw [e] at this
      exact (Finset.mem_filter.1 this).2
    subst hm
    refine ⟨c, hc, fun x hx => ?_, ?_, by omega⟩
    · rw [Finset.mem_erase] at hx
      by_contra k
      exact absurd ((ray_sign hu c hx.2 hx.1).2.2.1 (not_le.1 k)) (hle x hx.2).not_gt
    · ext x
      by_cases h : x = v
      · simp [h, hs]
      · have := Finset.ext_iff.1 e x
        simp only [Finset.mem_insert, h, false_or, Finset.mem_filter] at this
        simp only [this, Finset.mem_filter, Finset.mem_erase, ne_eq, h, not_false_iff, true_and]
        exact and_congr_right fun hx => (ray_sign hu c hx h).1.symm

/-- Facets at `v` are counted as sides of `Q`. -/
lemma card_facets_at (hv : v ∈ V) (p : Finset E → Prop) :
    ((facets V).filter fun f => v ∈ f ∧ p f).card =
      ((sides (V.erase v) (ray u v)).filter fun s => p (insert v s)).card := by
  have hns : ∀ s ∈ sides (V.erase v) (ray u v), v ∉ s := fun s hs hvs =>
    absurd ((Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hvs) (Finset.notMem_erase _ _)
  refine Finset.card_bij' (fun f _ => f.erase v) (fun s _ => insert v s) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_facets] at hf
    rw [Finset.mem_filter, mem_sides, side_iff hu hv (Finset.notMem_erase _ _),
      Finset.insert_erase hf.2.1]
    exact ⟨hf.1, hf.2.2⟩
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_filter, mem_facets, ← side_iff hu hv (hns s hs.1), ← mem_sides]
    exact ⟨hs.1, Finset.mem_insert_self _ _, hs.2⟩
  · intro f hf
    exact Finset.insert_erase (Finset.mem_filter.1 hf).2.1
  · intro s hs
    exact Finset.erase_insert (hns s (Finset.mem_filter.1 hs).1)

/-- The edges of a facet at `v` are the corners of the side. -/
lemma plus_ray (hv : v ∈ V) (σ : E → Prop) (s : Finset E) :
    plus (V.erase v) (ray u v) σ s = (insert v s).filter fun w => Adj V v w ∧ σ w := by
  ext w
  simp only [plus, Finset.mem_filter, corner_iff hu hv, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd rfl h2.1.2.2.1
    · exact ⟨h1, h2⟩

lemma corners_ray (hv : v ∈ V) :
    corners (V.erase v) (ray u v) = V.filter (Adj V v) := by
  ext w
  rw [mem_corners, corner_iff hu hv, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩

end

/-- Exactly two edges of a facet meet in each of its vertices. -/
lemma two_edges (hV : Body V) {f : Finset E} (hf : f ∈ facets V) (hvf : v ∈ f) :
    (f.filter (Adj V v)).card = 2 := by
  have hv := facet_subset hf hvf
  obtain ⟨u, hu⟩ := hV.exposed v hv
  have hs : IsSide (V.erase v) (ray u v) (f.erase v) := by
    rw [side_iff hu hv (Finset.notMem_erase _ _), Finset.insert_erase hvf]
    exact mem_facets.1 hf
  obtain ⟨x, y, hxy, -, -, -, -, -, -, e⟩ := plus_eq (isSection hu hV hv) hs fun _ => True
  rw [plus_ray hu hv, Finset.insert_erase hvf] at e
  simp only [and_true, Finset.filter_true] at e
  rw [e, Finset.card_pair hxy]

/-- At each vertex there are as many facets as edges. -/
lemma card_at (hV : Body V) (hv : v ∈ V) :
    ((facets V).filter fun f => v ∈ f).card = (V.filter (Adj V v)).card := by
  obtain ⟨u, hu⟩ := hV.exposed v hv
  have h1 := card_facets_at hu hv fun _ => True
  have h2 := sum_plus (isSection hu hV hv) fun _ => True
  have h3 : ∀ s ∈ sides (V.erase v) (ray u v),
      (plus (V.erase v) (ray u v) (fun _ => True) s).card = 2 := by
    intro s hs
    obtain ⟨x, y, hxy, -, -, -, -, -, -, e⟩ :=
      plus_eq (isSection hu hV hv) (mem_sides.1 hs) fun _ => True
    rw [e, Finset.filter_true, Finset.card_pair hxy]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, corners_ray hu hv] at h2
  simp only [and_true, Finset.filter_true] at h1 h2
  omega

/-- geo.rigidity.convex.proof, step 1, the geometric part. If there are fewer than four changes at
`v`, a linear function is positive on the edges with `+` and negative on the edges with `-`. -/
theorem separate_edges (hV : Body V) (hv : v ∈ V) (σ : E → Prop)
    (hσ : ((facets V).filter fun f => v ∈ f ∧ Change V σ v f).card < 4) :
    ∃ l : D, ∀ w, Adj V v w → (σ w → 0 < l (w - v)) ∧ (¬ σ w → l (w - v) < 0) := by
  obtain ⟨u, hu⟩ := hV.exposed v hv
  have hc : (changes (V.erase v) (ray u v) σ).card < 4 := by
    rw [card_facets_at hu hv] at hσ
    refine lt_of_eq_of_lt (congrArg _ ?_) hσ
    ext s
    rw [changes, Finset.mem_filter, Finset.mem_filter, plus_ray hu hv, Change]
  obtain ⟨l, hl⟩ := separate (isSection hu hV hv) σ hc
  refine ⟨l, fun w hw => ?_⟩
  have h1 := hl w ((corner_iff hu hv).2 hw)
  have h2 := ray_sign hu l hw.2.1 hw.2.2.1.symm
  rw [map_sub, sub_pos, sub_neg, ← h2.2.1, ← h2.2.2]
  exact h1

/-- If a linear function is smaller than at `v` somewhere, it is so at the end of an edge at `v`. -/
lemma exists_lower (hV : Body V) (hv : v ∈ V) (c : D) {w : E} (hw : w ∈ V) (hc : c w < c v) :
    ∃ x, Adj V v x ∧ c x < c v := by
  obtain ⟨u, hu⟩ := hV.exposed v hv
  have h := isSection hu hV hv
  have hwv : w ≠ v := by rintro rfl; exact lt_irrefl _ hc
  have hwI : w ∈ V.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
  have top : ∀ l : D, (∀ m : ℝ, l ≠ m • u) →
      ∃ x, IsCorner (V.erase v) (ray u v) x ∧ ∀ i ∈ V.erase v, l (ray u v i) ≤ l (ray u v x) := by
    intro l hl
    obtain ⟨x, hx, hm⟩ := Finset.exists_max_image _ (fun i => l (ray u v i)) ⟨w, hwI⟩
    let c' : D := l - l (ray u v x) • u
    have ev : ∀ i ∈ V.erase v, c' (ray u v i) = l (ray u v i) - l (ray u v x) := fun i hi => by
      simp [c', h.one i hi]
    by_cases hx' : IsCorner (V.erase v) (ray u v) x
    · exact ⟨x, hx', hm⟩
    have : ∃ y ∈ V.erase v, y ≠ x ∧ c' (ray u v y) = 0 := by
      by_contra hn
      push Not at hn
      exact hx' ⟨hx, c', by simp [ev x hx], fun j hj hjx =>
        lt_of_le_of_ne (by rw [ev j hj]; linarith [hm j hj]) (hn j hj hjx)⟩
    obtain ⟨y, hy, hyx, hy0⟩ := this
    obtain ⟨a, b, -, ha, -, has, -⟩ := two_corners h ⟨c', sub_ne_zero.2 (hl _),
      fun i hi => by rw [ev i hi]; linarith [hm i hi], rfl,
      Finset.one_lt_card.2 ⟨x, by simpa [ev x hx] using hx, y, by simpa [hy0] using hy, hyx.symm⟩⟩
    have := (Finset.mem_filter.1 has).2
    rw [ev a ha.1] at this
    exact ⟨a, ha, fun i hi => (hm i hi).trans (by linarith)⟩
  have hneg := (ray_sign hu c hw hwv).2.1.2 hc
  have fin : ∀ x, IsCorner (V.erase v) (ray u v) x → c (ray u v x) < 0 →
      ∃ x, Adj V v x ∧ c x < c v := fun x hx k =>
    ⟨x, (corner_iff hu hv).1 hx, (ray_sign hu c (Finset.mem_erase.1 hx.1).2
      (Finset.mem_erase.1 hx.1).1).2.1.1 k⟩
  by_cases hcu : ∃ m : ℝ, c = m • u
  · obtain ⟨m, rfl⟩ := hcu
    obtain ⟨l, hl, l1, -⟩ := exists_line (ray u v w) (ray u v w)
    obtain ⟨x, hx, -⟩ := top l fun k e => hl <| by
      have := LinearMap.congr_fun e (ray u v w)
      rw [l1, LinearMap.smul_apply, h.one w hwI, smul_eq_mul, mul_one] at this
      rw [e, ← this, zero_smul]
    refine fin x hx ?_
    simpa [h.one x hx.1, h.one w hwI] using hneg
  · push Not at hcu
    obtain ⟨x, hx, hm⟩ := top (-c) fun m e => hcu (-m) ((neg_eq_iff_eq_neg.1 e).trans (neg_smul m u).symm)
    have := hm w hwI
    simp only [LinearMap.neg_apply] at this
    exact fin x hx (by linarith)

end Arche.Lessons.Rigidity.ConvexFaces
