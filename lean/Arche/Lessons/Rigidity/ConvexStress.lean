import Arche.Lessons.Rigidity.ConvexEuler

/-! Steps 1, 2 and 3 of geo.rigidity.convex.proof: the balance of the forces, the count of the
changes, and the restriction to the vertices that carry stress. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.ConvexStress
open ConvexPolygon ConvexVertex ConvexSigns ConvexFaces ConvexEuler

/-- A stress on the edges of the polytope with the vertex set `V`. -/
structure Stress (V : Finset E) (ω : E → E → ℝ) : Prop where
  symm : ∀ v w, ω v w = ω w v
  off : ∀ v w, ω v w ≠ 0 → Adj V v w
  balance : ∀ v ∈ V, ∑ w ∈ V, ω v w • (v - w) = 0

variable {V : Finset E} {ω : E → E → ℝ} {v : E}

/-- geo.rigidity.convex.proof, step 1. If the stress is not `0` on all edges at `v`, there are at
least four changes at `v`, however the signs of the edges without stress are chosen. -/
theorem four_changes (hV : Body V) (hω : Stress V ω) (hv : v ∈ V) (σ : E → Prop)
    (hp : ∀ w, 0 < ω v w → σ w) (hn : ∀ w, ω v w < 0 → ¬ σ w) (hne : ∃ w, ω v w ≠ 0) :
    4 ≤ ((facets V).filter fun f => v ∈ f ∧ Change V σ v f).card := by
  by_contra hlt
  obtain ⟨l, hl⟩ := separate_edges hV hv σ (not_le.1 hlt)
  -- all terms of the balance have the same sign
  have term : ∀ w ∈ V, 0 ≤ ω v w * l (w - v) := by
    intro w _
    rcases lt_trichotomy (ω v w) 0 with h | h | h
    · exact (mul_pos_of_neg_of_neg h ((hl w (hω.off v w h.ne)).2 (hn w h))).le
    · rw [h, zero_mul]
    · exact (mul_pos h ((hl w (hω.off v w h.ne')).1 (hp w h))).le
  have sum : ∑ w ∈ V, ω v w * l (w - v) = 0 := by
    have := congrArg l (hω.balance v hv)
    rw [map_sum, map_zero] at this
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [map_smul, map_sub, smul_eq_mul]; ring
  obtain ⟨w, hw⟩ := hne
  have hadj := hω.off v w hw
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg term).1 sum w hadj.2.1
  have h1 := (mul_eq_zero.1 h0).resolve_left hw
  by_cases h : σ w
  · exact ((hl w hadj).1 h).ne' h1
  · exact ((hl w hadj).2 h).ne h1

/-- geo.rigidity.convex.proof, step 2. There is no stress for which each vertex lies on an edge
that carries stress: `4V ≤ N ≤ 4E - 4F = 4V - 8`. -/
theorem not_all (hV : Body V) (hω : Stress V ω) (hall : ∀ v ∈ V, ∃ w, ω v w ≠ 0) : False := by
  obtain ⟨c, hc⟩ := exists_generic V
  let σ : E → E → Prop := fun v w => 0 < ω v w
  -- the number `N` of all changes, counted at the vertices and at the facets
  have count := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V)
    (t := facets V) (fun v f => v ∈ f ∧ Change V (σ v) v f)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at count
  have lower : V.card * 4 ≤
      ∑ v ∈ V, ((facets V).filter fun f => v ∈ f ∧ Change V (σ v) v f).card :=
    Finset.card_nsmul_le_sum V _ 4 fun v hv =>
      four_changes hV hω hv (σ v) (fun _ h => h) (fun _ h => h.not_gt) (hall v hv)
  have upper : ∑ f ∈ facets V, ((V.filter fun v => v ∈ f ∧ Change V (σ v) v f).card + 4) ≤
      ∑ f ∈ facets V, 2 * f.card := by
    refine Finset.sum_le_sum fun f hf => ?_
    have h1 := facet_changes hV hc hf σ fun v w h => by simpa only [σ, hω.symm w v] using h
    refine le_trans (Nat.add_le_add_right (Finset.card_le_card fun v hv => ?_) 4) h1
    exact Finset.mem_filter.2 (Finset.mem_filter.1 hv).2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    sum_facets hV] at upper
  have euler := euler_sum hV hc
  omega

/-- Each edge lies in exactly two facets. -/
lemma two_facets (hV : Body V) {w : E} (h : Adj V v w) :
    ((facets V).filter fun f => v ∈ f ∧ w ∈ f).card = 2 := by
  obtain ⟨u, hu⟩ := hV.exposed v h.1
  rw [← card_sides_at (isSection hu hV h.1) ((corner_iff hu h.1).2 h)]
  have h1 := card_facets_at hu h.1 fun f => w ∈ f
  simp only [Finset.mem_insert, h.2.2.1.symm, false_or] at h1
  convert h1

/-- If at most one edge at `v` has the sign `+`, there are at most two changes at `v`. -/
lemma few_changes (hV : Body V) (τ : E → Prop)
    (h1 : ∀ w w', Adj V v w → τ w → Adj V v w' → τ w' → w = w') :
    ((facets V).filter fun f => v ∈ f ∧ Change V τ v f).card ≤ 2 := by
  by_cases hex : ∃ w, Adj V v w ∧ τ w
  · obtain ⟨w, hw, hτ⟩ := hex
    rw [← two_facets hV hw]
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨hf, hvf, hch⟩ := Finset.mem_filter.1 hf
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hch
    obtain ⟨hxf, hx1, hx2⟩ := Finset.mem_filter.1 (hx.ge (Finset.mem_singleton_self x))
    exact Finset.mem_filter.2 ⟨hf, hvf, h1 x w hx1 hx2 hw hτ ▸ hxf⟩
  · rw [Finset.card_eq_zero.2 ?_]
    · omega
    rw [Finset.filter_eq_empty_iff]
    rintro f - ⟨-, hch⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hch
    exact hex ⟨x, (Finset.mem_filter.1 (hx.ge (Finset.mem_singleton_self x))).2⟩

/-- Exchanging the signs does not alter the changes. -/
lemma change_not (hV : Body V) {f : Finset E} (hf : f ∈ facets V) (hvf : v ∈ f) (τ : E → Prop) :
    Change V (fun w => ¬ τ w) v f ↔ Change V τ v f := by
  have h := two_edges hV hf hvf
  have h' := Finset.card_filter_add_card_filter_not (s := f.filter (Adj V v)) τ
  rw [Finset.filter_filter, Finset.filter_filter, h] at h'
  have h2 : (f.filter fun w => Adj V v w ∧ τ w).card +
      (f.filter fun w => Adj V v w ∧ ¬ τ w).card = 2 := by convert h'
  have e1 : Change V (fun w => ¬ τ w) v f ↔
      (f.filter fun w => Adj V v w ∧ ¬ τ w).card = 1 := by unfold Change; convert Iff.rfl
  have e2 : Change V τ v f ↔ (f.filter fun w => Adj V v w ∧ τ w).card = 1 := by unfold Change; convert Iff.rfl
  rw [e1, e2]
  omega

/-- At a vertex that carries stress at least four edges carry stress. Otherwise one sign occurs at
most once; give the edges without stress the other sign. -/
lemma four_edges (hV : Body V) (hω : Stress V ω) (hv : v ∈ V) (hne : ∃ w, ω v w ≠ 0) :
    4 ≤ (V.filter fun w => ω v w ≠ 0).card := by
  by_contra hlt
  have hsum : (V.filter fun w => 0 < ω v w).card + (V.filter fun w => ω v w < 0).card =
      (V.filter fun w => ω v w ≠ 0).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
      exact and_congr_right fun _ => ⟨fun h => h.elim (fun k => k.ne') fun k => k.ne,
        fun h => (lt_or_gt_of_ne h).symm⟩
    · rw [Finset.disjoint_filter]
      exact fun w _ h k => lt_asymm h k
  have one : ∀ τ : E → Prop, (V.filter τ).card ≤ 1 →
      ∀ w w', Adj V v w → τ w → Adj V v w' → τ w' → w = w' := fun τ h w w' a b a' b' =>
    Finset.card_le_one.1 h w (Finset.mem_filter.2 ⟨a.2.1, b⟩) w' (Finset.mem_filter.2 ⟨a'.2.1, b'⟩)
  rcases le_or_gt (V.filter fun w => 0 < ω v w).card 1 with h | h
  · have h1 := few_changes hV (fun w => 0 < ω v w) (one _ h)
    have h2 := four_changes hV hω hv (fun w => 0 < ω v w) (fun _ h => h) (fun _ h => h.not_gt) hne
    omega
  · have h1 := few_changes hV (fun w => ω v w < 0) (one _ (by omega))
    have h2 := four_changes hV hω hv (fun w => ¬ ω v w < 0) (fun _ h => h.not_gt)
      (fun _ h k => k h) hne
    have h3 : ((facets V).filter fun f => v ∈ f ∧ Change V (fun w => ¬ ω v w < 0) v f) =
        (facets V).filter fun f => v ∈ f ∧ Change V (fun w => ω v w < 0) v f :=
      Finset.filter_congr fun f hf => and_congr_right fun k => change_not hV hf k _
    rw [h3] at h2
    omega

/-- geo.rigidity.convex.proof, step 3. Every stress is `0`: otherwise restrict it to the convex
hull of the vertices that carry stress. -/
theorem stress_zero (hV : Body V) (hω : Stress V ω) (v w : E) : ω v w = 0 := by
  by_contra hvw
  let W := V.filter fun x => ∃ y, ω x y ≠ 0
  have mem : ∀ {x y}, ω x y ≠ 0 → x ∈ W := fun {x y} h =>
    Finset.mem_filter.2 ⟨(hω.off x y h).1, y, h⟩
  have mem' : ∀ {x y}, ω x y ≠ 0 → y ∈ W := fun {x y} h => mem (hω.symm x y ▸ h)
  have sub : ∀ {x}, x ∈ W → x ∈ V := fun h => (Finset.mem_filter.1 h).1
  -- `W` is not contained in a plane
  have hW : Body W := by
    refine ⟨fun x hx => ?_, fun l m hl => ?_⟩
    · obtain ⟨u, hu⟩ := hV.exposed x (sub hx)
      exact ⟨u, fun y hy => hu y (sub hy)⟩
    · have hv := (hω.off v w hvw).1
      have h4 := four_edges hV hω hv ⟨w, hvw⟩
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (by omega :
        2 < (V.filter fun w => ω v w ≠ 0).card)
      obtain ⟨u, hu⟩ := hV.exposed v hv
      have on : ∀ x ∈ V.filter (fun w => ω v w ≠ 0),
          IsCorner (V.erase v) (ray u v) x ∧ l (ray u v x) = 0 := by
        intro x hx
        have hx' := (Finset.mem_filter.1 hx).2
        have hadj := hω.off v x hx'
        exact ⟨(corner_iff hu hv).2 hadj, (ray_sign hu l hadj.2.1 hadj.2.2.1.symm).1.2
          ((hl x (mem' hx')).trans (hl v (mem hvw)).symm)⟩
      exact not_three_corners (isSection hu hV hv) (on a ha).1 (on b hb).1 (on c hc).1 hab hac hbc
        (on a ha).2 (on b hb).2 (on c hc).2
  -- the edges that carry stress are edges of the smaller polytope, and `ω` is a stress there
  refine not_all hW (ω := ω) ⟨hω.symm, fun x y h => ?_, fun x hx => ?_⟩
    fun x hx => (Finset.mem_filter.1 hx).2
  · obtain ⟨-, -, h3, c, h4, h5⟩ := hω.off x y h
    exact ⟨mem h, mem' h, h3, c, h4, fun z hz => h5 z (sub hz)⟩
  · rw [← hω.balance x (sub hx)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
    have : ω x y = 0 := by_contra fun k => hy (mem' k)
    rw [this, zero_smul]

end Arche.Lessons.Rigidity.ConvexStress
