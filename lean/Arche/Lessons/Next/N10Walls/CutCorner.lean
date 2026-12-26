import Arche.Lessons.Next.N10Walls.SharedB
import Arche.Lessons.Next.N10Walls.Facets

/-! Step 2 of geo.walls.three-counts.proof: a corner is cut off.

A linear function `c` has values `≥ c v + 1` at all vertices other than `v`; so `ℓ = c - c v` is the
affine function of the text, and `s = c v + 1/2` is the value at the cut. For a face `G` of `P` the
two sets of the text are `up c s G = {x ∈ G | s ≤ c x}` and `mid c s G = {x ∈ G | c x = s}`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.CutCorner
open Polytopes Polytopes.Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 Football
open SharedA SharedB Back Facets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- The part of `G` that is not cut off. -/
def up (c : E →ₗ[ℝ] ℝ) (s : ℝ) (G : Set E) : Set E := G ∩ {x | s ≤ c x}

/-- The part of `G` in the plane of the cut. -/
def mid (c : E →ₗ[ℝ] ℝ) (s : ℝ) (G : Set E) : Set E := G ∩ {x | c x = s}

/-- The function `c` is larger by at least `1` at all other vertices. -/
def Low (P : Set E) (v : E) (c : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ w ∈ P.extremePoints ℝ, w ≠ v → c v + 1 ≤ c w

/-- Such a function exists, because `{v}` is a face. -/
lemma exists_low (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) : ∃ c, Low P v c := by
  obtain ⟨-, u, hu⟩ := singleton_face h hv
  have hvt : v ∈ ({v} : Set E) := rfl
  rw [hu] at hvt
  have lt (x) (hx : x ∈ P) (ne : x ≠ v) : u x < u v := by
    refine lt_of_le_of_ne (hvt.2 x hx) fun e => ne ?_
    have : x ∈ ({v} : Set E) := by
      rw [hu]
      exact ⟨hx, fun y hy => (hvt.2 y hy).trans e.ge⟩
    exact this
  obtain ⟨δ, low, pos⟩ : ∃ δ : ℝ, (∀ w ∈ P.extremePoints ℝ, w ≠ v → δ ≤ u v - u w) ∧ 0 < δ := by
    have : ∀ᶠ δ in nhdsWithin (0:ℝ) (Ioi 0), ∀ w ∈ P.extremePoints ℝ, w ≠ v → δ ≤ u v - u w := by
      refine (Filter.eventually_all_finite (finite_vert h)).mpr fun w hw => ?_
      by_cases e : w = v
      · exact Filter.Eventually.of_forall fun _ n => (n e).elim
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (lt w hw.1 e))] with δ hδ _ using hδ.2.le
    obtain ⟨δ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h1, h2⟩
  refine ⟨-(δ⁻¹ • u), fun w hw ne => ?_⟩
  have := mul_le_mul_of_nonneg_left (low w hw ne) (inv_pos.mpr pos).le
  rw [inv_mul_cancel₀ pos.ne'] at this
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

section Cut
variable {v : E} {c : E →ₗ[ℝ] ℝ} (h : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (low : Low P v c)
include h low

lemma ge (x : E) (hx : x ∈ P) : c v ≤ c x := by
  obtain ⟨w, hw, le⟩ := vertex_ge h (-c) hx
  have le : c w ≤ c x := neg_le_neg_iff.mp le
  by_cases e : w = v
  · exact e ▸ le
  · linarith [low w hw e]

/-- A face other than `{v}` has a vertex other than `v`. -/
lemma other {G : Set E} (hG : IsFace P G) (ne : G ≠ {v}) :
    ∃ w ∈ G, c v + 1 ≤ c w ∧ ∀ y ∈ G, c y ≤ c w := by
  have pG := face_polytope h hG
  obtain ⟨w, hw, top⟩ := highest pG hG.1 c
  obtain ⟨w', hw', n⟩ : ∃ w' ∈ G.extremePoints ℝ, w' ≠ v := by
    by_contra! all
    refine ne ?_
    obtain rfl := all w hw
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hw.1)
    rw [((twoDescriptions G).2 pG).2]
    exact convexHull_min (fun x hx => all x hx) (convex_singleton w)
  have k := hw'
  rw [face_vertices hG] at k
  exact ⟨w, hw.1, (low w' k.1 n).trans (top w' hw'.1), top⟩

/-- The face `G` has a point of its inner part above the cut, if `G` is not `{v}`. -/
lemma inner_up {G : Set E} (hG : IsFace P G) (ne : G ≠ {v}) :
    ∃ x ∈ innerPart P G, c v + 1 / 2 < c x := by
  obtain ⟨w, hw, le, -⟩ := other h low hG ne
  obtain ⟨z, hz⟩ := inner_nonempty h hG
  refine ⟨_, inner_mix h hG hz hw (t := 1 / 4) (by norm_num) (by norm_num), ?_⟩
  rw [map_add, map_smul, map_sub, smul_eq_mul]
  linarith [ge h low z (hG.subset hz.1)]

/-- The plane of the cut meets the inner part of `G` exactly if `G` contains `v` and is not `{v}`. -/
lemma inner_mid {G : Set E} (hG : IsFace P G) :
    (∃ x ∈ innerPart P G, c x = c v + 1 / 2) ↔ v ∈ G ∧ G ≠ {v} := by
  constructor
  · rintro ⟨x, hx, val⟩
    constructor
    · by_contra no
      have pG := face_polytope h hG
      obtain ⟨w, hw, le⟩ := vertex_ge pG (-c) hx.1
      have le : c w ≤ c x := neg_le_neg_iff.mp le
      rw [face_vertices hG] at hw
      linarith [low w hw.1 fun e => no (e ▸ hw.2)]
    · rintro rfl
      rw [show x = v from hx.1] at val
      linarith
  · rintro ⟨vG, ne⟩
    obtain ⟨w, hw, le, top⟩ := other h low hG ne
    exact (hit_iff h hG vG hw (fun y hy => ge h low y (hG.subset hy)) top (by linarith) _).mpr
      ⟨by linarith, by linarith⟩

/-- A face of the cut polytope is one of the two sets for a face `G` of `P`, and the dimensions. -/
lemma cut_faces : IsPolytope (up c (c v + 1 / 2) P) ∧
    (∀ G, IsFace P G → G ≠ {v} → IsFace (up c (c v + 1 / 2) P) (up c (c v + 1 / 2) G) ∧
      dim (up c (c v + 1 / 2) G) = dim G) ∧
    (∀ G, IsFace P G → v ∈ G → G ≠ {v} → IsFace (up c (c v + 1 / 2) P) (mid c (c v + 1 / 2) G) ∧
      dim (mid c (c v + 1 / 2) G) + 1 = dim G) ∧
    ∀ F, IsFace (up c (c v + 1 / 2) P) F →
      (∃ G, IsFace P G ∧ G ≠ {v} ∧ F = up c (c v + 1 / 2) G) ∨
      ∃ G, IsFace P G ∧ v ∈ G ∧ G ≠ {v} ∧ F = mid c (c v + 1 / 2) G := by
  have inner_up' {G : Set E} := inner_up h low (G := G)
  have inner_mid' {G : Set E} := inner_mid h low (G := G)
  have other' {G : Set E} := other h low (G := G)
  have h' := h
  have vs : c v < c v + 1 / 2 := by linarith
  generalize c v + 1 / 2 = s at *
  obtain ⟨m, a, b, rfl⟩ := Faces.walls h
  let a' : Fin m ⊕ Unit → E →ₗ[ℝ] ℝ := Sum.elim a fun _ => -c
  let b' : Fin m ⊕ Unit → ℝ := Sum.elim b fun _ => -s
  have eq : up c s (poly a b) = poly a' b' := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩ (i | i)
      · exact h1 i
      · exact neg_le_neg (h2 : s ≤ c x)
    · exact fun k => ⟨fun i => k (.inl i), neg_le_neg_iff.mp (k (.inr ()))⟩
  -- the smallest faces of the cut polytope
  have w1 {x : E} (hx : x ∈ poly a b) (lt : s < c x) :
      x ∈ poly a' b' ∧ wall a' b' (tight a' b' x) = up c s (wall a b (tight a b x)) ∧
        dim (wall a' b' (tight a' b' x)) = dim (wall a b (tight a b x)) := by
    have hx' : x ∈ poly a' b' := eq ▸ ⟨hx, lt.le⟩
    refine ⟨hx', ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨h1, h2⟩
        rw [← eq] at h1
        exact ⟨⟨h1.1, fun i hi => h2 (.inl i) hi⟩, h1.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨eq ▸ ⟨h1, h3⟩, ?_⟩
        rintro (i | i) hi
        · exact h2 i hi
        · have hi : -c x = -s := hi
          linarith
    · have same : dirs a' (tight a' b' x) = dirs a (tight a b x) := by
        ext w
        constructor
        · exact fun k i hi => k (.inl i) hi
        · rintro k (i | i) hi
          · exact k i hi
          · have hi : -c x = -s := hi
            linarith
      rw [dim, dim, span_wall hx', span_wall hx, same]
  have w2 {x : E} (hx : x ∈ poly a b) (e : c x = s) :
      x ∈ poly a' b' ∧ wall a' b' (tight a' b' x) = mid c s (wall a b (tight a b x)) := by
    have hx' : x ∈ poly a' b' := eq ▸ ⟨hx, e.ge⟩
    refine ⟨hx', ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      rw [← eq] at h1
      exact ⟨⟨h1.1, fun i hi => h2 (.inl i) hi⟩,
        neg_injective (h2 (.inr ()) (congrArg Neg.neg e) : -c y = -s)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h3 : c y = s := h3
      refine ⟨eq ▸ ⟨h1, h3.ge⟩, ?_⟩
      rintro (i | i) hi
      · exact h2 i hi
      · exact congrArg Neg.neg h3
  have inn {G : Set E} (hG : IsFace (poly a b) G) {x} (hx : x ∈ innerPart (poly a b) G) :
      x ∈ poly a b ∧ G = wall a b (tight a b x) :=
    ⟨hG.subset hx.1, (mem_innerPart_iff hG (hG.subset hx.1)).mp hx⟩
  rw [eq]
  refine ⟨sub_polytope h' (eq ▸ inter_subset_left) (isPolyhedron_poly _ _), fun G hG ne => ?_,
    fun G hG vG ne => ?_, fun F hF => ?_⟩
  · obtain ⟨x, hx, lt⟩ := inner_up' hG ne
    obtain ⟨xP, e⟩ := inn hG hx
    obtain ⟨k1, k2, k3⟩ := w1 xP lt
    rw [e, ← k2]
    exact ⟨wall_face k1, k3⟩
  · have hit := (inner_mid' hG).mpr ⟨vG, ne⟩
    obtain ⟨w, hw, le, -⟩ := other' hG ne
    refine ⟨?_, section_dim h' hG hit ⟨w, hw, v, vG, by linarith⟩⟩
    obtain ⟨x, hx, val⟩ := hit
    obtain ⟨xP, e⟩ := inn hG hx
    obtain ⟨k1, k2⟩ := w2 xP val
    rw [e, ← k2]
    exact wall_face k1
  · obtain ⟨x, hx, e⟩ := face_eq hF
    have hx := hF.subset hx
    have k := hx
    rw [← eq] at k
    obtain ⟨xP, le⟩ := k
    have hG := wall_face xP
    have xG : x ∈ innerPart (poly a b) (wall a b (tight a b x)) :=
      (mem_innerPart_iff hG xP).mpr rfl
    rcases (show s ≤ c x from le).eq_or_lt with val | lt
    · obtain ⟨vG, ne⟩ := (inner_mid' hG).mp ⟨x, xG, val.symm⟩
      exact .inr ⟨_, hG, vG, ne, e.trans (w2 xP val.symm).2⟩
    · refine .inl ⟨_, hG, fun n => ?_, e.trans (w1 xP lt).2.1⟩
      have m := mem_wall_tight xP
      rw [n] at m
      rw [show x = v from m] at lt
      exact lt.not_gt vs

end Cut

/-- Two facets of a polytope of dimension `3` have at most one edge in common. So at a vertex that
lies in exactly three facets there are at most three edges, and by geo.walls.facets exactly three. -/
lemma three_edges (h : IsPolytope P) (full : dim P = finrank ℝ E) (three : dim P = 3) {p : E}
    (hp : p ∈ P.extremePoints ℝ) (card : (facetsAt P p).ncard = 3) : (edgesAt P p).ncard = 3 := by
  classical
  have fin : (facetsAt P p).Finite := (finite_faces h).subset fun _ t => t.1.1
  refine le_antisymm ?_ (three ▸ edges_ge h hp)
  -- the two facets that contain an edge
  let f : Set E → Set (Set E) := fun K => {G | IsFacet P G ∧ K ⊆ G}
  have sub {K} (hK : K ∈ edgesAt P p) : f K ⊆ facetsAt P p := fun G hG => ⟨hG.1, hG.2 hK.2.2⟩
  have two {K} (hK : K ∈ edgesAt P p) : (f K).ncard = 2 :=
    ridge_two h full hK.1 (by have := hK.2.1; omega)
  let g : Set E → Finset (Set E) := fun K => fin.toFinset.filter fun G => K ⊆ G
  have hg {K} (hK : K ∈ edgesAt P p) : (g K : Set (Set E)) = f K := by
    ext G
    simp only [g, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨sub hK t, t.2⟩⟩
  have maps (K) (hK : K ∈ edgesAt P p) :
      g K ∈ ((fin.toFinset.powersetCard 2 : Finset (Finset (Set E))) : Set (Finset (Set E))) := by
    rw [Finset.mem_coe, Finset.mem_powersetCard, ← ncard_coe_finset, hg hK, two hK]
    exact ⟨Finset.filter_subset _ _, rfl⟩
  have inj : InjOn g (edgesAt P p) := by
    intro K hK K' hK' e
    have e : f K = f K' := by rw [← hg hK, ← hg hK', e]
    obtain ⟨G, G', ne, pair⟩ := ncard_eq_two.mp (two hK)
    have m : G ∈ f K := pair ▸ mem_insert _ _
    have m' : G' ∈ f K := pair ▸ mem_insert_of_mem _ rfl
    obtain ⟨n, a, b, eq⟩ := Faces.walls h
    have hF : IsFace P (G ∩ G') := (faces h a b eq).1.2.2.1 G G' m.1.1 m'.1.1
      ⟨p, m.2 hK.2.2, m'.2 hK.2.2⟩
    have d1 := m.1.2
    have d2 := m'.1.2
    have small : dim (G ∩ G') ≤ 1 := by
      by_contra! big
      have le1 := dim_mono (inter_subset_left : G ∩ G' ⊆ G)
      refine ne ((eq_of_dim h hF m.1.1 inter_subset_left (by omega)).symm.trans
        (eq_of_dim h hF m'.1.1 inter_subset_right (by omega)))
    have only {L} (hL : L ∈ edgesAt P p) (s : L ⊆ G ∩ G') : L = G ∩ G' :=
      eq_of_dim h hL.1 hF s (by have := hL.2.1; have := dim_mono s; omega)
    rw [only hK (subset_inter m.2 m'.2),
      only hK' (subset_inter (e.subset m).2 (e.subset m').2)]
  have := ncard_le_ncard_of_injOn g maps inj (Finset.finite_toSet _)
  rwa [ncard_coe_finset, Finset.card_powersetCard, ← ncard_eq_toFinset_card _ fin, card] at this

/-- Step 2. From a polytope of dimension `3` with a vertex on exactly three edges one gets one with
two more vertices and one more facet, which again has such a vertex. -/
theorem cut_corner (h : IsPolytope P) (full : dim P = finrank ℝ E) (three : dim P = 3) {v : E}
    (hv : v ∈ P.extremePoints ℝ) (deg : (edgesAt P v).ncard = 3) :
    ∃ Q : Set E, IsPolytope Q ∧ dim Q = 3 ∧ faceNumber Q 0 = faceNumber P 0 + 2 ∧
      faceNumber Q 2 = faceNumber P 2 + 1 ∧ ∃ p ∈ Q.extremePoints ℝ, (edgesAt Q p).ncard = 3 := by
  obtain ⟨c, low⟩ := exists_low h hv
  obtain ⟨pQ, hup, hmid, all⟩ := cut_faces h low
  have iup {G : Set E} := inner_up h low (G := G)
  have imid {G : Set E} := inner_mid h low (G := G)
  generalize c v + 1 / 2 = s at *
  have large {F : Set E} {k : ℕ} (d : dim F = k + 1) : F ≠ {v} := fun e => by
    rw [e, dim_singleton] at d
    omega
  have self : IsFace P P := isFace_self ⟨v, hv.1⟩
  -- the faces of `Q` with a given dimension
  have level (k : ℕ) : {F | IsFace (up c s P) F ∧ dim F = k} =
      up c s '' {G | (IsFace P G ∧ dim G = k) ∧ G ≠ {v}} ∪
        mid c s '' {G | (IsFace P G ∧ dim G = k + 1) ∧ v ∈ G} := by
    ext F
    constructor
    · rintro ⟨hF, d⟩
      rcases all F hF with ⟨G, hG, ne, rfl⟩ | ⟨G, hG, vG, ne, rfl⟩
      · exact .inl ⟨G, ⟨⟨hG, (hup G hG ne).2.symm.trans d⟩, ne⟩, rfl⟩
      · exact .inr ⟨G, ⟨⟨hG, by have := (hmid G hG vG ne).2; omega⟩, vG⟩, rfl⟩
    · rintro (⟨G, ⟨⟨hG, d⟩, ne⟩, rfl⟩ | ⟨G, ⟨⟨hG, d⟩, vG⟩, rfl⟩)
      · exact ⟨(hup G hG ne).1, (hup G hG ne).2.trans d⟩
      · have := hmid G hG vG (large d)
        exact ⟨this.1, by omega⟩
  -- different faces of `P` give different faces of `Q`
  have sub_up {G G' : Set E} (hG : IsFace P G) (ne : G ≠ {v}) (hG' : IsFace P G')
      (e : up c s G ⊆ up c s G') : G ⊆ G' := by
    obtain ⟨x, hx, lt⟩ := iup hG ne
    exact sub_of_inner h hG hG' hx (e ⟨hx.1, lt.le⟩).1
  have sub_mid {G G' : Set E} (hG : IsFace P G) (vG : v ∈ G) (ne : G ≠ {v}) (hG' : IsFace P G')
      (e : mid c s G ⊆ mid c s G') : G ⊆ G' := by
    obtain ⟨x, hx, val⟩ := (imid hG).mpr ⟨vG, ne⟩
    exact sub_of_inner h hG hG' hx (e ⟨hx.1, val⟩).1
  have inj1 (A : Set (Set E)) (hA : ∀ G ∈ A, IsFace P G ∧ G ≠ {v}) : InjOn (up c s) A :=
    fun G hG G' hG' e => Subset.antisymm (sub_up (hA G hG).1 (hA G hG).2 (hA G' hG').1 e.subset)
      (sub_up (hA G' hG').1 (hA G' hG').2 (hA G hG).1 e.symm.subset)
  have inj2 (A : Set (Set E)) (hA : ∀ G ∈ A, IsFace P G ∧ v ∈ G ∧ G ≠ {v}) : InjOn (mid c s) A :=
    fun G hG G' hG' e => Subset.antisymm
      (sub_mid (hA G hG).1 (hA G hG).2.1 (hA G hG).2.2 (hA G' hG').1 e.subset)
      (sub_mid (hA G' hG').1 (hA G' hG').2.1 (hA G' hG').2.2 (hA G hG).1 e.symm.subset)
  have apart {G G' : Set E} (hG : IsFace P G) (ne : G ≠ {v}) : up c s G ≠ mid c s G' := by
    intro e
    obtain ⟨x, hx, lt⟩ := iup hG ne
    exact lt.ne' (e.subset ⟨hx.1, lt.le⟩).2
  have finP : {G | IsFace P G}.Finite := finite_faces h
  have count (A B : Set (Set E)) (hA : ∀ G ∈ A, IsFace P G ∧ G ≠ {v})
      (hB : ∀ G ∈ B, IsFace P G ∧ v ∈ G ∧ G ≠ {v}) :
      (up c s '' A ∪ mid c s '' B).ncard = A.ncard + B.ncard := by
    rw [ncard_union_eq ?_ ((finP.subset fun G hG => (hA G hG).1).image _)
      ((finP.subset fun G hG => (hB G hG).1).image _), (inj1 A hA).ncard_image,
      (inj2 B hB).ncard_image]
    rw [Set.disjoint_left]
    rintro _ ⟨G, hG, rfl⟩ ⟨G', hG', e⟩
    exact apart (hA G hG).1 (hA G hG).2 e.symm
  have number (k : ℕ) : faceNumber (up c s P) k =
      {G | (IsFace P G ∧ dim G = k) ∧ G ≠ {v}}.ncard +
        {G | (IsFace P G ∧ dim G = k + 1) ∧ v ∈ G}.ncard := by
    rw [faceNumber, level k]
    exact count _ _ (fun G hG => ⟨hG.1.1, hG.2⟩) fun G hG => ⟨hG.1.1, hG.2, large hG.1.2⟩
  have onlyP {G : Set E} (hG : IsFace P G) (d : dim G = 3) : G = P :=
    eq_of_dim h hG self hG.subset (d.trans three.symm)
  have big : P ≠ {v} := large three
  have dQ : dim (up c s P) = 3 := (hup P self big).2.trans three
  have topP : {G | (IsFace P G ∧ dim G = 2 + 1) ∧ v ∈ G} = {P} := by
    ext G
    exact ⟨fun t => onlyP t.1.1 t.1.2, fun t => by rw [mem_singleton_iff.mp t]; exact ⟨⟨self, three⟩, hv.1⟩⟩
  refine ⟨up c s P, pQ, dQ, ?_, ?_, ?_⟩
  · rw [number, show {G | (IsFace P G ∧ dim G = 0 + 1) ∧ v ∈ G} = edgesAt P v from
      Set.ext fun G => and_assoc, deg]
    have : {G | (IsFace P G ∧ dim G = 0) ∧ G ≠ {v}} = {G | IsFace P G ∧ dim G = 0} \ {{v}} := rfl
    rw [this, faceNumber]
    have := ncard_sdiff_singleton_add_one (a := ({v} : Set E)) (s := {G | IsFace P G ∧ dim G = 0})
      ⟨singleton_face h hv, dim_singleton v⟩ (finite_level h 0)
    omega
  · rw [number, topP, ncard_singleton, faceNumber]
    congr 2
    ext G
    exact ⟨fun t => t.1, fun t => ⟨t, large t.2⟩⟩
  · -- the new vertex on an edge `e` at `v`
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (by omega : (edgesAt P v).ncard ≠ 0)
    have ne := large (k := 0) he.2.1
    obtain ⟨k1, k2⟩ := hmid e he.1 he.2.2 ne
    obtain ⟨p, hp, ep⟩ := (face_dim_zero pQ _).mp ⟨k1, by have := he.2.1; omega⟩
    have me : p ∈ mid c s e := ep ▸ rfl
    have inner : p ∈ innerPart P e := by
      obtain ⟨x, hx, val⟩ := (imid he.1).mpr ⟨he.2.2, ne⟩
      have : x ∈ mid c s e := ⟨hx.1, val⟩
      rw [ep] at this
      exact mem_singleton_iff.mp this ▸ hx
    refine ⟨p, hp, three_edges pQ (dQ.trans (three.symm.trans full)) dQ hp ?_⟩
    -- it lies in `S` and in the two facets that contain `e`
    have eq : facetsAt (up c s P) p =
        up c s '' {G | IsFacet P G ∧ e ⊆ G} ∪ mid c s '' {P} := by
      ext F
      constructor
      · rintro ⟨⟨hF, d⟩, m⟩
        have : F ∈ {F | IsFace (up c s P) F ∧ dim F = 2} := ⟨hF, by omega⟩
        rw [level 2, topP] at this
        rcases this with ⟨G, ⟨⟨hG, d⟩, n⟩, rfl⟩ | t
        · exact .inl ⟨G, ⟨⟨hG, by omega⟩, sub_of_inner h he.1 hG inner m.1⟩, rfl⟩
        · exact .inr t
      · rintro (⟨G, ⟨⟨hG, d⟩, sub⟩, rfl⟩ | ⟨G, hG, rfl⟩)
        · have := hup G hG (large (k := 1) (by omega))
          exact ⟨⟨this.1, by omega⟩, sub me.1, me.2.ge⟩
        · rw [mem_singleton_iff.mp hG]
          have := hmid P self hv.1 big
          exact ⟨⟨this.1, by omega⟩, he.1.subset me.1, me.2⟩
    have two := ridge_two h full he.1 (by have := he.2.1; omega)
    have sum := count {G | IsFacet P G ∧ e ⊆ G} {P}
      (fun G hG => ⟨hG.1.1, large (k := 1) (by have := hG.1.2; omega)⟩)
      (fun G hG => by rw [mem_singleton_iff.mp hG]; exact ⟨self, hv.1, big⟩)
    rw [eq, sum, two, ncard_singleton]

end Arche.Lessons.Next.N10Walls.CutCorner
