import Arche.Lessons.Polytopes.Walls

/-! Steps 2 and 4 of geo.polytopes.faces.proof, and the whole statement. -/

open Set Module
namespace Arche.Lessons.Polytopes.Faces
open Shared TwoDescriptions Walls

section Polytope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

lemma walls (h : IsPolytope P) :
    ∃ (m : ℕ) (a : Fin m → E →ₗ[ℝ] ℝ) (b : Fin m → ℝ), P = poly a b :=
  ((twoDescriptions P).1.mp h).2

/-- A subset of a polytope that is given by finitely many inequalities is a polytope. -/
lemma sub_polytope (h : IsPolytope P) {Q : Set E} (sub : Q ⊆ P) (hQ : IsPolyhedron Q) :
    IsPolytope Q :=
  (twoDescriptions Q).1.mpr ⟨((twoDescriptions P).1.mp h).1.subset sub, hQ⟩

lemma face_polytope (h : IsPolytope P) {F : Set E} (hF : IsFace P F) : IsPolytope F := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  refine sub_polytope h hF.subset ?_
  obtain ⟨x, -, eq⟩ := face_eq_wall hF
  rw [eq, wall_eq_poly]
  exact isPolyhedron_poly _ _

omit [FiniteDimensional ℝ E] in
/-- Step 2. If a mean of two points of `P` lies in the face, so do both points. -/
lemma face_vertices {F : Set E} (hF : IsFace P F) :
    F.extremePoints ℝ = P.extremePoints ℝ ∩ F := by
  obtain ⟨-, c, rfl⟩ := hF
  ext e
  constructor
  · rintro ⟨m, ex⟩
    refine ⟨⟨m.1, ?_⟩, m⟩
    rintro y hy z hz ⟨s, t, hs, ht, one, rfl⟩
    have top := m.2
    simp only [map_add, map_smul, smul_eq_mul] at top
    have hy' := top y hy
    have hz' := top z hz
    have e1 : c y = c z := by
      have ht' : t = 1 - s := by linarith
      subst ht'
      have h1 : 0 ≤ s * (c z - c y) - (c z - c y) * 1 + (c z - c y) := by nlinarith
      nlinarith
    have hm : s * c y + t * c z = c y := by rw [← e1, ← add_mul, one, one_mul]
    rw [hm] at top
    exact ex ⟨hy, top⟩ ⟨hz, e1 ▸ top⟩ ⟨s, t, hs, ht, one, rfl⟩
  · rintro ⟨⟨m, ex⟩, k⟩
    exact ⟨k, fun y hy z hz s => ex hy.1 hz.1 s⟩

/-- Step 2. A vertex is the only solution of its equations, so it is a face of dimension `0`. -/
lemma singleton_face (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) : IsFace P {v} := by
  obtain ⟨m, a, b, rfl⟩ := walls h
  have : {v} = wall a b (tight a b v) := by
    ext x
    constructor
    · rintro rfl
      exact mem_wall_tight hv.1
    · exact fun hx => vertex_unique hv hx.2
  rw [this]
  exact isFace_wall ⟨v, mem_wall_tight hv.1⟩

omit [FiniteDimensional ℝ E] in
lemma dim_singleton (v : E) : dim ({v} : Set E) = 0 := by simp [dim]

lemma dim_zero {F : Set E} (ne : F.Nonempty) (h : dim F = 0) : ∃ v, F = {v} := by
  obtain ⟨v, hv⟩ := ne
  refine ⟨v, Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr hv)⟩
  have := vsub_mem_vectorSpan ℝ hx hv
  rw [Submodule.finrank_eq_zero.mp h] at this
  exact sub_eq_zero.mp this

/-- The faces of dimension `0` are the vertices. -/
lemma face_dim_zero (h : IsPolytope P) (F : Set E) :
    IsFace P F ∧ dim F = 0 ↔ ∃ v ∈ P.extremePoints ℝ, F = {v} := by
  constructor
  · rintro ⟨hF, z⟩
    obtain ⟨v, rfl⟩ := dim_zero hF.1 z
    have : v ∈ ({v} : Set E).extremePoints ℝ := by simp
    rw [face_vertices hF] at this
    exact ⟨v, this.1, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨singleton_face h hv, dim_singleton v⟩

/-- A linear function takes its largest value at a vertex. -/
lemma vertex_ge (h : IsPolytope P) (c : E →ₗ[ℝ] ℝ) {y : E} (hy : y ∈ P) :
    ∃ w ∈ P.extremePoints ℝ, c y ≤ c w := by
  obtain ⟨fin, eq⟩ := (twoDescriptions P).2 h
  by_contra! low
  have : convexHull ℝ (P.extremePoints ℝ) ⊆ {x | c x < c y} :=
    convexHull_min low (convex_halfSpace_lt c.isLinear _)
  rw [← eq] at this
  exact lt_irrefl (c y) (this hy)

/-- A polytope of dimension at most `1` with two vertices is the segment between them. -/
lemma eq_segment (h : IsPolytope P) (one : dim P ≤ 1) {v w : E} (hv : v ∈ P.extremePoints ℝ)
    (hw : w ∈ P.extremePoints ℝ) (ne : v ≠ w) : P = segment ℝ v w := by
  have cv : Convex ℝ P := by
    obtain ⟨S, -, rfl⟩ := h
    exact convex_convexHull ℝ S
  refine Subset.antisymm ?_ (cv.segment_subset hv.1 hw.1)
  rw [((twoDescriptions P).2 h).2]
  refine convexHull_min (fun x hx => ?_) (convex_segment v w)
  let d : vectorSpan ℝ P := ⟨w - v, vsub_mem_vectorSpan ℝ hw.1 hv.1⟩
  have hd : d ≠ 0 := fun e => ne (sub_eq_zero.mp (congrArg Subtype.val e)).symm
  have rank : finrank ℝ (vectorSpan ℝ P) = 1 :=
    le_antisymm one (Nat.one_le_iff_ne_zero.mpr fun z => hd (by
      have := finrank_zero_iff.mp z
      exact Subsingleton.elim _ _))
  obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one rank hd
    ⟨x - v, vsub_mem_vectorSpan ℝ hx.1 hv.1⟩
  have hs : s • (w - v) = x - v := congrArg Subtype.val hs
  have xs : x = v + s • (w - v) := by rw [hs]; abel
  rcases lt_trichotomy s 0 with n | rfl | p
  · -- then `v` lies between `x` and `w`
    have := hv.2 hx.1 hw.1 ⟨1 / (1 - s), -s / (1 - s), div_pos one_pos (by linarith),
      div_pos (neg_pos.mpr n) (by linarith), by field_simp [show 1 - s ≠ 0 by linarith]; ring, by
        have q : 1 - s ≠ 0 := by linarith
        rw [xs]
        match_scalars <;> field_simp <;> ring⟩
    rw [this]
    exact left_mem_segment ℝ v w
  · rw [xs, zero_smul, add_zero]
    exact left_mem_segment ℝ v w
  · rcases le_or_gt s 1 with q | q
    · exact ⟨1 - s, s, by linarith, p.le, by ring, by rw [xs]; module⟩
    · -- then `w` lies between `v` and `x`
      have := hw.2 hv.1 hx.1 ⟨1 - 1 / s, 1 / s, by
        rw [sub_pos, div_lt_one p]; exact q, by positivity, by ring, by
          have q : s ≠ 0 := p.ne'
          rw [xs]
          match_scalars
          · field_simp
            ring
          · field_simp⟩
      exact (ne this).elim

/-- Step 4. From a vertex at which `c` is not largest an edge leads to a vertex with a larger
value. The proof is direct: the plane `u = u(v) - δ` cuts off `v`, and an edge goes through a
suitable vertex `q` of the section. No induction is needed. -/
lemma edge_up (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) (c : E →ₗ[ℝ] ℝ)
    (up : ∃ y ∈ P, c v < c y) :
    ∃ w ∈ P.extremePoints ℝ, c v < c w ∧ Adj P v w ∧ dim (segment ℝ v w) = 1 := by
  obtain ⟨-, u, hu⟩ := singleton_face h hv
  have lt (x) (hx : x ∈ P) (ne : x ≠ v) : u x < u v := by
    have hvt : v ∈ ({v} : Set E) := rfl
    rw [hu] at hvt
    refine lt_of_le_of_ne (hvt.2 x hx) fun e => ne ?_
    have : x ∈ ({v} : Set E) := by
      rw [hu]
      exact ⟨hx, fun y hy => (hvt.2 y hy).trans e.ge⟩
    exact this
  have fin := ((twoDescriptions P).2 h).1
  -- the number `δ`
  obtain ⟨δ, low, pos⟩ : ∃ δ : ℝ, (∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < u v - δ) ∧ 0 < δ := by
    have : ∀ᶠ δ in nhdsWithin (0:ℝ) (Ioi 0), ∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < u v - δ := by
      refine (Filter.eventually_all_finite fin).mpr fun w hw => ?_
      by_cases e : w = v
      · exact Filter.Eventually.of_forall fun _ n => (n e).elim
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (lt w hw.1 e))] with δ hδ _
        linarith [hδ.2]
    obtain ⟨δ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h1, h2⟩
  obtain ⟨m, a, b, eqP⟩ := walls h
  let r := u v - δ
  have hQ : poly (cutA a u) (cutB b r) = P ∩ {x | u x = r} := by rw [poly_cut, ← eqP]
  have pQ : IsPolytope (poly (cutA a u) (cutB b r)) :=
    sub_polytope h (hQ ▸ inter_subset_left) (isPolyhedron_poly _ _)
  -- a point of the section with a larger value of `c`, and then a vertex `q` of the section
  obtain ⟨y, hy, hcy⟩ := up
  obtain ⟨w, hw, hcw⟩ := vertex_ge h c hy
  have hcw := hcy.trans_le hcw
  have wv : w ≠ v := by rintro rfl; exact lt_irrefl _ hcw
  have below := low w hw wv
  have den : 0 < u v - u w := by linarith
  have cvx : Convex ℝ P := by rw [eqP]; exact convex_poly
  let s := δ / (u v - u w)
  have s0 : 0 < s := div_pos pos den
  have s1 : s < 1 := (div_lt_one den).mpr (by linarith)
  have zP : (1 - s) • v + s • w ∈ P := cvx hv.1 hw.1 (by linarith) s0.le (by ring)
  have zu : u ((1 - s) • v + s • w) = r := by
    simp only [map_add, map_smul, smul_eq_mul]
    have : s * (u v - u w) = δ := div_mul_cancel₀ δ den.ne'
    change _ = u v - δ
    linarith
  have zc : c v < c ((1 - s) • v + s • w) := by
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith
  obtain ⟨q, hq, hcq⟩ := vertex_ge pQ c (hQ ▸ ⟨zP, zu⟩ : (1 - s) • v + s • w ∈ _)
  have hcq := zc.trans_le hcq
  have qQ := hq.1
  rw [hQ] at qQ
  obtain ⟨qP, qr⟩ := qQ
  have qr : u q = u v - δ := qr
  -- the smallest face that contains `q`
  let F := wall a b (tight a b q)
  have qP' : q ∈ poly a b := eqP ▸ qP
  have hF : IsFace P F := by rw [eqP]; exact isFace_wall ⟨q, mem_wall_tight qP'⟩
  have qF : q ∈ F := mem_wall_tight qP'
  have pF := face_polytope h hF
  have rank : dim F ≤ 1 := by
    have zero := dirs_vertex hq
    rw [dirs_cut qr] at zero
    have inj : Function.Injective (u.domRestrict (dirs a (tight a b q))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have : (x : E) ∈ dirs a (tight a b q) ⊓ LinearMap.ker u := ⟨x.2, hx⟩
      rw [zero] at this
      exact Subtype.ext this
    rw [dim, span_wall qP']
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  -- its two ends
  obtain ⟨v', hv', ge⟩ := vertex_ge pF u qF
  obtain ⟨w', hw', le⟩ := vertex_ge pF (-u) qF
  have le : u w' ≤ u q := neg_le_neg_iff.mp le
  have hv1 := hv'
  have hw1 := hw'
  rw [face_vertices hF] at hv' hw'
  have ev : v' = v := by
    by_contra ne
    linarith [low v' hv'.1 ne]
  subst ev
  have ne : v' ≠ w' := by rintro rfl; linarith
  have eq := eq_segment pF rank hv1 hw1 ne
  refine ⟨w', hw'.1, ?_, ⟨ne, eq ▸ hF⟩, ?_⟩
  · -- the value of `c` increases along the edge
    rw [eq] at qF
    obtain ⟨s, t, hs, ht, one, rfl⟩ := qF
    simp only [map_add, map_smul, smul_eq_mul] at hcq
    by_contra! no
    have h1 := mul_le_mul_of_nonneg_left no ht
    have h2 : c v' = s * c v' + t * c v' := by rw [← add_mul, one, one_mul]
    linarith
  · rw [← eq]
    refine le_antisymm rank (Nat.one_le_iff_ne_zero.mpr fun z => ne ?_)
    obtain ⟨x, hx⟩ := dim_zero hF.1 z
    have h1 := hv1.1
    have h2 := hw1.1
    rw [hx] at h1 h2
    exact h1.trans h2.symm

/-- geo.polytopes.faces.proof. The parts (a), (b), (c), (d) in this order. -/
theorem faces (hP : IsPolytope P) {ι : Type} [Finite ι] (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (eq : P = poly a b) :
    ((∀ F, IsFace P F ↔ F.Nonempty ∧ ∃ I : Set ι, F = {x | x ∈ P ∧ ∀ i ∈ I, a i x = b i}) ∧
      {F | IsFace P F}.Finite ∧
      (∀ F G, IsFace P F → IsFace P G → (F ∩ G).Nonempty → IsFace P (F ∩ G)) ∧
      (∀ F G, IsFace P F → IsFace F G → IsFace P G)) ∧
    ((∀ F, IsFace P F → IsPolytope F ∧ F.extremePoints ℝ = P.extremePoints ℝ ∩ F) ∧
      ∀ F, IsFace P F ∧ dim F = 0 ↔ ∃ v ∈ P.extremePoints ℝ, F = {v}) ∧
    (∀ x ∈ P, ∃! F, IsFace P F ∧ x ∈ innerPart P F) ∧
    (∀ v ∈ P.extremePoints ℝ, ∀ c : E →ₗ[ℝ] ℝ, (∃ y ∈ P, c v < c y) →
      ∃ w ∈ P.extremePoints ℝ, c v < c w ∧ v ≠ w ∧
        IsFace P (segment ℝ v w) ∧ dim (segment ℝ v w) = 1) := by
  have h := hP
  subst eq
  have char (F) : IsFace (poly a b) F ↔ F.Nonempty ∧ ∃ I : Set ι, F = wall a b I := by
    constructor
    · intro hF
      obtain ⟨x, -, e⟩ := face_eq_wall hF
      exact ⟨hF.1, _, e⟩
    · rintro ⟨ne, I, rfl⟩
      exact isFace_wall ne
  refine ⟨⟨char, ?_, ?_, fun F G => face_trans⟩,
    ⟨fun F hF => ⟨face_polytope h hF, face_vertices hF⟩, face_dim_zero h⟩, fun x hx => ?_, ?_⟩
  · refine (finite_range (wall a b)).subset fun F hF => ?_
    obtain ⟨-, I, e⟩ := (char F).mp hF
    exact ⟨I, e.symm⟩
  · intro F G hF hG ne
    obtain ⟨-, I, rfl⟩ := (char F).mp hF
    obtain ⟨-, J, rfl⟩ := (char G).mp hG
    refine (char _).mpr ⟨ne, I ∪ J, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, fun i hi => hi.elim (h1.2 i) (h2.2 i)⟩
    · exact fun k => ⟨⟨k.1, fun i hi => k.2 i (.inl hi)⟩, ⟨k.1, fun i hi => k.2 i (.inr hi)⟩⟩
  · have hF := isFace_wall ⟨x, mem_wall_tight hx⟩
    exact ⟨_, ⟨hF, (mem_innerPart_iff hF hx).mpr rfl⟩,
      fun G hG => (mem_innerPart_iff hG.1 hx).mp hG.2⟩
  · intro v hv c up
    obtain ⟨w, hw, lt, adj, one⟩ := edge_up h hv c up
    exact ⟨w, hw, lt, adj.1, adj.2, one⟩

end Polytope

end Arche.Lessons.Polytopes.Faces
