import Arche.Lessons.Polytopes.EulerSweep
import Arche.Lessons.Polytopes.Shared2

/-! Polytopes of dimension 3 with pentagons and hexagons and three edges at each vertex. That each
edge lies on two faces, and that a vertex with three edges lies on three faces, is proved with a
plane that cuts off one vertex. -/

open Set Module
namespace Arche.Lessons.Polytopes.Football
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 EulerSweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- A plane `u = r` that separates the vertex `v` from the other vertices. It meets the inner part
of exactly those faces that contain `v` and a further point. -/
lemma cut (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    ∃ (u : E →ₗ[ℝ] ℝ) (r : ℝ), ∀ F, IsFace P F →
      ((∃ x ∈ innerPart P F, u x = r) ↔ v ∈ F ∧ F ≠ {v}) ∧
      (v ∈ F → F ≠ {v} → ∃ y ∈ F, ∃ z ∈ F, u y ≠ u z) := by
  obtain ⟨-, u, hu⟩ := singleton_face h hv
  have top : ∀ y ∈ P, u y ≤ u v := by
    have : v ∈ ({v} : Set E) := rfl
    rw [hu] at this
    exact this.2
  have lt (x) (hx : x ∈ P) (ne : x ≠ v) : u x < u v := by
    refine lt_of_le_of_ne (top x hx) fun e => ne ?_
    have : x ∈ ({v} : Set E) := by
      rw [hu]
      exact ⟨hx, fun y hy => (top y hy).trans e.ge⟩
    exact this
  obtain ⟨r, low, rv⟩ : ∃ r : ℝ, (∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < r) ∧ r < u v := by
    have : ∀ᶠ r in nhdsWithin (u v) (Iio (u v)), ∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < r := by
      refine (Filter.eventually_all_finite ((twoDescriptions P).2 h).1).mpr fun w hw => ?_
      by_cases e : w = v
      · exact Filter.Eventually.of_forall fun _ n => (n e).elim
      · filter_upwards [Ioo_mem_nhdsLT (lt w hw.1 e)] with r hr _ using hr.1
    obtain ⟨r, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, h1, h2⟩
  refine ⟨u, r, fun F hF => ?_⟩
  have pF := face_polytope h hF
  have further (vF : v ∈ F) (ne : F ≠ {v}) : ∃ l ∈ F, (∀ y ∈ F, u l ≤ u y) ∧ u l < r := by
    obtain ⟨l, hl, min⟩ := highest pF hF.1 (-u)
    have min (y) (hy : y ∈ F) : u l ≤ u y := neg_le_neg_iff.mp (min y hy)
    have hl' := hl
    rw [face_vertices hF] at hl'
    refine ⟨l, hl.1, min, low l hl'.1 fun e => ne ?_⟩
    subst e
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr vF)
    by_contra n
    exact (lt y (hF.subset hy) n).not_ge (min y hy)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx, xr⟩
    constructor
    · by_contra no
      have : F ⊆ {x | u x < r} := by
        rw [((twoDescriptions F).2 pF).2]
        refine convexHull_min (fun w hw => ?_) (convex_halfSpace_lt u.isLinear r)
        rw [face_vertices hF] at hw
        exact low w hw.1 fun e => no (e ▸ hw.2)
      exact (this hx.1).ne xr
    · rintro rfl
      have e : x = v := hx.1
      rw [e] at xr
      exact rv.ne' xr
  · rintro ⟨vF, ne⟩
    obtain ⟨l, hl, min, lr⟩ := further vF ne
    exact (hit_iff h hF hl vF min (fun y hy => top y (hF.subset hy)) (lr.trans rv) r).mpr ⟨lr, rv⟩
  · intro vF ne
    obtain ⟨l, hl, -, lr⟩ := further vF ne
    exact ⟨l, hl, v, vF, (lr.trans rv).ne⟩

/-- The section near a vertex `v`. Its faces are the sections of the faces of `P` that contain `v`
and are not `{v}`. The dimension goes down by one, and inclusions are kept in both directions. -/
lemma figure (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) (pos : 0 < dim P) :
    ∃ H : Set E, IsPolytope (P ∩ H) ∧ (P ∩ H).Nonempty ∧ dim (P ∩ H) + 1 = dim P ∧
      (∀ F, IsFace P F → v ∈ F → F ≠ {v} → IsFace (P ∩ H) (F ∩ H) ∧ dim (F ∩ H) + 1 = dim F) ∧
      (∀ G, IsFace (P ∩ H) G → ∃ F, IsFace P F ∧ v ∈ F ∧ F ≠ {v} ∧ G = F ∩ H) ∧
      ∀ F K, IsFace P F → v ∈ F → F ≠ {v} → IsFace P K → F ∩ H ⊆ K → F ⊆ K := by
  classical
  obtain ⟨u, r, key⟩ := cut h hv
  have self := isFace_self ⟨v, hv.1⟩
  have big : P ≠ {v} := fun e => by
    rw [e, dim_singleton] at pos
    exact lt_irrefl 0 pos
  have a (F) (hF : IsFace P F) (vF : v ∈ F) (ne : F ≠ {v}) :
      IsFace (P ∩ {x | u x = r}) (F ∩ {x | u x = r}) ∧ dim (F ∩ {x | u x = r}) + 1 = dim F :=
    have hit := (key F hF).1.mpr ⟨vF, ne⟩
    ⟨(section_face h hF hit).1, section_dim h hF hit ((key F hF).2 vF ne)⟩
  obtain ⟨sP, dP⟩ := a P self hv.1 big
  have pQ := section_polytope h u r
  refine ⟨{x | u x = r}, pQ, sP.1, dP, a, fun G hG => ?_, fun F K hF vF ne hK sub => ?_⟩
  · have := section_sum h u r fun G' => if G' = G then 1 else 0
    rw [Finset.sum_ite_eq' , ite_eq_left ((mem_faceSet pQ).mpr hG)] at this
    obtain ⟨F, hF, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.symm.trans_ne one_ne_zero)
    obtain ⟨hF, hit⟩ := Finset.mem_filter.mp hF
    have hF := (mem_faceSet h).mp hF
    obtain ⟨vF, ne⟩ := (key F hF).1.mp hit
    refine ⟨F, hF, vF, ne, ?_⟩
    by_contra e
    exact n (ite_eq_right fun e' => e e'.symm)
  · obtain ⟨x, hx, xr⟩ := (key F hF).1.mpr ⟨vF, ne⟩
    exact sub_of_inner h hF hK hx (sub ⟨hx.1, xr⟩)

/-- The faces of `P` through `K` are counted in the section. -/
lemma count (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) (pos : 0 < dim P) :
    ∃ Q : Set E, IsPolytope Q ∧ Q.Nonempty ∧ dim Q + 1 = dim P ∧
      (∀ k, {F | IsFace P F ∧ dim F = k + 1 ∧ v ∈ F}.ncard = faceNumber Q k) ∧
      ∀ K, IsFace P K → dim K = 1 → v ∈ K → ∃ x ∈ Q.extremePoints ℝ, ∀ k,
        {F | IsFace P F ∧ dim F = k + 1 ∧ K ⊆ F}.ncard =
          {G | IsFace Q G ∧ dim G = k ∧ x ∈ G}.ncard := by
  obtain ⟨H, pQ, ne, dQ, a, b, c⟩ := figure h hv pos
  have large {F : Set E} {k : ℕ} (d : dim F = k + 1) : F ≠ {v} := fun e => by
    rw [e, dim_singleton] at d
    omega
  -- a set of faces through `v` and its image
  have move (k : ℕ) (T : Set E → Prop) (T' : Set E → Prop)
      (hT : ∀ F, IsFace P F → v ∈ F → F ≠ {v} → (T F ↔ T' (F ∩ H))) :
      {F | IsFace P F ∧ dim F = k + 1 ∧ v ∈ F ∧ T F}.ncard =
        {G | IsFace (P ∩ H) G ∧ dim G = k ∧ T' G}.ncard := by
    refine ncard_congr (fun F _ => F ∩ H) ?_ ?_ ?_
    · rintro F ⟨hF, d, vF, t⟩
      obtain ⟨h1, h2⟩ := a F hF vF (large d)
      exact ⟨h1, by omega, (hT F hF vF (large d)).mp t⟩
    · rintro F G ⟨hF, d, vF, -⟩ ⟨hG, d', vG, -⟩ e
      exact Subset.antisymm (c F G hF vF (large d) hG (e.subset.trans inter_subset_left))
        (c G F hG vG (large d') hF (e.symm.subset.trans inter_subset_left))
    · rintro G ⟨hG, d, t⟩
      obtain ⟨F, hF, vF, n, rfl⟩ := b G hG
      have := (a F hF vF n).2
      exact ⟨F, ⟨hF, by omega, vF, (hT F hF vF n).mpr t⟩, rfl⟩
  refine ⟨P ∩ H, pQ, ne, dQ, fun k => ?_, fun K hK one vK => ?_⟩
  · simpa [faceNumber] using move k (fun _ => True) (fun _ => True) fun _ _ _ _ => Iff.rfl
  · obtain ⟨sK, dK⟩ := a K hK vK (large (k := 0) one)
    obtain ⟨x, hx, e⟩ := (face_dim_zero pQ _).mp ⟨sK, by omega⟩
    refine ⟨x, hx, fun k => ?_⟩
    rw [← move k (fun F => K ⊆ F) (fun G => x ∈ G) fun F hF vF n => ?_]
    · congr 1
      ext F
      exact ⟨fun t => ⟨t.1, t.2.1, t.2.2 vK, t.2.2⟩, fun t => ⟨t.1, t.2.1, t.2.2.2⟩⟩
    · have xK : x ∈ K ∩ H := e ▸ rfl
      constructor
      · exact fun s => ⟨s xK.1, xK.2⟩
      · refine fun m => c K F hK vK (large (k := 0) one) hF ?_
        rw [e]
        exact singleton_subset_iff.mpr m.1

/-- A polygon has as many edges as vertices. -/
lemma polygon (h : IsPolytope P) (two : dim P = 2) : faceNumber P 1 = faceNumber P 0 := by
  have ne : P.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at two
    omega
  obtain ⟨s, top, -⟩ := euler h ne
  rw [two] at s top
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, top] at s
  norm_num at s
  omega

/-- Two edges of a polygon meet at each vertex. -/
lemma polygon_vertex (h : IsPolytope P) (two : dim P = 2) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    {F | IsFace P F ∧ dim F = 1 ∧ v ∈ F}.ncard = 2 := by
  obtain ⟨Q, pQ, ne, d, c, -⟩ := count h hv (by omega)
  rw [c 0]
  obtain ⟨s, top, -⟩ := euler pQ ne
  rw [show dim Q = 1 by omega] at s top
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, top] at s
  norm_num at s
  omega

/-- Each edge lies on two faces. -/
lemma two_faces (h : IsPolytope P) (three : dim P = 3) {K : Set E} (hK : IsFace P K)
    (one : dim K = 1) : {F | IsFace P F ∧ dim F = 2 ∧ K ⊆ F}.ncard = 2 := by
  obtain ⟨v, hv, -⟩ := highest (face_polytope h hK) hK.1 0
  rw [face_vertices hK] at hv
  obtain ⟨Q, pQ, -, d, -, c⟩ := count h hv.1 (by omega)
  obtain ⟨x, hx, c⟩ := c K hK one hv.2
  rw [c 1]
  exact polygon_vertex pQ (by omega) hx

/-- At a vertex as many faces of dimension `2` meet as edges. -/
lemma faces_at (h : IsPolytope P) (three : dim P = 3) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    {F | IsFace P F ∧ dim F = 2 ∧ v ∈ F}.ncard = (edgesAt P v).ncard := by
  obtain ⟨Q, pQ, -, d, c, -⟩ := count h hv (by omega)
  rw [c 1, polygon pQ (by omega), ← c 0]
  rfl

lemma vertex_number (h : IsPolytope P) : faceNumber P 0 = (P.extremePoints ℝ).ncard := by
  rw [faceNumber, ← ncard_image_of_injective _ (singleton_injective (α := E))]
  congr 1
  ext F
  rw [mem_ofPred_eq, face_dim_zero h]
  exact ⟨fun ⟨v, a, b⟩ => ⟨v, a, b.symm⟩, fun ⟨v, a, b⟩ => ⟨v, a, b.symm⟩⟩

/-- Count the pairs of a relation in two ways. -/
lemma twice {α β : Type*} {A : Set α} {B : Set β} (fA : A.Finite) (fB : B.Finite)
    (R : α → β → Prop) {m : ℕ} (hm : ∀ b ∈ B, {a | a ∈ A ∧ R a b}.ncard = m) :
    ∑ a ∈ fA.toFinset, {b | b ∈ B ∧ R a b}.ncard = m * B.ncard := by
  classical
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := fA.toFinset)
    (t := fB.toFinset) R
  rw [ncard_eq_toFinset_card _ fB, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (this.trans (Finset.sum_congr rfl fun b hb => ?_))
  · rw [← ncard_coe_finset]
    congr 1
    ext b
    simp [Finset.bipartiteAbove]
  · rw [← hm b (by simpa using hb), ← ncard_coe_finset]
    congr 1
    ext a
    simp [Finset.bipartiteBelow]

/-- x.geo.polytopes.football.solution. The numbers of vertices, edges and faces of dimension `2`
satisfy `2E = 5p + 6h = 3V`, and there are `12` pentagons. So hexagons alone are impossible. A
pentagon is a face of dimension `2` with `5` vertices. -/
theorem football (h : IsPolytope P) (three : dim P = 3)
    (kinds : ∀ F, IsFace P F → dim F = 2 →
      (F.extremePoints ℝ).ncard = 5 ∨ (F.extremePoints ℝ).ncard = 6)
    (meet : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = 3) :
    2 * faceNumber P 1 = 5 * {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 5}.ncard +
      6 * {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 6}.ncard ∧
    3 * faceNumber P 0 = 5 * {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 5}.ncard +
      6 * {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 6}.ncard ∧
    {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 5}.ncard = 12 ∧
    ¬ ∀ F, IsFace P F → dim F = 2 → (F.extremePoints ℝ).ncard = 6 := by
  classical
  have fin (k) : {F | IsFace P F ∧ dim F = k}.Finite := (finite_faces h).subset fun _ t => t.1
  let A := (fin 2).toFinset
  let p := {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 5}.ncard
  let q := {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 6}.ncard
  have mA (F) (hF : F ∈ A) : IsFace P F ∧ dim F = 2 := by simpa [A] using hF
  have part (n) : {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = n}.ncard =
      (A.filter fun F => (F.extremePoints ℝ).ncard = n).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext F
    simp [A]
  have disj : A.filter (fun F => (F.extremePoints ℝ).ncard = 6) =
      A.filter fun F => ¬ (F.extremePoints ℝ).ncard = 5 := Finset.filter_congr fun F hF => by
    have := kinds F (mA F hF).1 (mA F hF).2
    omega
  -- the corners of all faces of dimension `2`
  have corners : ∑ F ∈ A, (F.extremePoints ℝ).ncard = 5 * p + 6 * q := by
    rw [← Finset.sum_filter_add_sum_filter_not A fun F => (F.extremePoints ℝ).ncard = 5]
    simp only [p, q, part]
    rw [disj, Finset.sum_congr rfl fun F hF => (Finset.mem_filter.mp hF).2, Finset.sum_const,
      smul_eq_mul, mul_comm, Finset.sum_congr rfl fun F hF => ?_, Finset.sum_const, smul_eq_mul,
      mul_comm 6]
    rw [← disj] at hF
    exact (Finset.mem_filter.mp hF).2
  have total : faceNumber P 2 = p + q := by
    simp only [p, q, part]
    rw [disj, Finset.card_filter_add_card_filter_not, faceNumber, ncard_eq_toFinset_card _ (fin 2)]
  -- each vertex lies on three faces
  have eV : 3 * faceNumber P 0 = 5 * p + 6 * q := by
    rw [← corners, vertex_number h, ← twice (fin 2) ((twoDescriptions P).2 h).1 (fun F v => v ∈ F)
      fun v hv => by rw [← meet v hv, ← faces_at h three hv]; simp only [mem_ofPred_eq, and_assoc]]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [face_vertices (mA F hF).1]
    rfl
  -- each edge lies on two faces
  have eE : 2 * faceNumber P 1 = 5 * p + 6 * q := by
    rw [← corners, faceNumber, ← twice (fin 2) (fin 1) (fun F K => K ⊆ F)
      fun K hK => by simpa only [mem_ofPred_eq, and_assoc] using two_faces h three hK.1 hK.2]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hF, d⟩ := mA F hF
    have pF := face_polytope h hF
    rw [← vertex_number pF, ← polygon pF d, faceNumber]
    congr 1
    ext K
    have := face_iff h hF K
    simp only [mem_ofPred_eq]
    tauto
  have ne : P.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at three
    omega
  have form := (euler h ne).2.2 three
  rw [total] at form
  have twelve : p = 12 := by
    push_cast at form
    omega
  refine ⟨eE, eV, twelve, fun all => ?_⟩
  have : p = 0 := by
    simp only [p]
    rw [show {F | (IsFace P F ∧ dim F = 2) ∧ (F.extremePoints ℝ).ncard = 5} = ∅ from ?_, ncard_empty]
    refine eq_empty_of_forall_notMem fun F hF => ?_
    have := all F hF.1.1 hF.1.2
    rw [hF.2] at this
    omega
  omega

end Arche.Lessons.Polytopes.Football
