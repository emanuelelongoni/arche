import Arche.Lessons.Polytopes.Sections

/-! Faces of a simple polytope, counted at their highest vertices. -/

open Set Module
namespace Arche.Lessons.Polytopes.DehnSommerville
open Shared TwoDescriptions Walls Faces Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- The edges of a face are the edges of `P` in it. -/
lemma edgesAt_face (h : IsPolytope P) {F : Set E} (hF : IsFace P F) (v : E) :
    edgesAt F v = {K | K ∈ edgesAt P v ∧ K ⊆ F} := by
  ext K
  have := face_iff h hF K
  simp only [edgesAt, mem_ofPred_eq]
  tauto

/-- An edge at the vertex `v` is a segment from `v` to another vertex. -/
lemma edge_ends (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {K : Set E}
    (hK : K ∈ edgesAt P v) : ∃ w ∈ P.extremePoints ℝ, w ≠ v ∧ K = segment ℝ v w := by
  obtain ⟨hK, one, vK⟩ := hK
  have pK := face_polytope h hK
  have hv' : v ∈ K.extremePoints ℝ := by rw [face_vertices hK]; exact ⟨hv, vK⟩
  obtain ⟨w, hw, ne⟩ : ∃ w ∈ K.extremePoints ℝ, w ≠ v := by
    obtain ⟨x, hx, y, hy, ne⟩ := two_vertices pK (by omega)
    by_cases e : x = v
    · exact ⟨y, hy, fun e' => ne (e.trans e'.symm)⟩
    · exact ⟨x, hx, e⟩
  have seg := eq_segment pK one.le hv' hw ne.symm
  rw [face_vertices hK] at hw
  exact ⟨w, hw.1, ne, seg⟩

/-- The text uses that a face through `v` is determined by its edges at `v`. Otherwise a linear
function that is constant on `G` would be larger somewhere on `F`, and then on an edge at `v`. -/
lemma face_le (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {F G : Set E}
    (hF : IsFace P F) (hG : IsFace P G) (vF : v ∈ F) (vG : v ∈ G)
    (sub : edgesAt F v ⊆ edgesAt G v) : F ⊆ G := by
  intro y hy
  by_contra no
  have out : y - v ∉ vectorSpan ℝ G := fun k => no (mem_of_span h hG vG (hF.subset hy) k)
  obtain ⟨f, ne, ker⟩ := Submodule.exists_le_ker_of_notMem out
  have key (g : E →ₗ[ℝ] ℝ) (kg : vectorSpan ℝ G ≤ LinearMap.ker g) : g y ≤ g v := by
    by_contra! lt
    have hv' : v ∈ F.extremePoints ℝ := by rw [face_vertices hF]; exact ⟨hv, vF⟩
    obtain ⟨w, hw, up, adj, one⟩ := edge_up (face_polytope h hF) hv' g ⟨y, hy, lt⟩
    have inG := (sub ⟨adj.2, one, left_mem_segment ℝ v w⟩).1.subset (right_mem_segment ℝ v w)
    have := kg (vsub_mem_vectorSpan ℝ inG vG)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this
    linarith
  have h1 := key f ker
  have h2 := key (-f) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.neg_apply, LinearMap.mem_ker.mp (ker hx), neg_zero]
  have h2 : f v ≤ f y := neg_le_neg_iff.mp h2
  exact ne (by rw [map_sub, sub_eq_zero]; exact le_antisymm h1 h2)

lemma face_unique (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {F G : Set E}
    (hF : IsFace P F) (hG : IsFace P G) (vF : v ∈ F) (vG : v ∈ G)
    (eq : edgesAt F v = edgesAt G v) : F = G :=
  Subset.antisymm (face_le h hv hF hG vF vG eq.subset) (face_le h hv hG hF vG vF eq.symm.subset)

/-- A face of dimension `k` of a simple polytope has `k` edges at each of its vertices. -/
lemma card_edges (h : IsPolytope P) (hS : IsSimple P) {v : E} (hv : v ∈ P.extremePoints ℝ)
    {F : Set E} (hF : IsFace P F) (vF : v ∈ F) : (edgesAt F v).ncard = dim F := by
  have sub : edgesAt F v ⊆ edgesAt P v := by
    rw [edgesAt_face h hF]
    exact fun _ k => k.1
  obtain ⟨G, ⟨hG, d, vG, e⟩, -⟩ := (hS v hv).2 _ sub
  rw [← d, face_unique h hv hG hF vG vF e]

/-- The vertex `v` is the highest one of `F` exactly if all edges of `F` at `v` arrive. -/
lemma top_iff (h : IsPolytope P) (c : E →ₗ[ℝ] ℝ) {v : E} (hv : v ∈ P.extremePoints ℝ)
    {F : Set E} (hF : IsFace P F) (vF : v ∈ F) :
    (∀ y ∈ F, c y ≤ c v) ↔ edgesAt F v ⊆ arriving P c v := by
  rw [edgesAt_face h hF]
  constructor
  · rintro top K ⟨hK, sub⟩
    exact ⟨hK, fun y hy => top y (sub hy)⟩
  · intro sub
    by_contra! no
    have hv' : v ∈ F.extremePoints ℝ := by rw [face_vertices hF]; exact ⟨hv, vF⟩
    obtain ⟨w, hw, up, adj, one⟩ := edge_up (face_polytope h hF) hv' c no
    have k : segment ℝ v w ∈ edgesAt F v := ⟨adj.2, one, left_mem_segment ℝ v w⟩
    rw [edgesAt_face h hF] at k
    exact up.not_ge ((sub k).2 w (right_mem_segment ℝ v w))

lemma finite_edges (h : IsPolytope P) (v : E) : (edgesAt P v).Finite :=
  (finite_faces h).subset fun _ k => k.1

/-- Step 1. A vertex with `i` arriving edges is the highest vertex of `i choose k` faces of
dimension `k`. -/
lemma count_top (h : IsPolytope P) (hS : IsSimple P) (c : E →ₗ[ℝ] ℝ) {v : E}
    (hv : v ∈ P.extremePoints ℝ) (k : ℕ) :
    {F | (IsFace P F ∧ dim F = k) ∧ v ∈ F ∧ ∀ y ∈ F, c y ≤ c v}.ncard =
      (arriving P c v).ncard.choose k := by
  have fin : (arriving P c v).Finite := (finite_edges h v).subset fun _ k => k.1
  rw [ncard_eq_toFinset_card _ fin, ← Finset.card_powersetCard, ← ncard_coe_finset]
  let g : Finset (Set E) → Set (Set E) := fun A => A
  rw [← ncard_image_of_injective _ (f := g) Finset.coe_injective]
  refine ncard_congr (fun F _ => edgesAt F v) ?_ ?_ ?_
  · rintro F ⟨⟨hF, d⟩, vF, top⟩
    have sub := (top_iff h c hv hF vF).mp top
    refine ⟨(fin.subset sub).toFinset, ?_, by simp [g]⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨by simpa using sub, ?_⟩
    rw [← ncard_eq_toFinset_card _ (fin.subset sub), card_edges h hS hv hF vF, d]
  · rintro F G ⟨⟨hF, -⟩, vF, -⟩ ⟨⟨hG, -⟩, vG, -⟩ e
    exact face_unique h hv hF hG vF vG e
  · rintro _ ⟨A, hA, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    have sub : (A : Set (Set E)) ⊆ arriving P c v := by simpa using hA.1
    obtain ⟨F, ⟨hF, d, vF, e⟩, -⟩ := (hS v hv).2 A fun K hK => (sub hK).1
    rw [ncard_coe_finset, hA.2] at d
    exact ⟨F, ⟨⟨hF, d⟩, vF, (top_iff h c hv hF vF).mpr (e ▸ sub)⟩, e⟩

lemma arriving_le (h : IsPolytope P) (hS : IsSimple P) (c : E →ₗ[ℝ] ℝ) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : (arriving P c v).ncard ≤ dim P := by
  rw [← (hS v hv).1]
  exact ncard_le_ncard (fun _ k => k.1) (finite_edges h v)

/-- Part (a). Each face is counted at its one highest vertex. -/
lemma part_a (h : IsPolytope P) (hS : IsSimple P) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) (k : ℕ) :
    faceNumber P k = ∑ i ∈ Finset.Icc k (dim P), i.choose k * hNumber P c i := by
  classical
  have fin := ((twoDescriptions P).2 h).1
  let V := fin.toFinset
  have hV (v) : v ∈ V ↔ v ∈ P.extremePoints ℝ := fin.mem_toFinset
  have finF : {F | IsFace P F ∧ dim F = k}.Finite := (finite_faces h).subset fun _ k => k.1
  have ex (F) (hF : IsFace P F) : ∃ v ∈ P.extremePoints ℝ, v ∈ F ∧ ∀ y ∈ F, c y ≤ c v := by
    obtain ⟨v, hv, top⟩ := highest (face_polytope h hF) hF.1 c
    rw [face_vertices hF] at hv
    exact ⟨v, hv.1, hv.2, top⟩
  let t : Set E → E := fun F => if hF : IsFace P F then (ex F hF).choose else 0
  have ht (F) (hF : IsFace P F) : t F ∈ P.extremePoints ℝ ∧ t F ∈ F ∧ ∀ y ∈ F, c y ≤ c (t F) := by
    simp only [t, dite_eq_left hF]
    exact (ex F hF).choose_spec
  have fib : faceNumber P k = ∑ v ∈ V, (arriving P c v).ncard.choose k := by
    rw [faceNumber, ncard_eq_toFinset_card _ finF, Finset.card_eq_sum_card_fiberwise (f := t)
      (t := V) fun F hF => (hV _).mpr (ht F (by simpa using hF : IsFace P F ∧ _).1).1]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← count_top h hS c ((hV v).mp hv) k, ← ncard_coe_finset]
    congr 1
    ext F
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
    refine and_congr_right fun hF => ?_
    obtain ⟨t1, t2, t3⟩ := ht F hF.1
    constructor
    · rintro rfl
      exact ⟨t2, t3⟩
    · rintro ⟨vF, top⟩
      exact inj t1 ((hV v).mp hv) (le_antisymm (top _ t2) (t3 _ vF))
  rw [fib, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (dim P + 1))
    (g := fun v => (arriving P c v).ncard)
    fun v hv => Finset.mem_range_succ_iff.mpr (arriving_le h hS c ((hV v).mp hv))]
  have term (i) : ∑ v ∈ V with (arriving P c v).ncard = i, (arriving P c v).ncard.choose k =
      i.choose k * hNumber P c i := by
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.sum_const,
      smul_eq_mul, mul_comm, hNumber, ← ncard_coe_finset]
    congr 2
    ext v
    simp [hV]
  rw [Finset.sum_congr rfl fun i _ => term i]
  symm
  refine Finset.sum_subset (fun i hi => ?_) fun i hi no => ?_
  · rw [Finset.mem_range_succ_iff]
    exact (Finset.mem_Icc.mp hi).2
  · rw [Nat.choose_eq_zero_of_lt, zero_mul]
    rw [Finset.mem_range_succ_iff] at hi
    by_contra! le
    exact no (Finset.mem_Icc.mpr ⟨le, hi⟩)

/-- The equations of part (a) determine `h_d, h_{d-1}, ..., h_0` one after another. -/
private lemma determined {d : ℕ} {x y : ℕ → ℕ}
    (eq : ∀ k, ∑ i ∈ Finset.Icc k d, i.choose k * x i = ∑ i ∈ Finset.Icc k d, i.choose k * y i)
    (j : ℕ) (hj : j ≤ d) : x (d - j) = y (d - j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
  have := eq (d - j)
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.sub_le d j),
    ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.sub_le d j)] at this
  have rest : ∑ i ∈ Finset.Ioc (d - j) d, i.choose (d - j) * x i =
      ∑ i ∈ Finset.Ioc (d - j) d, i.choose (d - j) * y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
    have := ih (d - i) (by omega) (by omega)
    rw [Nat.sub_sub_self h2] at this
    rw [this]
  rw [rest, Nat.choose_self, one_mul, one_mul] at this
  exact Nat.add_right_cancel this

/-- The numbers `h_i` do not depend on the linear function. -/
lemma independent (h : IsPolytope P) (hS : IsSimple P) {c c' : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) (inj' : InjOn c' (P.extremePoints ℝ)) (i : ℕ) :
    hNumber P c i = hNumber P c' i := by
  rcases le_or_gt i (dim P) with le | lt
  · have := determined (x := hNumber P c) (y := hNumber P c')
      (fun k => (part_a h hS inj k).symm.trans (part_a h hS inj' k)) (dim P - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self le] at this
  · have none (g : E →ₗ[ℝ] ℝ) : hNumber P g i = 0 := by
      rw [hNumber, show {v | v ∈ P.extremePoints ℝ ∧ (arriving P g v).ncard = i} = ∅ from ?_,
        ncard_empty]
      refine eq_empty_of_forall_notMem fun v hv => ?_
      have := arriving_le h hS g hv.1
      rw [hv.2] at this
      omega
    rw [none, none]

/-- Step 2. For `-c` the other edges arrive. -/
lemma arriving_neg (h : IsPolytope P) (hS : IsSimple P) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    (arriving P (-c) v).ncard = dim P - (arriving P c v).ncard := by
  have eq : arriving P (-c) v = edgesAt P v \ arriving P c v := by
    ext K
    constructor
    · rintro ⟨hK, low⟩
      refine ⟨hK, fun ⟨_, top⟩ => ?_⟩
      obtain ⟨w, hw, ne, rfl⟩ := edge_ends h hv hK
      have m := right_mem_segment ℝ v w
      exact ne (inj hw hv (le_antisymm (top w m) (neg_le_neg_iff.mp (low w m))))
    · rintro ⟨hK, no⟩
      refine ⟨hK, ?_⟩
      obtain ⟨w, hw, ne, rfl⟩ := edge_ends h hv hK
      have lt : c v < c w := by
        by_contra! le
        refine no ⟨hK, ?_⟩
        exact (convex_halfSpace_le c.isLinear (c v)).segment_subset (le_refl (c v)) le
      intro y hy
      have : c v ≤ c y :=
        (convex_halfSpace_ge c.isLinear (c v)).segment_subset (le_refl (c v)) lt.le hy
      exact neg_le_neg this
  have sub : arriving P c v ⊆ edgesAt P v := fun _ k => k.1
  rw [eq, ncard_sdiff sub ((finite_edges h v).subset sub), (hS v hv).1]

/-- geo.polytopes.dehn-sommerville.proof. A linear function with different values at the vertices
exists; then part (a) with the independence of the function, and part (b). -/
theorem dehnSommerville (h : IsPolytope P) (hS : IsSimple P) :
    (∃ c : E →ₗ[ℝ] ℝ, InjOn c (P.extremePoints ℝ)) ∧
    ∀ c : E →ₗ[ℝ] ℝ, InjOn c (P.extremePoints ℝ) →
      ((∀ k, faceNumber P k = ∑ i ∈ Finset.Icc k (dim P), i.choose k * hNumber P c i) ∧
        ∀ c' : E →ₗ[ℝ] ℝ, InjOn c' (P.extremePoints ℝ) → ∀ i, hNumber P c i = hNumber P c' i) ∧
      ∀ i ≤ dim P, hNumber P c i = hNumber P c (dim P - i) := by
  refine ⟨generic ((twoDescriptions P).2 h).1, fun c inj =>
    ⟨⟨part_a h hS inj, fun c' inj' => independent h hS inj inj'⟩, fun i hi => ?_⟩⟩
  have inj' : InjOn (-c) (P.extremePoints ℝ) := fun x hx y hy e => inj hx hy (neg_injective e)
  rw [independent h hS inj inj' i, hNumber, hNumber]
  congr 1
  ext v
  refine and_congr_right fun hv => ?_
  rw [arriving_neg h hS inj hv]
  have := arriving_le h hS c hv
  omega

end Arche.Lessons.Polytopes.DehnSommerville
