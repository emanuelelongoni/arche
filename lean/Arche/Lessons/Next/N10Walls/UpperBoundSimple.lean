import Arche.Lessons.Next.N10Walls.SharedB
import Arche.Lessons.Polytopes.Kalai

/-! Steps 1 to 3 of geo.walls.upper-bound.proof: the bounds for the numbers `h_i` of a simple
polytope with `n` facets. The space may be larger than the polytope. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.UpperBoundSimple
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2 Football
open SharedA SharedB

/-- The number `M(n, d)`. -/
def bound (n d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), (n - d - 1 + min i (d - i)).choose (min i (d - i))

/-- `M(n, d)` grows with `n`. -/
lemma bound_mono {n n' : ℕ} (le : n ≤ n') (d : ℕ) : bound n d ≤ bound n' d :=
  Finset.sum_le_sum fun _ _ => Nat.choose_le_choose _ (by omega)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- Step 1. A face `G` of a simple polytope is simple: at each vertex of `G` exactly `dim G` edges
of `G` meet, and a choice of them belongs to one face of `P`, which lies in `G`. -/
lemma face_simple (h : IsPolytope P) (hS : IsSimple P) {G : Set E} (hG : IsFace P G) :
    IsSimple G := by
  intro v hv
  rw [face_vertices hG] at hv
  refine ⟨card_edges h hS hv.1 hG hv.2, fun A hA => ?_⟩
  have sub : A ⊆ edgesAt P v := hA.trans (by rw [edgesAt_face h hG]; exact fun _ k => k.1)
  obtain ⟨F, ⟨hF, d, vF, e⟩, only⟩ := (hS v hv.1).2 A sub
  have FG : F ⊆ G := face_le h hv.1 hF hG vF hv.2 (e ▸ hA)
  exact ⟨F, ⟨(face_iff h hG F).mpr ⟨hF, FG⟩, d, vF, e⟩,
    fun K hK => only K ⟨((face_iff h hG K).mp hK.1).1, hK.2⟩⟩

lemma arriving_face (h : IsPolytope P) {G : Set E} (hG : IsFace P G) (c : E →ₗ[ℝ] ℝ) (v : E) :
    arriving G c v = {K | K ∈ arriving P c v ∧ K ⊆ G} := by
  ext K
  simp only [arriving, edgesAt_face h hG, mem_ofPred_eq]
  tauto

omit [FiniteDimensional ℝ E] in
lemma vert_sub {G : Set E} (hG : IsFace P G) : G.extremePoints ℝ ⊆ P.extremePoints ℝ := by
  rw [face_vertices hG]
  exact inter_subset_left

/-- Step 1. `h_i(G) ≤ h_i(P)`. Take a linear function with different values at the vertices for
which the vertices of `G` come first. At a vertex of `G` the edges that are not in `G` go up. -/
lemma h_face (h : IsPolytope P) (hS : IsSimple P) {G : Set E} (hG : IsFace P G) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) (i : ℕ) : hNumber G c i ≤ hNumber P c i := by
  obtain ⟨g, injg, low⟩ := Kalai.lowest h hG
  have sub := vert_sub hG
  rw [independent h hS inj injg i, independent (face_polytope h hG) (face_simple h hS hG)
    (inj.mono sub) (injg.mono sub) i]
  refine ncard_le_ncard ?_ ((finite_vert h).subset fun _ k => k.1)
  rintro v ⟨hv, card⟩
  have hv' := hv
  rw [face_vertices hG] at hv'
  refine ⟨hv'.1, ?_⟩
  rw [← card, arriving_face h hG]
  congr 1
  ext K
  refine ⟨fun hK => ⟨hK, ?_⟩, fun hK => hK.1⟩
  obtain ⟨w, hw, -, rfl⟩ := edge_ends h hv'.1 hK.1
  have wG : w ∈ G := by
    by_contra no
    exact (hK.2 w (right_mem_segment ℝ v w)).not_gt (low v hv'.1 hv'.2 w hw no)
  exact (convex_polytope (face_polytope h hG)).segment_subset hv'.2 wG

/-- Step 2. The facets at a vertex `v` are those that contain all edges at `v` but one. If `j` edges
arrive at `v` in `P`, then in `j` of the facets `j - 1` edges arrive, and in the others all `j`. -/
lemma at_vertex (h : IsPolytope P) (hS : IsSimple P) (c : E →ₗ[ℝ] ℝ) {v : E}
    (hv : v ∈ P.extremePoints ℝ) (i : ℕ) :
    {G | IsFacet P G ∧ v ∈ G ∧ (arriving G c v).ncard = i}.ncard =
      (if (arriving P c v).ncard = i + 1 then i + 1 else 0) +
        if (arriving P c v).ncard = i then dim P - i else 0 := by
  classical
  let A := edgesAt P v
  let R := arriving P c v
  have fA : A.Finite := finite_edges h v
  have cA : A.ncard = dim P := (hS v hv).1
  have RA : R ⊆ A := fun _ k => k.1
  have fR : R.Finite := fA.subset RA
  have ex (K : Set E) : ∃ G, K ∈ A → IsFacet P G ∧ v ∈ G ∧ edgesAt G v = A \ {K} := by
    by_cases hK : K ∈ A
    · obtain ⟨G, ⟨hG, d, vG, e⟩, -⟩ := (hS v hv).2 (A \ {K}) sdiff_subset
      have := ncard_sdiff_singleton_add_one hK fA
      exact ⟨G, fun _ => ⟨⟨hG, by omega⟩, vG, e⟩⟩
    · exact ⟨P, fun k => (hK k).elim⟩
  choose f hf using ex
  have arr {K} (hK : K ∈ A) : arriving (f K) c v = R \ {K} := by
    obtain ⟨-, -, e⟩ := hf K hK
    ext L
    have : L ∈ edgesAt (f K) v ↔ L ∈ A \ {K} := by rw [e]
    change (L ∈ edgesAt (f K) v ∧ _) ↔ (L ∈ A ∧ _) ∧ L ∉ ({K} : Set (Set E))
    rw [this]
    exact and_right_comm
  have inj : InjOn f A := by
    intro K hK L hL e
    by_contra ne
    have m : L ∈ A \ {K} := ⟨hL, fun k => ne (mem_singleton_iff.mp k).symm⟩
    rw [← (hf K hK).2.2, e, (hf L hL).2.2] at m
    exact m.2 rfl
  have onto {G} (hG : IsFacet P G) (vG : v ∈ G) : ∃ K ∈ A, f K = G := by
    have sub : edgesAt G v ⊆ A := by
      rw [edgesAt_face h hG.1]
      exact fun _ k => k.1
    have card := card_edges h hS hv hG.1 vG
    have s := ncard_sdiff_add_ncard_of_subset sub fA
    have d := hG.2
    obtain ⟨K, hK⟩ := ncard_eq_one.mp (by omega : (A \ edgesAt G v).ncard = 1)
    have m : K ∈ A \ edgesAt G v := hK ▸ rfl
    refine ⟨K, m.1, face_unique h hv (hf K m.1).1.1 hG.1 (hf K m.1).2.1 vG ?_⟩
    rw [(hf K m.1).2.2, ← hK, sdiff_sdiff_cancel_left sub]
  have eq : {G | IsFacet P G ∧ v ∈ G ∧ (arriving G c v).ncard = i} =
      f '' {K | K ∈ A ∧ (R \ {K}).ncard = i} := by
    ext G
    constructor
    · rintro ⟨hG, vG, card⟩
      obtain ⟨K, hK, rfl⟩ := onto hG vG
      exact ⟨K, ⟨hK, by rwa [← arr hK]⟩, rfl⟩
    · rintro ⟨K, ⟨hK, card⟩, rfl⟩
      exact ⟨(hf K hK).1, (hf K hK).2.1, by rwa [arr hK]⟩
  have sub : {K | K ∈ A ∧ (R \ {K}).ncard = i} ⊆ A := fun _ k => k.1
  rw [eq, (inj.mono sub).ncard_image]
  change _ = (if R.ncard = i + 1 then i + 1 else 0) + if R.ncard = i then dim P - i else 0
  have miss {K} (hK : K ∈ R) : (R \ {K}).ncard + 1 = R.ncard := ncard_sdiff_singleton_add_one hK fR
  have full {K} (hK : K ∉ R) : R \ {K} = R := sdiff_singleton_eq_self hK
  by_cases h1 : R.ncard = i + 1
  · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero, ← h1]
    congr 1
    ext K
    constructor
    · rintro ⟨-, k⟩
      by_contra no
      rw [full no] at k
      omega
    · exact fun k => ⟨RA k, by have := miss k; omega⟩
  · rw [ite_eq_right h1, zero_add]
    by_cases h2 : R.ncard = i
    · rw [ite_eq_left h2, ← h2, ← cA, ← ncard_sdiff RA fR]
      congr 1
      ext K
      constructor
      · rintro ⟨hK, k⟩
        refine ⟨hK, fun m => ?_⟩
        have := miss m
        omega
      · exact fun k => ⟨k.1, by rw [full k.2]⟩
    · rw [ite_eq_right h2, ncard_eq_zero (fA.subset sub)]
      refine eq_empty_of_forall_notMem fun K ⟨_, k⟩ => ?_
      by_cases m : K ∈ R
      · have := miss m
        omega
      · rw [full m] at k
        exact h2 k

lemma finite_facets (h : IsPolytope P) : {G | IsFacet P G}.Finite :=
  (finite_faces h).subset fun _ k => k.1

/-- Step 2. Count the pairs of a facet `G` and a vertex `v` of `G` at which exactly `i` edges of `G`
arrive. -/
lemma facet_sum (h : IsPolytope P) (hS : IsSimple P) (c : E →ₗ[ℝ] ℝ) (i : ℕ) :
    ∑ G ∈ (finite_facets h).toFinset, hNumber G c i =
      (i + 1) * hNumber P c (i + 1) + (dim P - i) * hNumber P c i := by
  classical
  let V := (finite_vert h).toFinset
  have hV (v) : v ∈ V ↔ v ∈ P.extremePoints ℝ := (finite_vert h).mem_toFinset
  have hh (k) : hNumber P c k = (V.filter fun v => (arriving P c v).ncard = k).card := by
    rw [hNumber, ← ncard_coe_finset]
    congr 1
    ext v
    simp [hV]
  have pairs := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (finite_facets h).toFinset) (t := V) fun G v => v ∈ G ∧ (arriving G c v).ncard = i
  have left : ∑ G ∈ (finite_facets h).toFinset, hNumber G c i = ∑ G ∈ (finite_facets h).toFinset,
      (V.bipartiteAbove (fun G v => v ∈ G ∧ (arriving G c v).ncard = i) G).card := by
    refine Finset.sum_congr rfl fun G hG => ?_
    have hG : IsFacet P G := by simpa using hG
    rw [hNumber, ← ncard_coe_finset, face_vertices hG.1]
    congr 1
    ext v
    simp [Finset.bipartiteAbove, hV, and_assoc]
  have right : ∀ v ∈ V, ((finite_facets h).toFinset.bipartiteBelow
      (fun G v => v ∈ G ∧ (arriving G c v).ncard = i) v).card =
      (if (arriving P c v).ncard = i + 1 then i + 1 else 0) +
        if (arriving P c v).ncard = i then dim P - i else 0 := fun v hv => by
    rw [← at_vertex h hS c ((hV v).mp hv) i, ← ncard_coe_finset]
    congr 1
    ext G
    simp [Finset.bipartiteBelow]
  rw [left, pairs, Finset.sum_congr rfl right, Finset.sum_add_distrib, hh, hh,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, mul_comm, mul_comm (dim P - i)]

/-- `h_0 = h_d = f_d = 1`. -/
lemma h_zero (h : IsPolytope P) (hS : IsSimple P) (ne : P.Nonempty) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) : hNumber P c 0 = 1 := by
  obtain ⟨⟨a, -⟩, sym⟩ := (dehnSommerville h hS).2 c inj
  have := a (dim P)
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, one_mul, faceNumber_top h ne] at this
  rw [sym 0 (Nat.zero_le _), Nat.sub_zero, ← this]

/-- Step 3. The first two steps give `(i + 1) h_{i+1} + (d - i) h_i ≤ n h_i`, and induction gives the
bound. -/
lemma h_le (h : IsPolytope P) (hS : IsSimple P) (ne : P.Nonempty)
    {c : E →ₗ[ℝ] ℝ} (inj : InjOn c (P.extremePoints ℝ)) {n : ℕ}
    (hn : {G | IsFacet P G}.ncard = n) (i : ℕ) (hi : i ≤ dim P) :
    hNumber P c i ≤ (n - dim P - 1 + i).choose i := by
  induction i with
  | zero => rw [h_zero h hS ne inj, Nat.choose_zero_right]
  | succ i ih =>
    have ih := ih (by omega)
    have recur : (i + 1) * hNumber P c (i + 1) + (dim P - i) * hNumber P c i ≤ n * hNumber P c i := by
      rw [← facet_sum h hS c i, ← hn, ncard_eq_toFinset_card _ (finite_facets h), ← smul_eq_mul,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun G hG => h_face h hS (by simpa using hG : IsFacet P G).1 inj i
    have step : (i + 1) * hNumber P c (i + 1) ≤ (n - (dim P - i)) * hNumber P c i := by
      rw [Nat.sub_mul]
      omega
    have next := Nat.add_one_mul_choose_eq (n - dim P - 1 + i) i
    refine Nat.le_of_mul_le_mul_left (step.trans ?_) (Nat.succ_pos i)
    calc (n - (dim P - i)) * hNumber P c i
        ≤ (n - dim P - 1 + i).succ * (n - dim P - 1 + i).choose i :=
          Nat.mul_le_mul (by omega) ih
      _ = i.succ * (n - dim P - 1 + (i + 1)).choose (i + 1) := by rw [next, mul_comm]; rfl

/-- `h_i` depends on `min(i, d - i)` only. -/
lemma h_min (h : IsPolytope P) (hS : IsSimple P) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) {i : ℕ} (hi : i ≤ dim P) :
    hNumber P c i = hNumber P c (min i (dim P - i)) := by
  rcases le_total i (dim P - i) with le | le
  · rw [min_eq_left le]
  · rw [min_eq_right le]
    exact ((dehnSommerville h hS).2 c inj).2 i hi

/-- The number of the vertices is the sum of the `h_i`. -/
lemma vertices_sum (h : IsPolytope P) (hS : IsSimple P) {c : E →ₗ[ℝ] ℝ}
    (inj : InjOn c (P.extremePoints ℝ)) :
    (P.extremePoints ℝ).ncard = ∑ i ∈ Finset.range (dim P + 1), hNumber P c i := by
  have := ((dehnSommerville h hS).2 c inj).1.1 0
  rw [vertex_number h] at this
  rw [this]
  exact Finset.sum_congr (by ext i; simp) fun i _ => by rw [Nat.choose_zero_right, one_mul]

/-- Step 3. Part (a), for any number of facets. -/
theorem simple_bound (h : IsPolytope P) (hS : IsSimple P) (ne : P.Nonempty) {n : ℕ}
    (hn : {G | IsFacet P G}.ncard = n) : (P.extremePoints ℝ).ncard ≤ bound n (dim P) := by
  obtain ⟨c, inj⟩ := (dehnSommerville h hS).1
  rw [vertices_sum h hS inj, bound]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range_succ_iff.mp hi
  rw [h_min h hS inj hi]
  exact h_le h hS ne inj hn _ (by omega)

end Arche.Lessons.Next.N10Walls.UpperBoundSimple
