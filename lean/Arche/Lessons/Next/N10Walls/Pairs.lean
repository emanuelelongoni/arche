import Arche.Lessons.Next.N10Walls.Simple
import Arche.Lessons.Next.N10Walls.UpperBoundSimple
import Arche.Lessons.Polytopes.EulerSweep

/-! geo.walls.pairs.proof: in dimension four one counts pairs of walls. The polytope may lie in a
space of larger dimension; then it is first written as the image of a polytope of full dimension.

* `facetPairs P`: the sets of two different facets.
* `apart P`: the pairs of facets that have no common point. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Pairs
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Football
open SharedA SharedB Facets Simple UpperBoundSimple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

/-- The sets of two different facets. -/
def facetPairs (P : Set E) : Set (Set (Set E)) := {s | s ⊆ {G | IsFacet P G} ∧ s.ncard = 2}

/-- The pairs of facets that have no common point. -/
def apart (P : Set E) : Set (Set (Set E)) := {s | s ∈ facetPairs P ∧ ¬ (⋂₀ s).Nonempty}

lemma finite_pairs (h : IsPolytope P) : (facetPairs P).Finite :=
  (finite_facets h).finite_subsets.subset fun _ k => k.1

lemma card_pairs (h : IsPolytope P) :
    (facetPairs P).ncard = {G | IsFacet P G}.ncard.choose 2 :=
  ncard_powerset_ncard (finite_facets h) 2

omit [FiniteDimensional ℝ E] in
/-- Each polytope is the image of a polytope of full dimension in the space that it spans. -/
lemma full_model (h : IsPolytope P) (ne : P.Nonempty) :
    ∃ (W : Submodule ℝ E) (Q : Set W) (p : E), IsPolytope Q ∧ dim Q = finrank ℝ W ∧
      P = move W.subtype p '' Q := by
  obtain ⟨p, hp⟩ := ne
  have inj := (vectorSpan ℝ P).injective_subtype
  obtain ⟨S, fin, e⟩ := id h
  let f := move (vectorSpan ℝ P).subtype p
  have on : f '' (f ⁻¹' S) = S := by
    refine image_preimage_eq_of_subset fun x hx => ?_
    have : x ∈ P := e ▸ subset_convexHull ℝ S hx
    exact ⟨⟨x - p, vsub_mem_vectorSpan ℝ this hp⟩, sub_add_cancel x p⟩
  have eq : P = f '' convexHull ℝ (f ⁻¹' S) := by rw [AffineMap.image_convexHull, on, ← e]
  refine ⟨vectorSpan ℝ P, _, p, ⟨_, fin.preimage (move_inj inj p).injOn, rfl⟩, ?_, eq⟩
  rw [← move_dim inj p]
  exact congrArg dim eq.symm

section Move
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {j : E' →ₗ[ℝ] E} {Q : Set E'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_facet (inj : Function.Injective j) (p : E) {G : Set E} :
    IsFacet (move j p '' Q) G ↔ ∃ F, IsFacet Q F ∧ G = move j p '' F := by
  constructor
  · rintro ⟨hG, d⟩
    obtain ⟨F, hF, rfl⟩ := (move_face inj p).mp hG
    rw [move_dim inj, move_dim inj] at d
    exact ⟨F, ⟨hF, d⟩, rfl⟩
  · rintro ⟨F, ⟨hF, d⟩, rfl⟩
    exact ⟨(move_face inj p).mpr ⟨F, hF, rfl⟩, by rwa [move_dim inj, move_dim inj]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_edges (inj : Function.Injective j) (p : E) (v : E') :
    (edgesAt (move j p '' Q) (move j p v)).ncard = (edgesAt Q v).ncard := by
  rw [← ncard_image_of_injective (edgesAt Q v) (image_injective.mpr (move_inj inj p))]
  congr 1
  ext K
  constructor
  · rintro ⟨hK, d, m⟩
    obtain ⟨F, hF, rfl⟩ := (move_face inj p).mp hK
    rw [move_dim inj] at d
    exact ⟨F, ⟨hF, d, (move_inj inj p).mem_set_image.mp m⟩, rfl⟩
  · rintro ⟨F, ⟨hF, d, m⟩, rfl⟩
    exact ⟨(move_face inj p).mpr ⟨F, hF, rfl⟩, by rwa [move_dim inj], mem_image_of_mem _ m⟩

end Move

/-- Step 2, by geo.walls.facets (b): a face of dimension `d - 2` lies in exactly two facets. -/
lemma two_over (h : IsPolytope P) {K : Set E} (hK : IsFace P K) (d : dim K + 2 = dim P) :
    {G | IsFacet P G ∧ K ⊆ G}.ncard = 2 := by
  obtain ⟨W, Q, p, pQ, full, rfl⟩ := full_model h (hK.1.mono hK.subset)
  have inj := W.injective_subtype
  obtain ⟨K, hK', rfl⟩ := (move_face inj p).mp hK
  rw [move_dim inj, move_dim inj] at d
  rw [← ridge_two pQ full hK' d, ← ncard_image_of_injective _ (image_injective.mpr (move_inj inj p))]
  congr 1
  ext G
  rw [mem_ofPred_eq, move_facet inj]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, s⟩
    exact ⟨F, ⟨hF, (image_subset_image_iff (move_inj inj p)).mp s⟩, rfl⟩
  · rintro ⟨F, ⟨hF, s⟩, rfl⟩
    exact ⟨⟨F, hF, rfl⟩, image_mono s⟩

/-- Step 2 for a polytope of full dimension. The common part of two facets that meet contains a
vertex `v`. It is given by two of the walls at `v`, so by Step 1 of geo.walls.simple.proof it has the
dimension `d - 2`. -/
lemma meet_full (h : IsPolytope P) (full : dim P = finrank ℝ E) (hd : 1 ≤ dim P)
    (hS : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = dim P) {F G : Set E} (hF : IsFacet P F)
    (hG : IsFacet P G) (ne : F ≠ G) (m : (F ∩ G).Nonempty) :
    IsFace P (F ∩ G) ∧ dim (F ∩ G) + 2 = dim P := by
  obtain ⟨k, a, b, rfl, irr⟩ := exists_irredundant ((twoDescriptions P).1.mp h).2
  have hI : IsFace (poly a b) (F ∩ G) := (faces h a b rfl).1.2.2.1 F G hF.1 hG.1 m
  -- a vertex of the common part
  obtain ⟨v, hv, -⟩ := highest (face_polytope h hI) hI.1 0
  rw [face_vertices hI] at hv
  -- by geo.walls.facets the inequalities belong to the facets
  have fac := (facets _ rfl (full ▸ hd) a b h full irr).1
  have single (i) : {x | x ∈ poly a b ∧ a i x = b i} = wall a b {i} := by
    ext x
    simp [wall]
  simp only [single] at fac
  have wf (i) : IsFacet (poly a b) (wall a b {i}) := by
    have : wall a b {i} ∈ {F | IsFacet (poly a b) F} := fac.1 ▸ ⟨i, rfl⟩
    exact this
  -- by geo.walls.simple there are `d` walls at `v`
  have all := ((simple _ rfl (full ▸ hd) h full).out 2 1).mp (full ▸ hS)
  have card : (facetsAt (poly a b) v).ncard = finrank ℝ E := all v hv.1
  rw [facets_over h full wf hv.1.1, ncard_image_of_injective _ fac.2] at card
  have li := corner_independent h hv.1 card
  obtain ⟨i, rfl⟩ := facet_wall h full wf hF
  obtain ⟨l, rfl⟩ := facet_wall h full wf hG
  have il : i ≠ l := fun e => ne (e ▸ rfl)
  have both : wall a b {i} ∩ wall a b {l} = wall a b {i, l} := by
    ext x
    simp only [wall, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, forall_eq, mem_insert_iff,
      forall_eq_or_imp]
    tauto
  have := (wall_dim hv.1.1 li (J := {i, l}) (insert_subset (hv.2.1.2 i rfl)
    (singleton_subset_iff.mpr (hv.2.2.2 l rfl)))).2
  rw [ncard_pair il] at this
  exact ⟨hI, by rw [both, this, full]⟩

/-- The same in any space. -/
lemma meet (h : IsPolytope P) (hd : 1 ≤ dim P)
    (hS : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = dim P) {F G : Set E} (hF : IsFacet P F)
    (hG : IsFacet P G) (ne : F ≠ G) (m : (F ∩ G).Nonempty) :
    IsFace P (F ∩ G) ∧ dim (F ∩ G) + 2 = dim P := by
  obtain ⟨W, Q, p, pQ, full, rfl⟩ := full_model h (hF.1.1.mono hF.1.subset)
  have inj := W.injective_subtype
  have dP := move_dim inj p Q
  obtain ⟨F, kF, rfl⟩ := (move_facet inj p).mp hF
  obtain ⟨G, kG, rfl⟩ := (move_facet inj p).mp hG
  rw [← image_inter (move_inj inj p)] at m ⊢
  obtain ⟨hI, d⟩ := meet_full pQ full (dP ▸ hd) (fun v hv => by
    rw [← move_edges inj p v, ← dP]
    exact hS _ (by rw [move_vertices pQ inj]; exact mem_image_of_mem _ hv))
    kF kG (fun e => ne (e ▸ rfl)) m.of_image
  exact ⟨(move_face inj p).mpr ⟨_, hI, rfl⟩, by rw [move_dim inj, dP, d]⟩

/-- Step 2. The faces of dimension `d - 2` correspond to the pairs of facets that have a common
point: such a face `K` belongs to the pair of the facets that contain `K`, and it is their common
part. So their number is `(n choose 2) - u`. -/
lemma ridges_pairs (h : IsPolytope P) (hd : 1 ≤ dim P)
    (hS : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = dim P) :
    {K | IsFace P K ∧ dim K + 2 = dim P}.ncard + (apart P).ncard =
      {G | IsFacet P G}.ncard.choose 2 := by
  let f : Set E → Set (Set E) := fun K => {G | IsFacet P G ∧ K ⊆ G}
  -- a face that lies in both facets is their common part
  have back {K : Set E} (hK : IsFace P K ∧ dim K + 2 = dim P) : ⋂₀ f K = K := by
    obtain ⟨F, G, ne, e⟩ := ncard_eq_two.mp (two_over h hK.1 hK.2)
    have hF : F ∈ f K := by change F ∈ {G | IsFacet P G ∧ K ⊆ G}; rw [e]; simp
    have hG : G ∈ f K := by change G ∈ {G | IsFacet P G ∧ K ⊆ G}; rw [e]; simp
    have sub : K ⊆ F ∩ G := subset_inter hF.2 hG.2
    obtain ⟨hI, d⟩ := meet h hd hS hF.1 hG.1 ne (hK.1.1.mono sub)
    have e : f K = {F, G} := e
    rw [e, sInter_pair]
    exact (eq_of_dim h hK.1 hI sub (by have := hK.2; omega)).symm
  have inj : InjOn f {K | IsFace P K ∧ dim K + 2 = dim P} := fun K hK L hL e => by
    rw [← back hK, ← back hL, e]
  have eq : f '' {K | IsFace P K ∧ dim K + 2 = dim P} = facetPairs P \ apart P := by
    ext s
    constructor
    · rintro ⟨K, hK, rfl⟩
      have pair : f K ∈ facetPairs P := ⟨fun _ k => k.1, two_over h hK.1 hK.2⟩
      exact ⟨pair, fun (k : f K ∈ apart P) => k.2 (by rw [back hK]; exact hK.1.1)⟩
    · rintro ⟨pair, no⟩
      have m : (⋂₀ s).Nonempty := by
        by_contra k
        exact no ⟨pair, k⟩
      obtain ⟨F, G, ne, rfl⟩ := ncard_eq_two.mp pair.2
      have hF : IsFacet P F := pair.1 (by simp)
      have hG : IsFacet P G := pair.1 (by simp)
      rw [sInter_pair] at m
      have hI := meet h hd hS hF hG ne m
      refine ⟨F ∩ G, hI, ?_⟩
      have fin : (f (F ∩ G)).Finite := (finite_facets h).subset fun _ k => k.1
      refine (eq_of_subset_of_ncard_le ?_ ?_ fin).symm
      · exact pair_subset ⟨hF, inter_subset_left⟩ ⟨hG, inter_subset_right⟩
      · rw [ncard_pair ne]
        exact (two_over h hI.1 hI.2).le
  rw [← card_pairs h, ← inj.ncard_image, eq]
  exact ncard_sdiff_add_ncard_of_subset (fun _ k => k.1) (finite_pairs h)

/-- Step 1. `f_0 = f_2 - n`, by the formula of Euler and Poincaré and `2 f_1 = 4 f_0`. -/
lemma vertices_ridges (h : IsPolytope P) (four : dim P = 4)
    (hS : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = 4) :
    (faceNumber P 0 : ℤ) = faceNumber P 2 - {G | IsFacet P G}.ncard := by
  have ne : P.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at four
    omega
  obtain ⟨s, top, -⟩ := EulerSweep.euler h ne
  rw [four] at s top
  -- each vertex lies on four edges, and each edge has two ends
  have two : 2 * faceNumber P 1 = 4 * faceNumber P 0 := by
    rw [← edge_sum h, ← sum_const_vert h 4]
    exact Finset.sum_congr rfl fun v hv => hS v ((finite_vert h).mem_toFinset.mp hv)
  have fac : {G | IsFacet P G}.ncard = faceNumber P 3 := by
    rw [faceNumber]
    congr 1
    ext G
    exact and_congr_right fun _ => by omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, top] at s
  norm_num at s
  rw [fac]
  omega

/-- geo.walls.pairs.proof. A simple polytope of dimension `4`, in a space of any finite dimension,
with `n` facets and `u` pairs of facets without a common point has `n (n - 3) / 2 - u` vertices. -/
theorem pairs (h : IsPolytope P) (four : dim P = 4) (hS : IsSimple P) {n u : ℕ}
    (hn : {G | IsFacet P G}.ncard = n)
    (hu : {s : Set (Set E) | (s ⊆ {G | IsFacet P G} ∧ s.ncard = 2) ∧ ¬ (⋂₀ s).Nonempty}.ncard = u) :
    ((P.extremePoints ℝ).ncard : ℚ) = n * (n - 3) / 2 - u := by
  have edges (v) (hv : v ∈ P.extremePoints ℝ) : (edgesAt P v).ncard = dim P := (hS v hv).1
  have s1 := vertices_ridges h four (four ▸ edges)
  have s2 := ridges_pairs h (by omega) edges
  have e : {K | IsFace P K ∧ dim K + 2 = dim P}.ncard = faceNumber P 2 := by
    rw [faceNumber]
    congr 1
    ext G
    exact and_congr_right fun _ => by omega
  have hu : (apart P).ncard = u := hu
  rw [e, hu, hn] at s2
  rw [hn, vertex_number h] at s1
  have s1 : ((P.extremePoints ℝ).ncard : ℚ) = faceNumber P 2 - n := by exact_mod_cast s1
  have s2 : (faceNumber P 2 : ℚ) + u = n * (n - 1) / 2 := by
    rw [← Nat.cast_choose_two]
    exact_mod_cast s2
  linarith

end Arche.Lessons.Next.N10Walls.Pairs
