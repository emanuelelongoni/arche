import Arche.Lessons.Polytopes.Cyclic

/-! The simplex of dimension 5 and a cyclic polytope of dimension 4 have the same graph. -/

open Set Module
namespace Arche.Lessons.Polytopes.FalseGraph
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2

section Simplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A simplex is simple: a choice of edges at a vertex belongs to the hull of their ends. -/
lemma simplex_simple {m : ℕ} {p : Fin (m + 1) → E} (ind : AffineIndependent ℝ p) :
    IsSimple (convexHull ℝ (range p)) := by
  classical
  intro v hv
  have h := polytope_range p
  have hv' := hv
  rw [simplex_vertices ind] at hv'
  obtain ⟨o, rfl⟩ := hv'
  -- the choice of the edges to the points of a set `T` of other vertices
  have key (T : Finset (Fin (m + 1))) (hT : o ∉ T) :
      IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' (insert o T : Finset _))) ∧
      dim (convexHull ℝ (p '' (insert o T : Finset _))) = T.card ∧
      p o ∈ convexHull ℝ (p '' (insert o T : Finset _)) ∧
      edgesAt (convexHull ℝ (p '' (insert o T : Finset _))) (p o) =
        (fun i => segment ℝ (p o) (p i)) '' T := by
    have ne : ((insert o T : Finset _) : Set (Fin (m + 1))).Nonempty := ⟨o, by simp⟩
    have hF := simplex_face ind ne
    have mem : p o ∈ convexHull ℝ (p '' (insert o T : Finset _)) :=
      subset_convexHull ℝ _ (mem_image_of_mem p (by simp))
    refine ⟨hF, dim_hull _ (ind.comp_embedding (Function.Embedding.subtype _))
      (Finset.card_insert_of_notMem hT), mem, ?_⟩
    rw [edges_ends h hv hF mem, simplex_vertices ind]
    ext K
    constructor
    · rintro ⟨_, ⟨⟨i, rfl⟩, a, mi⟩, rfl⟩
      have := simplex_mem ind ne mi
      rw [Finset.mem_coe, Finset.mem_insert] at this
      exact ⟨i, this.resolve_left fun e => a.1 (e ▸ rfl), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨p i, ⟨mem_range_self i, simplex_adj ind fun e => hT (e ▸ hi),
        subset_convexHull ℝ _ (mem_image_of_mem p (by simpa using .inr hi))⟩, rfl⟩
  have inj (T : Finset (Fin (m + 1))) (hT : o ∉ T) :
      InjOn (fun i => segment ℝ (p o) (p i)) T := fun i hi j hj e => ind.injective
    (edge_inj (by rw [simplex_vertices ind]; exact mem_range_self i)
      (simplex_adj ind fun e : o = i => hT (e ▸ hi)) (simplex_adj ind fun e : o = j => hT (e ▸ hj)) e)
  have all : convexHull ℝ (p '' (insert o (Finset.univ.erase o) : Finset _)) =
      convexHull ℝ (range p) := by
    rw [Finset.insert_erase (Finset.mem_univ o), Finset.coe_univ, image_univ]
  obtain ⟨-, d, -, e⟩ := key _ (Finset.notMem_erase o _)
  rw [all] at d e
  constructor
  · rw [e, (inj _ (Finset.notMem_erase o _)).ncard_image, ncard_coe_finset, d]
  · intro A hA
    let T : Finset (Fin (m + 1)) := {i | i ≠ o ∧ segment ℝ (p o) (p i) ∈ A}
    have hT : o ∉ T := by simp [T]
    obtain ⟨hF, dF, mF, eF⟩ := key T hT
    have eA : (fun i => segment ℝ (p o) (p i)) '' T = A := by
      ext K
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2.2
      · intro hK
        have := hA hK
        rw [e] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.ne_of_mem_erase hi, hK⟩, rfl⟩
    rw [eA] at eF
    refine ⟨_, ⟨hF, ?_, mF, eF⟩, fun G hG => face_unique h hv hG.1 hF hG.2.2.1 mF
      (hG.2.2.2.trans eF.symm)⟩
    rw [dF, ← eA, (inj T hT).ncard_image, ncard_coe_finset]

/-- If any two vertices are joined, each vertex lies on an edge to each other vertex. -/
lemma complete_edges {P : Set E} (h : IsPolytope P)
    (all : ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, v ≠ w → Adj P v w) {v : E}
    (hv : v ∈ P.extremePoints ℝ) : (edgesAt P v).ncard = (P.extremePoints ℝ).ncard - 1 := by
  rw [← card_ends h hv (isFace_self ⟨v, hv.1⟩) hv.1, ← ncard_sdiff_singleton_of_mem hv]
  congr 1
  ext w
  exact ⟨fun k => ⟨k.1, fun e => k.2.1.1 e.symm⟩,
    fun k => ⟨k.1, all v hv w k.1 fun e => k.2 e.symm, k.1.1⟩⟩

end Simplex

/-- The corners `0, e₁, ..., e₅` of the simplex of dimension `5`. -/
def corner : Fin 6 → Fin 5 → ℝ := Fin.cons 0 fun i => Pi.single i 1

lemma corner_independent : AffineIndependent ℝ corner := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  have : LinearIndependent ℝ fun i : Fin 5 => (Pi.single i 1 : Fin 5 → ℝ) := by
    convert (Pi.basisFun ℝ (Fin 5)).linearIndependent with i
    simp
  let e : {x : Fin 6 // x ≠ 0} → Fin 5 := fun x => x.1.pred x.2
  have he : Function.Injective e := fun x y h => Subtype.ext (Fin.pred_inj.mp h)
  convert this.comp e he using 1
  ext1 x
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr x.2
  obtain ⟨x, hx⟩ := x
  subst hi
  simp [corner, e]

/-- geo.polytopes.false-graph.witness. Two polytopes with the complete graph with 6 vertices, in the
dimensions 5 and 4. The first one is simple. The second one has 5 edges at each vertex, so it is
not simple. -/
theorem falseGraph : ∃ (P : Set (Fin 5 → ℝ)) (Q : Set (Fin 4 → ℝ)),
    (IsPolytope P ∧ dim P = 5 ∧ (P.extremePoints ℝ).ncard = 6 ∧
      ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, v ≠ w → Adj P v w) ∧
    (IsPolytope Q ∧ dim Q = 4 ∧ (Q.extremePoints ℝ).ncard = 6 ∧
      ∀ v ∈ Q.extremePoints ℝ, ∀ w ∈ Q.extremePoints ℝ, v ≠ w → Adj Q v w) ∧
    Nonempty (edgeGraph P ≃g edgeGraph Q) ∧
    IsSimple P ∧ (∀ v ∈ Q.extremePoints ℝ, (edgesAt Q v).ncard = 5) ∧ ¬ IsSimple Q := by
  have mono : StrictMono fun i : Fin 6 => (i : ℝ) := fun i j h => Nat.cast_lt.mpr h
  obtain ⟨⟨-, dQ, -⟩, ⟨-, vQ, iQ, aQ⟩, -⟩ :=
    Cyclic.cyclicPolytope (d := 4) (by norm_num) (by norm_num) mono
  let P := convexHull ℝ (range corner)
  let Q := Cyclic.cyclic 4 fun i : Fin 6 => (i : ℝ)
  have hP : IsPolytope P := polytope_range corner
  have hQ : IsPolytope Q := polytope_range _
  have vP : P.extremePoints ℝ = range corner := simplex_vertices corner_independent
  have nP : (P.extremePoints ℝ).ncard = 6 := by
    rw [vP, ← image_univ, ncard_image_of_injective _ corner_independent.injective, ncard_univ]
    simp
  have nQ : (Q.extremePoints ℝ).ncard = 6 := by
    rw [vQ, ← image_univ, ncard_image_of_injective _ iQ, ncard_univ]
    simp
  have aP : ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, v ≠ w → Adj P v w := by
    rw [vP]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    exact simplex_adj corner_independent fun e => ne (e ▸ rfl)
  have aQ : ∀ v ∈ Q.extremePoints ℝ, ∀ w ∈ Q.extremePoints ℝ, v ≠ w → Adj Q v w := by
    rw [vQ]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    exact aQ le_rfl i j fun e => ne (e ▸ rfl)
  have dP : dim P = 5 := by
    have := dim_hull (p := corner) Finset.univ
      (corner_independent.comp_embedding (Function.Embedding.subtype _)) (k := 5) (by simp)
    rwa [Finset.coe_univ, image_univ] at this
  have five (v) (hv : v ∈ Q.extremePoints ℝ) : (edgesAt Q v).ncard = 5 := by
    rw [complete_edges hQ aQ hv, nQ]
  have := ((twoDescriptions P).2 hP).1.to_subtype
  have := ((twoDescriptions Q).2 hQ).1.to_subtype
  obtain ⟨e⟩ : Nonempty (P.extremePoints ℝ ≃ Q.extremePoints ℝ) :=
    Finite.card_eq.mp (nP.trans nQ.symm)
  refine ⟨P, Q, ⟨hP, dP, nP, aP⟩, ⟨hQ, dQ, nQ, aQ⟩, ⟨⟨e, @fun v w => ?_⟩⟩,
    simplex_simple corner_independent, five, fun simple => ?_⟩
  · constructor
    · exact fun k => aP v v.2 w w.2 fun h => k.1 (by rw [Subtype.ext h])
    · exact fun k => aQ _ (e v).2 _ (e w).2 fun h => k.1 (by rw [e.injective (Subtype.ext h)])
  · obtain ⟨v, hv⟩ : (Q.extremePoints ℝ).Nonempty := by
      rw [← ncard_pos ((twoDescriptions Q).2 hQ).1, nQ]
      norm_num
    have := (simple v hv).1
    rw [five v hv, dQ] at this
    omega

end Arche.Lessons.Polytopes.FalseGraph
