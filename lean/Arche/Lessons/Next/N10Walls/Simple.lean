import Arche.Lessons.Next.N10Walls.Facets

/-! Three ways to say that a polytope is simple. In (c) `IsSimple` is the definition that the
certificate of geo.polytopes.dehn-sommerville uses. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Simple
open Polytopes.Shared Polytopes.TwoDescriptions Polytopes.Faces Polytopes.Sections
open Polytopes.DehnSommerville SharedA Back Facets

section Corner
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} [Finite ι] {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

omit [Finite ι] in
/-- Step 1. If the `a i` with `i ∈ I` are linearly independent, the values `a i u` can be
prescribed: the distances from the walls are coordinates. -/
lemma prescribe [FiniteDimensional ℝ E] {I : Set ι} (li : LinearIndependent ℝ fun i : I => a i)
    (r : ι → ℝ) : ∃ u : E, ∀ i ∈ I, a i u = r i := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Basis.span li).constr ℝ fun i : I => r i)
  refine ⟨(evalEquiv ℝ E).symm φ, fun i hi => ?_⟩
  have := LinearMap.congr_fun hφ (Basis.span li ⟨i, hi⟩)
  rw [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at this
  rw [← this]
  exact apply_evalEquiv_symm_apply (R := ℝ) (M := E) (a i) φ

/-- Step 1. Near `v` there is a point of `P` at which exactly the coordinates `y_i` with `i ∈ J`
are `0`, for each subset `J` of `I(v)`. -/
lemma near [FiniteDimensional ℝ E] {v : E} (hv : v ∈ poly a b)
    (li : LinearIndependent ℝ fun i : tight a b v => a i) {J : Set ι} (sub : J ⊆ tight a b v) :
    ∃ x ∈ poly a b, tight a b x = J := by
  classical
  obtain ⟨u, hu⟩ := prescribe li fun i => if i ∈ J then 0 else -1
  obtain ⟨ε, pos, st⟩ := step (v := u) hv fun i hi => by
    rw [hu i hi]
    split_ifs <;> norm_num
  have h1 := st ε pos.le le_rfl
  refine ⟨_, st (ε / 2) (half_pos pos).le (half_le_self pos.le), ?_⟩
  ext i
  change a i (v + (ε / 2) • u) = b i ↔ i ∈ J
  rw [map_add, map_smul, smul_eq_mul]
  by_cases hi : i ∈ tight a b v
  · rw [hu i hi, show a i v = b i from hi]
    split_ifs with hJ
    · simp [hJ]
    · simp [hJ, pos.ne']
  · refine iff_of_false ?_ fun hJ => hi (sub hJ)
    have lt : a i v < b i := lt_of_le_of_ne (hv i) hi
    have := h1 i
    rw [map_add, map_smul, smul_eq_mul] at this
    intro e
    linarith

/-- Step 1. The faces `P_J` with `J ⊆ I(v)` are ordered like the sets `J`, in the other direction.
So different `J` give different faces. -/
lemma wall_sub_iff [FiniteDimensional ℝ E] {v : E} (hv : v ∈ poly a b)
    (li : LinearIndependent ℝ fun i : tight a b v => a i) {J K : Set ι} (hK : K ⊆ tight a b v) :
    wall a b K ⊆ wall a b J ↔ J ⊆ K := by
  constructor
  · intro s
    obtain ⟨x, hx, e⟩ := near hv li hK
    have := s (e ▸ mem_wall_tight hx)
    exact e ▸ (mem_wall_iff.mp this).2
  · exact fun s x hx => ⟨hx.1, fun i hi => hx.2 i (s hi)⟩

/-- Step 1. The face `P_J` has the dimension `d - |J|`. -/
lemma wall_dim [FiniteDimensional ℝ E] {v : E} (hv : v ∈ poly a b)
    (li : LinearIndependent ℝ fun i : tight a b v => a i) {J : Set ι} (sub : J ⊆ tight a b v) :
    IsFace (poly a b) (wall a b J) ∧ dim (wall a b J) + J.ncard = finrank ℝ E := by
  have := Fintype.ofFinite ι
  classical
  obtain ⟨x, hx, e⟩ := near hv li sub
  have hF := wall_face hx
  have d := dim_wall hx
  rw [e] at hF d
  have liJ : LinearIndependent ℝ fun i : J => a i := li.comp (inclusion sub) (inclusion_injective sub)
  have c := finrank_span_eq_card liJ
  rw [← image_eq_range, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at c
  exact ⟨hF, c ▸ d⟩

end Corner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E} {ι : Type*} [Finite ι] {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

omit [Finite ι] in
/-- Step 1. `d` vectors of the rank `d` are linearly independent. -/
lemma corner_independent [Finite ι] (h : IsPolytope (poly a b)) {v : E}
    (hv : v ∈ (poly a b).extremePoints ℝ) (card : (tight a b v).ncard = finrank ℝ E) :
    LinearIndependent ℝ fun i : tight a b v => a i := by
  have := Fintype.ofFinite ι
  classical
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← image_eq_range, vertex_rank h hv,
    ← card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

omit [FiniteDimensional ℝ E] in
/-- Step 1. The faces that contain `v` are the `P_J` with `J ⊆ I(v)`. -/
lemma through {v : E} {F : Set E} (hF : IsFace (poly a b) F) (vF : v ∈ F) :
    ∃ J ⊆ tight a b v, F = wall a b J := by
  obtain ⟨x, -, e⟩ := face_eq hF
  rw [e] at vF
  exact ⟨_, vF.2, e⟩

/-- Step 1. The edges at `v` are the `P_J` for the sets `J` that miss one index of `I(v)`. -/
lemma edges_corner {v : E} (hv : v ∈ poly a b)
    (li : LinearIndependent ℝ fun i : tight a b v => a i)
    (card : (tight a b v).ncard = finrank ℝ E) :
    edgesAt (poly a b) v = (fun i => wall a b (tight a b v \ {i})) '' tight a b v := by
  ext K
  constructor
  · rintro ⟨hK, one, vK⟩
    obtain ⟨J, sub, rfl⟩ := through hK vK
    have d := (wall_dim hv li sub).2
    have s := ncard_sdiff_add_ncard_of_subset sub
    obtain ⟨i, hi⟩ := ncard_eq_one.mp (by omega : (tight a b v \ J).ncard = 1)
    have m : i ∈ tight a b v \ J := hi ▸ rfl
    refine ⟨i, m.1, ?_⟩
    change wall a b (tight a b v \ {i}) = _
    rw [← hi, sdiff_sdiff_cancel_left sub]
  · rintro ⟨i, hi, rfl⟩
    have sub : tight a b v \ {i} ⊆ tight a b v := sdiff_subset
    obtain ⟨hF, d⟩ := wall_dim hv li sub
    have s := ncard_sdiff_singleton_add_one hi
    exact ⟨hF, by change dim (wall a b _) = 1; omega, hv, fun j hj => hj.1⟩

/-- Step 1. (a) implies (c), at one vertex `v`: for the edges with the indices in `S ⊆ I(v)` the
face is `P_J` for the complement `J` of `S`. -/
lemma simple_corner (h : IsPolytope (poly a b)) {v : E} (hv : v ∈ (poly a b).extremePoints ℝ)
    (card : (tight a b v).ncard = finrank ℝ E) : (edgesAt (poly a b) v).ncard = finrank ℝ E ∧
      ∀ A ⊆ edgesAt (poly a b) v,
        ∃! F, IsFace (poly a b) F ∧ dim F = A.ncard ∧ v ∈ F ∧ edgesAt F v = A := by
  have li := corner_independent h hv card
  let I := tight a b v
  let e : ι → Set E := fun i => wall a b (I \ {i})
  have eq : edgesAt (poly a b) v = e '' I := edges_corner hv.1 li card
  -- the edge `i` lies in `P_J` exactly if `i` is not in `J`
  have mem {i} (_ : i ∈ I) {J : Set ι} (hJ : J ⊆ I) : e i ⊆ wall a b J ↔ i ∉ J := by
    rw [wall_sub_iff hv.1 li (sdiff_subset : I \ {i} ⊆ I)]
    exact ⟨fun s hi => (s hi).2 rfl, fun n j hj => ⟨hJ hj, fun k => n (mem_singleton_iff.mp k ▸ hj)⟩⟩
  have inj : InjOn e I := by
    intro i hi j hj k
    by_contra ne
    have s1 := (mem hi (sdiff_subset : I \ {j} ⊆ I)).mp k.subset
    exact s1 ⟨hi, ne⟩
  have at_face {J : Set ι} (hJ : J ⊆ I) : edgesAt (wall a b J) v = e '' (I \ J) := by
    rw [edgesAt_face h (wall_dim hv.1 li hJ).1, eq]
    ext K
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, s⟩
      exact ⟨i, ⟨hi, (mem hi hJ).mp s⟩, rfl⟩
    · rintro ⟨i, ⟨hi, n⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, (mem hi hJ).mpr n⟩
  refine ⟨by rw [eq, inj.ncard_image]; exact card, fun A hA => ?_⟩
  rw [eq] at hA
  obtain ⟨S, hS, rfl⟩ := subset_image_iff.mp hA
  have hJ : I \ S ⊆ I := sdiff_subset
  have cS : (e '' S).ncard = S.ncard := (inj.mono hS).ncard_image
  refine ⟨wall a b (I \ S), ⟨(wall_dim hv.1 li hJ).1, ?_, ⟨hv.1, fun j hj => hj.1⟩, ?_⟩, ?_⟩
  · have d := (wall_dim hv.1 li hJ).2
    have s := ncard_sdiff_add_ncard_of_subset hS
    have card : I.ncard = _ := card
    omega
  · rw [at_face hJ, sdiff_sdiff_cancel_left hS]
  · rintro F ⟨hF, -, vF, eF⟩
    obtain ⟨J, sub, rfl⟩ := through hF vF
    rw [at_face sub] at eF
    have : I \ J = S := (inj.image_eq_image_iff sdiff_subset hS).mp eF
    rw [← this, sdiff_sdiff_cancel_left sub]

/-- Step 2. (b) implies (a), at one vertex `v`. The other ends of the `d` edges do not lie in a
common hyperplane with `v`, so a facet through `v` contains exactly `d - 1` of them, and these
determine it. So there is one end `w` for each facet that is not in it. -/
lemma few_facets (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (card : (edgesAt P v).ncard = dim P) : (facetsAt P v).ncard ≤ dim P := by
  have ne : P.Nonempty := ⟨v, hv.1⟩
  have fin := finite_ends h v
  have cN : (ends P v).ncard = dim P := by
    rw [← card, ← ncard_ends h hv (isFace_self ne) hv.1,
      inter_eq_left.mpr (fun w hw => hw.1.1 : ends P v ⊆ P)]
  have vG {G : Set E} (hG : G ∈ facetsAt P v) : v ∈ G.extremePoints ℝ := by
    rw [face_vertices hG.1.1]
    exact ⟨hv, hG.2⟩
  have span {G : Set E} (hG : G ∈ facetsAt P v) :
      Submodule.span ℝ ((· - v) '' (ends P v ∩ G)) = vectorSpan ℝ G := by
    rw [← ends_face h hG.1.1 hG.2]
    exact span_ends (face_polytope h hG.1.1) (vG hG)
  have miss {G : Set E} (hG : G ∈ facetsAt P v) : ∃ w ∈ ends P v, ends P v ∩ G = ends P v \ {w} := by
    have ge : dim G ≤ (ends P v ∩ G).ncard := by
      rw [ncard_ends h hv hG.1.1 hG.2]
      exact edges_ge (face_polytope h hG.1.1) (vG hG)
    have d := hG.1.2
    obtain ⟨w, hw, out⟩ : ∃ w ∈ ends P v, w ∉ G := by
      by_contra! all
      have same := span hG
      rw [inter_eq_left.mpr all, span_ends h hv] at same
      have : dim P = dim G := congrArg (fun W : Submodule ℝ E => finrank ℝ W) same
      omega
    have sub : ends P v ∩ G ⊆ ends P v \ {w} :=
      fun x hx => ⟨hx.1, fun e => out (mem_singleton_iff.mp e ▸ hx.2)⟩
    refine ⟨w, hw, eq_of_subset_of_ncard_le sub ?_ (fin.subset sdiff_subset)⟩
    have := ncard_sdiff_singleton_add_one hw fin
    omega
  classical
  let f : Set E → E := fun G => if hG : G ∈ facetsAt P v then (miss hG).choose else v
  have hf {G : Set E} (hG : G ∈ facetsAt P v) : f G ∈ ends P v ∧ ends P v ∩ G = ends P v \ {f G} := by
    simp only [f, dite_eq_left hG]
    exact (miss hG).choose_spec
  rw [← cN]
  refine ncard_le_ncard_of_injOn f (fun G hG => (hf hG).1) (fun G hG K hK e => ?_) fin
  refine eq_of_span h hG.1.1 hK.1.1 hG.2 hK.2 ?_
  rw [← span hG, ← span hK, (hf hG).2, (hf hK).2, e]

/-- (a) implies (c) for one vertex, without a list of inequalities. -/
lemma facets_simple (h : IsPolytope P) (full : dim P = finrank ℝ E) (hd : 1 ≤ dim P)
    (all : ∀ v ∈ P.extremePoints ℝ, (facetsAt P v).ncard = dim P) : IsSimple P := by
  obtain ⟨m, a, b, rfl, irr⟩ := exists_irredundant ((twoDescriptions P).1.mp h).2
  intro v hv
  -- by geo.walls.facets the inequalities belong to the facets
  have fac := (facets _ rfl (full ▸ hd) a b h full irr).1
  have single (i) : {x | x ∈ poly a b ∧ a i x = b i} = wall a b {i} := by
    ext x
    simp [wall]
  simp only [single] at fac
  have wf (i) : IsFacet (poly a b) (wall a b {i}) := by
    have : wall a b {i} ∈ {F | IsFacet (poly a b) F} := fac.1 ▸ ⟨i, rfl⟩
    exact this
  have card := all v hv
  rw [facets_over h full wf hv.1, ncard_image_of_injective _ fac.2, full] at card
  rw [full]
  exact simple_corner h hv card

/-- geo.walls.simple.proof. The space `E` has the dimension `d`. The three conditions (a), (b), (c)
in this order. -/
theorem simple (d : ℕ) (hE : finrank ℝ E = d) (hd : 1 ≤ d) (h : IsPolytope P) (full : dim P = d) :
    List.TFAE [
      ∀ v ∈ P.extremePoints ℝ, {G | IsFacet P G ∧ v ∈ G}.ncard = d,
      ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = d,
      IsSimple P] := by
  have full' := full.trans hE.symm
  subst full
  tfae_have 1 → 3 := facets_simple h full' hd
  tfae_have 2 → 1 := fun all v hv =>
    le_antisymm (few_facets h hv (all v hv)) (facets_ge h full' hd hv)
  tfae_have 3 → 2 := fun hS v hv => (hS v hv).1
  tfae_finish

/-- The step from (a) to (c) in the form in which it is applied. -/
theorem isSimple_of_facets (h : IsPolytope P) (full : dim P = finrank ℝ E) (hd : 1 ≤ dim P)
    (all : ∀ v ∈ P.extremePoints ℝ, (facetsAt P v).ncard = dim P) : IsSimple P :=
  facets_simple h full hd all

/-- The step from (b) to (c) in the form in which it is applied. -/
theorem isSimple_of_edges (h : IsPolytope P) (full : dim P = finrank ℝ E) (hd : 1 ≤ dim P)
    (all : ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = dim P) : IsSimple P :=
  ((simple _ rfl (full ▸ hd) h full).out 2 3).mp (full ▸ all)

end Arche.Lessons.Next.N10Walls.Simple
