import Mathlib

namespace Arche.Lessons.Coverings.Tree
open Set
open scoped unitInterval
variable {X V E : Type*} [TopologicalSpace X]

/-- Characteristic intervals with one label per vertex or open edge.
The two endpoints may coincide. Isolated vertices impose no closedness test. -/
structure GraphCharts (X V E : Type*) [TopologicalSpace X] where
  cell : X → V ⊕ E
  edge : E → I → X
  interior : ∀ e t, t ≠ 0 → t ≠ 1 → cell (edge e t) = .inr e
  embedded : ∀ e, InjOn (edge e) ({0,1}ᶜ)
  closed : ∀ s, (∀ e, IsClosed (edge e ⁻¹' s)) → IsClosed s

lemma selected_closed (Γ : GraphCharts X V E) {M : Set X} (hm : InjOn Γ.cell M)
    {A : Set X} (ha : A ⊆ M) : IsClosed A := by
  apply Γ.closed
  intro e
  let B := (Γ.edge e ⁻¹' A) \ {0,1}
  have small : B.Subsingleton := by
    intro t ht u hu
    have it := ht.2
    have iu := hu.2
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at it iu
    apply Γ.embedded e ht.2 hu.2
    exact hm (ha ht.1) (ha hu.1) ((Γ.interior e t it.1 it.2).trans
      (Γ.interior e u iu.1 iu.2).symm)
  have fin : (Γ.edge e ⁻¹' A).Finite := by
    apply (small.finite.union (finite_singleton (1 : I) |>.insert 0)).subset
    intro t ht
    by_cases h : t ∈ ({0,1} : Set I)
    · exact Or.inr h
    · exact Or.inl ⟨ht,h⟩
  exact fin.isClosed

lemma finite_selection {C M : Set X} (hc : IsCompact C) (sub : M ⊆ C)
    (closed : ∀ A ⊆ M, IsClosed A) : M.Finite := by
  classical
  let U (x : X) := (M \ {x})ᶜ
  have opn (x) : IsOpen (U x) := (closed _ sdiff_subset).isOpen_compl
  have cover : C ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,fun h => h.2 rfl⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U opn cover
  apply t.finite_toSet.subset
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (sub hx))
  obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
  have eq : x = y := by
    by_contra ne
    exact hxy ⟨hx,ne⟩
  exact eq.symm ▸ hyt

/-- top.coverings.tree.proof (a). The labels met by a compact set are finite. -/
theorem compact_cells (Γ : GraphCharts X V E) {C : Set X} (hc : IsCompact C) :
    (Γ.cell '' C).Finite := by
  classical
  have ex (i : ↥(Γ.cell '' C)) : ∃ x ∈ C, Γ.cell x = i.val := i.property
  choose pick mem label using ex
  let M := range pick
  have sub : M ⊆ C := by
    rintro _ ⟨i,rfl⟩
    exact mem i
  have inj : InjOn Γ.cell M := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [label,label] at eq
    exact congrArg pick (Subtype.ext eq)
  have fin := finite_selection hc sub (fun _ h => selected_closed Γ inj h)
  exact (fin.image Γ.cell).subset fun i hi => ⟨_,mem_range_self (f := pick) ⟨i,hi⟩,label _⟩

/-- top.coverings.tree.proof step 2, compactness applied to a loop. -/
theorem loop_cells (Γ : GraphCharts X V E) {x : X} (γ : Path x x) :
    (Γ.cell '' range γ).Finite :=
  compact_cells Γ (isCompact_range γ.continuous)

open Topology Function
noncomputable section

-- Remove one terminal edge by shrinking its interval to the attaching point.
lemma leaf (A : Set X) (closed : IsClosed A) (small : ContractibleSpace A)
    (f : I → X) (hf : IsClosedEmbedding f) (base : f 0 ∈ A)
    (alone : ∀ t, f t ∈ A → t = 0) : ContractibleSpace ↥(A ∪ range f) := by
  classical
  let B := A ∪ range f
  let F (z : I × X) := if z.2 ∈ range f then f (z.1 * invFun f z.2) else z.2
  have onEdge (t u : I) : F (t,f u) = f (t*u) := by
    exact (ite_eq_left (mem_range_self u)).trans (by rw [leftInverse_invFun hf.injective u])
  have onA (t : I) (x : X) (hx : x ∈ A) : F (t,x) = x := by
    by_cases h : x ∈ range f
    · obtain ⟨u,rfl⟩ := h
      rw [onEdge,alone u hx,mul_zero]
    · exact ite_eq_right h
  have inv : ContinuousOn (invFun f) (range f) := by
    rw [← image_univ,hf.isEmbedding.isInducing.continuousOn_image_iff,
      (leftInverse_invFun hf.injective).comp_eq_id]
    exact continuousOn_id
  have cont : ContinuousOn F (Prod.snd ⁻¹' B : Set (I × X)) := by
    have a : ContinuousOn F (Prod.snd ⁻¹' A) :=
      continuous_snd.continuousOn.congr fun z hz => onA z.1 z.2 hz
    have b : ContinuousOn F (Prod.snd ⁻¹' range f) := by
      apply (hf.continuous.comp_continuousOn (continuous_fst.continuousOn.mul
        (inv.comp continuous_snd.continuousOn (fun _ h => h)))).congr
      intro z hz
      exact ite_eq_left hz
    exact a.union_of_isClosed b (closed.preimage continuous_snd)
      (hf.isClosed_range.preimage continuous_snd)
  have lands (t : I) (x : B) : F (t,x.val) ∈ B := by
    rcases x with ⟨x,h|⟨u,rfl⟩⟩
    · exact Or.inl (by change F (t,x) ∈ A; rwa [onA t x h])
    · exact Or.inr (by change F (t,f u) ∈ range f; rw [onEdge]; exact mem_range_self _)
  have atZero (x : B) : F (0,x.val) ∈ A := by
    rcases x with ⟨x,h|⟨u,rfl⟩⟩
    · change F (0,x) ∈ A
      rwa [onA 0 x h]
    · change F (0,f u) ∈ A
      rwa [onEdge,zero_mul]
  have atOne (x : B) : F (1,x.val) = x.val := by
    rcases x with ⟨x,h|⟨u,rfl⟩⟩
    · exact onA 1 x h
    · exact (onEdge 1 u).trans (by rw [one_mul])
  let r : C(B,A) := ⟨fun x => ⟨_,atZero x⟩,Continuous.subtype_mk
    (cont.comp_continuous (f := fun x : B => ((0:I),x.val)) (by fun_prop)
      fun x => x.property) _⟩
  let j : C(A,B) := ⟨Set.inclusion subset_union_left,by fun_prop⟩
  let eqv : ContinuousMap.HomotopyEquiv B A :=
    { toFun := r
      invFun := j
      left_inv := ⟨{
        toFun := fun z => ⟨_,lands z.1 z.2⟩
        continuous_toFun := Continuous.subtype_mk
          (cont.comp_continuous (f := fun z : I × B => (z.1,z.2.val)) (by fun_prop)
            fun z => z.2.property) _
        map_zero_left := fun _ => rfl
        map_one_left := fun x => Subtype.ext (atOne x) }⟩
      right_inv := by
        have eq : r.comp j = ContinuousMap.id A := by
          ext x
          exact onA 0 x x.property
        rw [eq] }
  exact eqv.contractibleSpace_iff.mpr small

-- Rooted coordinates: the root is none, and each other vertex is named
-- by the final edge of its unique reduced path from the root.
structure Rooted (X E : Type*) [TopologicalSpace X] extends GraphCharts X (Option E) E where
  vertex : Option E → X
  label : ∀ v, cell (vertex v) = .inl v
  vertices : ∀ x v, cell x = .inl v → x = vertex v
  edges : ∀ x e, cell x = .inr e → x ∈ range (edge e)
  parent : E → Option E
  start : ∀ e, edge e 0 = vertex (parent e)
  finish : ∀ e, edge e 1 = vertex (some e)
  depth : Option E → ℕ
  closer : ∀ e, depth (parent e) < depth (some e)
  cont : ∀ e, Continuous (edge e)

namespace Rooted
variable (R : Rooted X E)
def block (s : Set E) : Set X := {x | R.cell x = .inl none ∨
    ∃ e ∈ s, R.cell x = .inl (some e) ∨ R.cell x = .inr e}

lemma edgeClosed (e : E) : IsClosedEmbedding (R.edge e) := by
  have diff : R.parent e ≠ some e := fun h => (Nat.ne_of_lt (R.closer e)) (congrArg R.depth h)
  have zero (t) (h : R.edge e t = R.edge e 0) : t = 0 := by
    by_contra ht
    have eq := congrArg R.cell h
    rw [R.start,R.label] at eq
    by_cases h1 : t = 1
    · rw [h1,R.finish,R.label] at eq
      exact diff (Sum.inl.inj eq.symm)
    · rw [R.interior e t ht h1] at eq
      contradiction
  have one (t) (h : R.edge e t = R.edge e 1) : t = 1 := by
    by_contra ht
    have h0 : t ≠ 0 := fun hh => one_ne_zero (zero 1 (h.symm.trans (congrArg _ hh)))
    have eq := congrArg R.cell h
    rw [R.finish,R.label,R.interior e t h0 ht] at eq
    contradiction
  have inj : Injective (R.edge e) := by
    intro t u h
    by_cases t0 : t = 0
    · subst t; exact (zero u h.symm).symm
    by_cases u0 : u = 0
    · subst u; exact zero t h
    by_cases t1 : t = 1
    · subst t; exact (one u h.symm).symm
    by_cases u1 : u = 1
    · subst u; exact one t h
    exact R.embedded e (by simp [t0,t1]) (by simp [u0,u1]) h
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨R.cont e,inj,?_⟩
  · intro A ha
    apply R.closed
    intro k
    by_cases hk : k = e
    · subst k
      rwa [preimage_image_eq _ inj]
    apply Set.Finite.isClosed
    apply ((finite_singleton (1:I)).insert 0).subset
    rintro t ⟨u,_,eq⟩
    by_contra ht
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at ht
    have h := (congrArg R.cell eq).trans (R.interior k t ht.1 ht.2)
    by_cases u0 : u = 0
    · rw [u0,R.start,R.label] at h; contradiction
    by_cases u1 : u = 1
    · rw [u1,R.finish,R.label] at h; contradiction
    rw [R.interior e u u0 u1] at h
    exact hk (Sum.inr.inj h.symm)

def Good (s : Set E) := s.Finite ∧ IsClosed (R.block s) ∧ ContractibleSpace (R.block s)

lemma grow {s : Set E} (hs : R.Good s) (e : E) (base : R.vertex (R.parent e) ∈ R.block s) :
    R.Good (insert e s) := by
  by_cases he : e ∈ s
  · rwa [insert_eq_of_mem he]
  rw [← R.start] at base
  have label (t : I) (ht : t ≠ 0) :
      R.cell (R.edge e t) = .inl (some e) ∨ R.cell (R.edge e t) = .inr e := by
    by_cases h : t = 1
    · left; rw [h,R.finish,R.label]
    exact Or.inr (R.interior e t ht h)
  have alone (t) (h : R.edge e t ∈ R.block s) : t = 0 := by
    by_contra ht
    rcases label t ht with h'|h' <;> simp [block,h',he] at h
  have eq : R.block (insert e s) = R.block s ∪ range (R.edge e) := by
    ext x
    constructor
    · rintro (h|⟨k,hk,h⟩)
      · exact Or.inl (Or.inl h)
      rcases hk with rfl|hk
      · rcases h with h|h
        · exact Or.inr ⟨1,(R.finish _).trans (R.vertices _ _ h).symm⟩
        · exact Or.inr (R.edges _ _ h)
      exact Or.inl (Or.inr ⟨k,hk,h⟩)
    · have sub : R.block s ⊆ R.block (insert e s) := by
        rintro x (h|⟨k,hk,h⟩)
        · exact Or.inl h
        exact Or.inr ⟨k,Or.inr hk,h⟩
      rintro (h|⟨t,rfl⟩)
      · exact sub h
      by_cases ht : t = 0
      · subst t; exact sub base
      exact Or.inr ⟨e,Or.inl rfl,label t ht⟩
  unfold Good
  rw [eq]
  exact ⟨hs.1.insert _,hs.2.1.union (R.edgeClosed e).isClosed_range,
    leaf _ hs.2.1 hs.2.2 _ (R.edgeClosed e) base alone⟩

lemma initial : R.Good ∅ := by
  have eq : R.block ∅ = {R.vertex none} := by
    ext x
    simp only [block,mem_ofPred_eq,notMem_empty,false_and,exists_false,or_false,
      mem_singleton_iff]
    exact ⟨R.vertices x none,fun h => h.symm ▸ R.label none⟩
  unfold Good
  rw [eq]
  exact ⟨finite_empty,selected_closed R.toGraphCharts (injOn_singleton _ _) Subset.rfl,
    inferInstance⟩

lemma extend (v : Option E) {s} (hs : R.Good s) :
    ∃ t, R.Good t ∧ s ⊆ t ∧ R.vertex v ∈ R.block t := by
  cases v with
  | none => exact ⟨s,hs,Subset.rfl,Or.inl (R.label _)⟩
  | some e =>
    obtain ⟨t,ht,sub,hp⟩ := extend (R.parent e) hs
    exact ⟨insert e t,R.grow ht e hp,sub.trans (subset_insert _ _),
      Or.inr ⟨e,Or.inl rfl,Or.inl (R.label _)⟩⟩
termination_by R.depth v
decreasing_by exact R.closer e

lemma hull {L : Set (Option E ⊕ E)} (h : L.Finite) :
    ∃ s, R.Good s ∧ R.cell ⁻¹' L ⊆ R.block s := by
  induction L,h using Set.Finite.induction_on with
  | empty => exact ⟨∅,R.initial,by simp⟩
  | @insert i L _ _ ih =>
    obtain ⟨s,hs,sub⟩ := ih
    let v := Sum.elim id some i
    obtain ⟨t,ht,st,mem⟩ := R.extend v hs
    refine ⟨t,ht,?_⟩
    intro x hx
    rcases hx with eq|hx
    · change R.cell x = i at eq
      cases i with
      | inl a => rw [R.vertices x a eq]; exact mem
      | inr e =>
        change R.vertex (some e) ∈ R.block t at mem
        simp [block,R.label] at mem
        exact Or.inr ⟨e,mem,Or.inr eq⟩
    · rcases sub hx with h|⟨e,he,h⟩
      · exact Or.inl h
      exact Or.inr ⟨e,st he,h⟩

include R in
/-- top.coverings.tree.proof (b) in rooted coordinates. Finite path hulls
contract by removing terminal intervals, so even based loops contract. -/
theorem simplyConnected : SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · refine ⟨⟨R.vertex none⟩,fun x y => ?_⟩
    obtain ⟨s,hs,h⟩ := R.hull ((finite_singleton (R.cell y)).insert (R.cell x))
    have := hs.2.2
    have pc : IsPathConnected (R.block s) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    exact (pc.joinedIn x (h (Or.inl rfl)) y (h (Or.inr rfl))).joined
  · intro x γ
    obtain ⟨s,hs,h⟩ := R.hull (loop_cells R.toGraphCharts γ)
    have := hs.2.2
    have sc : IsSimplyConnected (R.block s) := inferInstanceAs (SimplyConnectedSpace (R.block s))
    obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp sc).2
      x γ (fun t => h (mem_image_of_mem _ (mem_range_self t)))
    exact ⟨F⟩
end Rooted
end
end Arche.Lessons.Coverings.Tree
