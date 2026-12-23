import Mathlib

open Module Submodule
namespace Arche.Lessons.Dimension.Sums

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma basisSet (W : Submodule K V) :
    ∃ B : Set V, LinearIndepOn K id B ∧ span K B = W := by
  have h := linearIndepOn_empty K (id : V → V)
  have e := Set.empty_subset (W : Set V)
  exact ⟨_, h.linearIndepOn_extend e, (h.span_extend_eq_span e).trans (span_eq W)⟩

private lemma extendSet {B : Set V} (h : LinearIndepOn K id B)
    (U : Submodule K V) (e : B ⊆ U) :
    ∃ A : Set V, Disjoint B A ∧ LinearIndepOn K id (B ∪ A) ∧ span K (B ∪ A) = U := by
  refine ⟨h.extend e \ B, Set.disjoint_sdiff_right, ?_⟩
  rw [Set.union_sdiff_self, Set.union_eq_self_of_subset_left (h.subset_extend e)]
  exact ⟨h.linearIndepOn_extend e, (h.span_extend_eq_span e).trans (span_eq U)⟩

private lemma finitePart {B : Set V} (h : LinearIndepOn K id B)
    {U : Submodule K V} [FiniteDimensional K U] (e : span K B = U) : B.Finite := by
  have sub : B ⊆ U := span_le.mp e.le
  exact Set.finite_coe_iff.mp (LinearIndependent.codRestrict h U (fun x => sub x.property)).finite

def formula (U W : Submodule K V) : Prop :=
  FiniteDimensional K ↥(U ⊔ W) ∧ FiniteDimensional K ↥(U ⊓ W) ∧
  finrank K ↥(U ⊔ W) + finrank K ↥(U ⊓ W) = finrank K U + finrank K W

section
variable (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W]

/-- lin.dimension.grassmann.proof-by-a-common-basis -/
theorem common : formula U W := by
  obtain ⟨B,hB,eB⟩ := basisSet (U ⊓ W)
  obtain ⟨A,dA,hA,eA⟩ := extendSet hB U (span_le.mp (eB.le.trans inf_le_left))
  obtain ⟨C,dC,hC,eC⟩ := extendSet hB W (span_le.mp (eB.le.trans inf_le_right))
  have sub : span K C ≤ W := (span_mono Set.subset_union_right).trans eC.le
  have sp : span K ((B ∪ A) ∪ C) = U ⊔ W := by
    rw [span_union, eA, ← eC, span_union, ← sup_assoc, eB, sup_inf_self]
  -- The C-part of a relation belongs to the common span.
  have ds : Disjoint (span K (B ∪ A)) (span K C) := by
    rw [eA]
    refine disjoint_def.mpr fun x hx hc => ?_
    have hb : x ∈ span K B := eB.symm ▸ (show x ∈ U ⊓ W from ⟨hx, sub hc⟩)
    exact disjoint_def.mp (disjoint_span_of_linearIndepOn_id_union dC hC) x hb hc
  have li := hA.id_union (hC.mono Set.subset_union_right) ds
  have dj : Disjoint (B ∪ A) C := by
    refine Set.disjoint_left.mpr fun x hx hc => ?_
    exact li.ne_zero (Or.inl hx) (disjoint_def.mp ds x (subset_span hx) (subset_span hc))
  have f := finitePart hA eA
  have g := finitePart hC eC
  have a := finrank_span_set_eq_ncard hA
  have b := finrank_span_set_eq_ncard hB
  have c := finrank_span_set_eq_ncard hC
  have t := finrank_span_set_eq_ncard li
  rw [eA] at a
  rw [eB] at b
  rw [eC, Set.ncard_union_eq dC (g.subset Set.subset_union_left)
    (g.subset Set.subset_union_right)] at c
  rw [sp, Set.ncard_union_eq dj f (g.subset Set.subset_union_right)] at t
  exact ⟨inferInstance, inferInstance, by omega⟩

private lemma quotientCount {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (S : Submodule K E) :
    finrank K (E ⧸ S) + finrank K S = finrank K E := by
  have h := S.mkQ.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr S.mkQ_surjective, S.ker_mkQ, finrank_top] at h

/-- lin.dimension.grassmann.proof-by-an-isomorphism -/
theorem iso : formula U W := by
  let S := U ⊔ W
  let P := W.comap S.subtype
  let i : U →ₗ[K] S := inclusion le_sup_left
  let f := P.mkQ.comp i
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    obtain ⟨u,hu,w,hw,e⟩ := mem_sup.mp x.property
    refine ⟨⟨u,hu⟩, sub_eq_zero.mp ?_⟩
    change P.mkQ (i ⟨u,hu⟩) - P.mkQ x = 0
    rw [← map_sub, ← LinearMap.mem_ker, ker_mkQ]
    change u - x.val ∈ W
    rw [← e, sub_add_cancel_left]
    exact W.neg_mem hw
  have ker : LinearMap.ker f = W.comap U.subtype := by
    ext x
    change P.mkQ (i x) = 0 ↔ _
    rw [← LinearMap.mem_ker, ker_mkQ]
    rfl
  have eq := (f.quotKerEquivOfSurjective onto).finrank_eq
  have a := quotientCount (LinearMap.ker f)
  have b := quotientCount P
  have d := finrank_map_subtype_eq U (W.comap U.subtype)
  rw [map_comap_subtype, ← ker] at d
  have e := finrank_map_subtype_eq S P
  rw [show P = W.comap S.subtype from rfl, map_comap_subtype,
    inf_eq_right.mpr (show W ≤ S from le_sup_right)] at e
  change finrank K W = finrank K P at e
  refine ⟨inferInstance, inferInstance, ?_⟩
  change finrank K S + _ = _
  omega

/-- lin.dimension.grassmann.proof-by-the-map-of-pairs -/
theorem pairs : formula U W := by
  have prod := finrank_eq_card_basis ((finBasis K U).prod (finBasis K W))
  simp only [Fintype.card_sum, Fintype.card_fin] at prod
  let f := U.subtype.coprod W.subtype
  have onto : LinearMap.range f = U ⊔ W := by simp [f, LinearMap.range_coprod]
  let g : ↥(U ⊓ W) →ₗ[K] U × W :=
    (inclusion inf_le_left).prod (-(inclusion inf_le_right))
  have inj : Function.Injective g := fun _ _ h => Subtype.ext
    (congrArg (fun z : U × W => z.1.val) h)
  have ker : LinearMap.range g = LinearMap.ker f := by
    ext ⟨u,w⟩
    constructor
    · rintro ⟨x,h⟩
      rw [← h]
      change x.val + -x.val = 0
      simp
    · intro h
      change u.val + w.val = 0 at h
      have e := eq_neg_of_add_eq_zero_left h
      have hw : u.val ∈ W := e.symm ▸ W.neg_mem w.property
      exact ⟨⟨u.val,u.property,hw⟩, Prod.ext rfl (Subtype.ext
        (show -u.val = w.val by rw [e, neg_neg]))⟩
  have eq := (LinearEquiv.ofInjective g inj).finrank_eq
  have rank := f.finrank_range_add_finrank_ker
  rw [ker] at eq
  rw [onto, ← eq, prod] at rank
  exact ⟨inferInstance, inferInstance, rank⟩
end

/-- lin.dimension.false-three-subspaces.witness -/
theorem threeLines (K : Type*) [Field K] :
    let U := K ∙ ((1,0) : K × K)
    let L := K ∙ ((0,1) : K × K)
    let W := K ∙ ((1,1) : K × K)
    finrank K ↥(U ⊔ L ⊔ W) = 2 ∧
    finrank K U + finrank K L + finrank K W - finrank K ↥(U ⊓ L) -
      finrank K ↥(U ⊓ W) - finrank K ↥(L ⊓ W) + finrank K ↥(U ⊓ L ⊓ W) = 3 ∧
    W ⊓ (U ⊔ L) = W ∧ (W ⊓ U) ⊔ (W ⊓ L) = ⊥ ∧ W ≠ ⊥ := by
  intro U L W
  have a : U ⊓ L = ⊥ := disjoint_iff.mp (disjoint_span_singleton.mpr (by
    simp [U, mem_span_singleton, Prod.ext_iff]))
  have b : U ⊓ W = ⊥ := disjoint_iff.mp (disjoint_span_singleton.mpr (by
    simp [U, mem_span_singleton, Prod.ext_iff]))
  have c : L ⊓ W = ⊥ := disjoint_iff.mp (disjoint_span_singleton.mpr (by
    simp [L, mem_span_singleton, Prod.ext_iff]))
  have u : finrank K U = 1 := finrank_span_singleton (by simp)
  have l : finrank K L = 1 := finrank_span_singleton (by simp)
  have w : finrank K W = 1 := finrank_span_singleton (by simp)
  have full : U ⊔ L = ⊤ := by
    refine eq_top_iff.mpr fun x _ => mem_sup.mpr ?_
    exact ⟨(x.1,0), mem_span_singleton.mpr ⟨x.1, by simp⟩,
      (0,x.2), mem_span_singleton.mpr ⟨x.2, by simp⟩, by simp⟩
  have nz : W ≠ ⊥ := fun h => by rw [h] at w; simp at w
  rw [full, a, b, c, bot_inf_eq, top_sup_eq, finrank_top, finrank_prod, u, l, w]
  simp [inf_comm W U, inf_comm W L,b,c,nz]

variable [FiniteDimensional K V]

private lemma lower (U H : Submodule K V) (h : finrank K H = finrank K V - 1) :
    finrank K U ≤ finrank K ↥(U ⊓ H) + 1 := by
  have e := (common U H).2.2
  have bound := (U ⊔ H).finrank_le
  omega

/-- x.lin.dimension.planes.solution, part (a). -/
theorem many {k : ℕ} (H : Fin k → Submodule K V)
    (h : ∀ i, finrank K (H i) = finrank K V - 1) :
    finrank K V - k ≤ finrank K ↥(⨅ i, H i) := by
  have step (s : Finset (Fin k)) :
      finrank K V ≤ finrank K ↥(s.inf H) + s.card := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty, finrank_top]; simp
    | @insert i s hi ih =>
      rw [Finset.inf_insert, inf_comm, Finset.card_insert_of_notMem hi]
      have := lower (s.inf H) (H i) (h i)
      omega
  have := step Finset.univ
  have e : Finset.univ.inf H = ⨅ i, H i := by simp [Finset.inf_eq_iInf]
  rw [e, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- x.lin.dimension.planes.solution, part (b), grouping coordinates in pairs. -/
theorem four :
    (∀ U H : Submodule K V, finrank K V = 4 → finrank K U = 3 → finrank K H = 3 →
      2 ≤ finrank K ↥(U ⊓ H)) ∧
    ∃ U H : Submodule K ((K × K) × (K × K)),
      finrank K U = 2 ∧ finrank K H = 2 ∧ U ⊓ H = ⊥ := by
  constructor
  · intro U H n u h
    have := lower U H (by omega)
    omega
  · let i := LinearMap.inr K (K × K) (K × K)
    let j := LinearMap.inl K (K × K) (K × K)
    refine ⟨LinearMap.range i, LinearMap.range j, ?_, ?_, disjoint_iff.mp ?_⟩
    · rw [← (LinearEquiv.ofInjective i (fun _ _ h => congrArg Prod.snd h)).finrank_eq]
      simp [finrank_prod]
    · rw [← (LinearEquiv.ofInjective j (fun _ _ h => congrArg Prod.fst h)).finrank_eq]
      simp [finrank_prod]
    · refine disjoint_def.mpr ?_
      rintro x ⟨a,rfl⟩ ⟨b,e⟩
      have ha : 0 = a := congrArg Prod.snd e
      rw [← ha, map_zero]

/-- x.lin.dimension.planes.solution, both parts. -/
theorem planes {k : ℕ} (H : Fin k → Submodule K V)
    (h : ∀ i, finrank K (H i) = finrank K V - 1) :
    finrank K V - k ≤ finrank K ↥(⨅ i, H i) ∧
    (∀ U P : Submodule K V, finrank K V = 4 → finrank K U = 3 → finrank K P = 3 →
      2 ≤ finrank K ↥(U ⊓ P)) ∧
    ∃ U P : Submodule K ((K × K) × (K × K)),
      finrank K U = 2 ∧ finrank K P = 2 ∧ U ⊓ P = ⊥ :=
  ⟨many H h,four⟩

end Arche.Lessons.Dimension.Sums
