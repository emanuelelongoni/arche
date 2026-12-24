import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Semisimple

open Module LinearMap Submodule
noncomputable section

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
def SumSimple := sSup {S : Submodule R M | IsAtom S} = ⊤
def Direct := ∃ s : Set (Submodule R M), sSupIndep s ∧ sSup s = ⊤ ∧ ∀ S ∈ s, IsAtom S
variable {R M}

private theorem extend (h : SumSimple R M) (N : Submodule R M) :
    ∃ s : Set (Submodule R M), sSupIndep s ∧ IsCompl N (sSup s) ∧ ∀ S ∈ s, IsAtom S := by
  let good := {s : Set (Submodule R M) |
    sSupIndep s ∧ Disjoint N (sSup s) ∧ ∀ S ∈ s, IsAtom S}
  have chain : ∀ c ⊆ good, IsChain (· ⊆ ·) c → ∃ s ∈ good, ∀ t ∈ c, t ⊆ s := by
    intro c sub hc
    refine ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed hc.directedOn (fun s hs => (sub hs).1),
      ?_,fun a ⟨s,hs,ha⟩ => (sub hs).2.2 a ha⟩,fun _ => Set.subset_sUnion_of_mem⟩
    rw [sSup_sUnion,← sSup_image,DirectedOn.disjoint_sSup_right]
    · rintro _ ⟨s,hs,rfl⟩
      exact (sub hs).2.1
    · rw [directedOn_image]
      exact hc.directedOn.mono @fun s t => sSup_le_sSup
  have max := zorn_subset good chain
  simp_rw [maximal_subset_iff] at max
  obtain ⟨s,⟨ind,dis,atoms⟩,maximal⟩ := max
  refine ⟨s,ind,⟨dis,codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩,atoms⟩
  unfold SumSimple at h
  rw [← h]
  apply sSup_le
  intro a ha
  change IsAtom a at ha
  by_contra hn
  have away : Disjoint a (N ⊔ sSup s) := by
    rw [disjoint_iff]
    exact (ha.le_iff.mp inf_le_left).resolve_right (fun e => hn (inf_eq_left.mp e))
  have small := away.mono_right (show sSup s ≤ N ⊔ sSup s from le_sup_right)
  have larger : s ∪ {a} ∈ good := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rcases eq_or_ne x a with rfl | ne
      · simp only [Set.union_singleton,Set.insert_sdiff_of_mem,Set.mem_singleton_iff]
        exact small.mono_right (sSup_le_sSup Set.sdiff_subset)
      have xs := hx.resolve_right ne
      rw [Set.union_singleton,Set.insert_sdiff_of_notMem s (by exact Ne.symm ne : a ∉ ({x} : Set _)),
        ← Set.union_singleton,sSup_union,sSup_singleton]
      apply (ind xs).disjoint_sup_right_of_disjoint_sup_left (small.mono_right _).symm
      rw [← sSup_insert,Set.insert_sdiff_singleton,Set.insert_eq_of_mem xs]
    · rw [sSup_union,sSup_singleton]
      exact dis.disjoint_sup_right_of_disjoint_sup_left away.symm
    · rintro x (hx | hx)
      · exact atoms x hx
      · exact (show x = a from hx) ▸ ha
  apply hn
  apply le_sup_of_le_right
  apply le_sSup
  rw [maximal larger Set.subset_union_left]
  exact Set.mem_union_right _ (Set.mem_singleton _)

private theorem summed (h : IsSemisimpleModule R M) : SumSimple R M := by
  let N := sSup {S : Submodule R M | IsAtom S}
  obtain ⟨C,hC⟩ := exists_isCompl N
  suffices C = ⊥ by
    have e := hC.sup_eq_top
    rw [this,sup_bot_eq] at e
    exact e
  by_contra ne
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let X := span R {x}
  have : Nontrivial X := ⟨⟨⟨x,mem_span_singleton_self x⟩,0,fun e => nz (congrArg Subtype.val e)⟩⟩
  have : Module.Finite R X := Module.Finite.span_singleton R x
  -- In a cyclic module, proper submodules are exactly those missing the generator.
  obtain ⟨L,hl,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R X)).resolve_left bot_ne_top
  obtain ⟨P,hP⟩ := exists_isCompl (L.map X.subtype)
  have split : IsCompl L (P.comap X.subtype) := by
    have e := isCompl_comap_subtype_of_isCompl_of_le hP (X.map_subtype_le L)
    rwa [comap_map_eq_of_injective X.subtype_injective] at e
  let S := P.comap X.subtype
  have : IsSimpleModule R (X ⧸ L) := isSimpleModule_iff_isCoatom.mpr hl
  have : IsSimpleModule R S := IsSimpleModule.congr (L.quotientEquivOfIsCompl S split).symm
  have atom : IsAtom (S.map X.subtype) := isSimpleModule_iff_isAtom.mp
    (IsSimpleModule.congr (S.equivMapOfInjective _ X.subtype_injective).symm)
  have inN : S.map X.subtype ≤ N := le_sSup atom
  have inC : S.map X.subtype ≤ C := (X.map_subtype_le S).trans (span_le.mpr (Set.singleton_subset_iff.mpr hx))
  exact atom.ne_bot (eq_bot_iff.mpr ((le_inf inN inC).trans hC.disjoint.le_bot))

private theorem imageSum {W : Type*} [AddCommGroup W] [Module R W]
    (h : SumSimple R M) (f : M →ₗ[R] W) (hf : Function.Surjective f) : SumSimple R W := by
  let B := sSup {S : Submodule R W | IsAtom S}
  have cover : (⊤ : Submodule R M) ≤ B.comap f := by
    unfold SumSimple at h
    rw [← h]
    apply sSup_le
    intro S hs
    apply map_le_iff_le_comap.mp
    rcases eq_or_ne (S.map f) ⊥ with e|ne
    · rw [e]; exact bot_le
    apply le_sSup
    refine show IsAtom (S.map f) from ⟨ne,fun T lt => ?_⟩
    have strict : S ⊓ T.comap f < S := lt_of_le_not_ge inf_le_left
      (fun he => lt.not_ge (map_le_iff_le_comap.mpr (he.trans inf_le_right)))
    have e := (show IsAtom S from hs).2 _ strict
    apply eq_bot_iff.mpr
    intro t ht
    obtain ⟨x,hx,rfl⟩ := lt.le ht
    have z : x ∈ S ⊓ T.comap f := ⟨hx,ht⟩
    rw [e] at z
    exact (congrArg f (show x = 0 from z)).trans (map_zero f)
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨x,rfl⟩ := hf w
  exact cover (mem_top (x := x))

/-- ring.noncomm.semisimple.proof, equivalences and inheritance. -/
theorem equivalences (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    (SumSimple R M ↔ Direct R M) ∧ (SumSimple R M ↔ IsSemisimpleModule R M) ∧
    (IsSemisimpleModule R M → ∀ N : Submodule R M,
      IsSemisimpleModule R N ∧ IsSemisimpleModule R (M ⧸ N)) := by
  have split (h : SumSimple R M) : IsSemisimpleModule R M := by
    refine { exists_isCompl := fun N => ?_ }
    obtain ⟨s,_,hc,_⟩ := extend h N
    exact ⟨_,hc⟩
  refine ⟨⟨fun h => ?_,?_⟩,⟨split,summed⟩,?_⟩
  · obtain ⟨s,hi,hc,ha⟩ := extend h ⊥
    exact ⟨s,hi,by simpa using hc.sup_eq_top,ha⟩
  · rintro ⟨s,_,he,ha⟩
    exact eq_top_iff.mpr (he ▸ (sSup_le_sSup (show s ⊆ {S | IsAtom S} from fun S => ha S)))
  · intro h N
    have quot (C : Submodule R M) := imageSum (summed h) C.mkQ C.mkQ_surjective
    obtain ⟨C,hc⟩ := exists_isCompl N
    have sub := imageSum (quot C) (C.quotientEquivOfIsCompl N hc.symm).toLinearMap
      (C.quotientEquivOfIsCompl N hc.symm).surjective
    constructor
    · refine { exists_isCompl := fun P => ?_ }
      obtain ⟨_,_,e,_⟩ := extend sub P
      exact ⟨_,e⟩
    · refine { exists_isCompl := fun P => ?_ }
      obtain ⟨_,_,e,_⟩ := extend (quot N) P
      exact ⟨_,e⟩

end
end Arche.Lessons.NoncommutativeRings.Semisimple
