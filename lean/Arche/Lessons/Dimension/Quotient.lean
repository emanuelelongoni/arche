import Mathlib

open Module Submodule
namespace Arche.Lessons.Dimension.Quotient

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

variable [FiniteDimensional K V]

private lemma finiteSet {B : Set V} (h : LinearIndepOn K id B) : B.Finite :=
  Set.finite_coe_iff.mp h.finite

/-- lin.dimension.quotient.proof-by-an-extended-basis -/
theorem byBasis (W : Submodule K V) :
    finrank K (V ⧸ W) = finrank K V - finrank K W := by
  obtain ⟨B,hB,eB⟩ := basisSet W
  obtain ⟨A,d,h,e⟩ := extendSet hB ⊤ (fun _ _ => mem_top)
  -- The old part maps to zero, so the new classes span.
  have sp : span K (W.mkQ '' A) = ⊤ := by
    rw [← map_span, map_mkQ_eq_top, ← eB, ← span_union, e]
  -- A combination mapping to zero belongs to both spans.
  have li : LinearIndepOn K W.mkQ A := by
    apply (h.mono Set.subset_union_right).map
    have ds := disjoint_span_of_linearIndepOn_id_union d h
    simpa [eB] using ds.symm
  have count := finrank_span_set_eq_ncard li.id_image
  rw [sp, li.injOn.ncard_image] at count
  have total := finrank_span_set_eq_ncard h
  rw [e, Set.ncard_union_eq d (finiteSet hB) (finiteSet (h.mono Set.subset_union_right))] at total
  have old := finrank_span_set_eq_ncard hB
  rw [eB] at old
  simp at count total
  omega

/-- lin.dimension.quotient.proof-by-the-projection -/
theorem byProjection (W : Submodule K V) :
    finrank K (V ⧸ W) = finrank K V - finrank K W := by
  have onto := LinearMap.range_eq_top.mpr W.mkQ_surjective
  have ker := W.ker_mkQ
  have rank := W.mkQ.finrank_range_add_finrank_ker
  rw [onto, ker] at rank
  simp at rank
  omega

/-- lin.dimension.injective-iff-surjective.proof -/
theorem threeWays {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (T : V →ₗ[K] E) (dim : finrank K V = finrank K E) :
    (Function.Injective T ↔ Function.Surjective T) ∧
    (Function.Surjective T ↔ Function.Bijective T) := by
  have inj : Function.Injective T ↔ finrank K (LinearMap.ker T) = 0 := by
    rw [Submodule.finrank_eq_zero]
    constructor
    · exact LinearMap.ker_eq_bot.mpr
    · intro h x y eq
      have m : x - y ∈ LinearMap.ker T := by simp [LinearMap.mem_ker, eq]
      rw [h] at m
      exact sub_eq_zero.mp m
  have sur : Function.Surjective T ↔ finrank K (LinearMap.range T) = finrank K E := by
    rw [← LinearMap.range_eq_top]
    refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    obtain ⟨B,hB,eB⟩ := basisSet (LinearMap.range T)
    have sub := Set.subset_univ B
    have li := hB.linearIndepOn_extend sub
    have e : span K (hB.extend sub) = ⊤ := by rw [hB.span_extend_eq_span, span_univ]
    have same := Set.eq_of_subset_of_ncard_le (hB.subset_extend sub) (by
      rw [← finrank_span_set_eq_ncard li, ← finrank_span_set_eq_ncard hB, e, eB, h]
      simp) (finiteSet li)
    exact eB.symm.trans ((congrArg (span K) same).trans e)
  have rank := T.finrank_range_add_finrank_ker
  have iff' : Function.Injective T ↔ Function.Surjective T := by rw [inj, sur]; omega
  exact ⟨iff', ⟨fun s => ⟨iff'.mpr s, s⟩, fun b => b.2⟩⟩
end Arche.Lessons.Dimension.Quotient
