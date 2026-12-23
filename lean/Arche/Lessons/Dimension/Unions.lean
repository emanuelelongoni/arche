import Mathlib

open Module Submodule
namespace Arche.Lessons.Dimension.Unions

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {k : ℕ}

private lemma outside (U : Submodule K V) (h : U ≠ ⊤) : ∃ x, x ∉ U := by
  by_contra! e
  exact h (eq_top_iff.mpr fun x _ => e x)

/-- lin.dimension.union.proof-along-a-line -/
theorem line [Infinite K] (U : Fin k → Submodule K V) (h : ∀ i, U i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ U i := by
  classical
  by_contra! cover
  let covers := fun s : Finset (Fin k) => ∀ x : V, ∃ i ∈ s, x ∈ U i
  have ex : ∃ n, ∃ s, covers s ∧ s.card = n := by
    refine ⟨_, Finset.univ, ?_, rfl⟩
    simpa [covers] using cover
  obtain ⟨s,hs,sz⟩ := Nat.find_spec ex
  obtain ⟨i,hi,_⟩ := hs 0
  have minimal : ¬ covers (s.erase i) := by
    intro he
    exact (Nat.find_min ex (sz ▸ Finset.card_erase_lt_of_mem hi)) ⟨_,he,rfl⟩
  unfold covers at minimal
  push Not at minimal
  obtain ⟨u,hu⟩ := minimal
  have ui : u ∈ U i := by
    obtain ⟨j,hj,huj⟩ := hs u
    by_cases e : j = i
    · exact e ▸ huj
    · exact (hu j (Finset.mem_erase.mpr ⟨e,hj⟩) huj).elim
  obtain ⟨w,hw⟩ := outside _ (h i)
  have avoid (t : K) : w + t • u ∉ U i := by
    intro m
    exact hw (by simpa using (U i).sub_mem m ((U i).smul_mem t ui))
  choose j hj hm using fun t : K => hs (w + t • u)
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite j
  have ja : j a ≠ i := fun e => avoid a (e ▸ hm a)
  have mb : w + b • u ∈ U (j a) := eq.symm ▸ hm b
  have diff : (a-b) • u ∈ U (j a) := by
    rw [sub_smul]
    simpa using (U (j a)).sub_mem (hm a) mb
  exact hu _ (Finset.mem_erase.mpr ⟨ja,hj a⟩)
    (by simpa [smul_smul, sub_ne_zero.mpr ne] using (U (j a)).smul_mem (a-b)⁻¹ diff)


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
private lemma split (W : Submodule K V) : ∃ C : Submodule K V, IsCompl W C := by
  obtain ⟨B,hB,eB⟩ := basisSet W
  obtain ⟨A,d,h,e⟩ := extendSet hB ⊤ (fun _ _ => mem_top)
  have full : W ⊔ span K A = ⊤ := by rw [← eB, ← span_union, e]
  have zero := disjoint_span_of_linearIndepOn_id_union d h
  rw [eB] at zero
  exact ⟨_, zero, codisjoint_iff.mpr full⟩

private lemma functional (U : Submodule K V) (h : U ≠ ⊤) :
    ∃ (v : V) (f : V →ₗ[K] K), (∀ x ∈ U, f x = 0) ∧ f v ≠ 0 := by
  obtain ⟨v,hv⟩ := outside _ h
  have nz : v ≠ 0 := fun e => hv (e.symm ▸ U.zero_mem)
  let L := K ∙ v
  have d : Disjoint U L := (disjoint_span_singleton' nz).mpr hv
  obtain ⟨C,hC⟩ := split (U ⊔ L)
  have hL : IsCompl L (U ⊔ C) := by
    constructor
    · refine disjoint_def.mpr fun x hx m => ?_
      obtain ⟨u,hu,c,hc,e⟩ := mem_sup.mp m
      have z : c = 0 := by
        apply disjoint_def.mp hC.disjoint c _ hc
        rw [show c = x - u by rw [← e]; abel]
        exact sub_mem (Submodule.mem_sup_right hx) (Submodule.mem_sup_left hu)
      exact disjoint_def.mp d x (by simpa [z] using e ▸ (show u+c ∈ U by simpa [z])) hx
    · rw [codisjoint_iff, ← sup_assoc, sup_comm L U, hC.sup_eq_top]
  let e := LinearEquiv.toSpanNonzeroSingleton K V v nz
  let p := L.projectionOnto _ hL
  refine ⟨v,e.symm.toLinearMap.comp p, ?_, ?_⟩
  · intro x hx
    have z : p x = 0 := (projectionOnto_apply_eq_zero_iff hL).mpr (Submodule.mem_sup_left hx)
    simp [z]
  · intro eq
    have z : p v = 0 := e.symm.injective (eq.trans (map_zero _).symm)
    exact nz (disjoint_def.mp hL.disjoint v (mem_span_singleton_self v)
      ((projectionOnto_apply_eq_zero_iff hL).mp z))

open Polynomial

/-- lin.dimension.union.proof-by-a-polynomial, including the finite exception bound. -/
theorem exceptional (U : Fin k → Submodule K V) (h : ∀ i, U i ≠ ⊤) :
    ∃ (curve : K → V) (bad : Finset K), bad.card ≤ k * (k-1) ∧
      ∀ t ∉ bad, ∀ i, curve t ∉ U i := by
  classical
  choose v f van nz using fun i => functional _ (h i)
  let curve := fun t : K => ∑ j : Fin k, t ^ j.val • v j
  let p := fun i => ∑ j : Fin k, monomial j.val (f i (v j))
  have ev (i) (t : K) : (p i).eval t = f i (curve t) := by
    simp [p,curve,eval_finsetSum,eval_monomial,smul_eq_mul,mul_comm]
  have coeff (i j : Fin k) : (p i).coeff j.val = f i (v j) := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · exact coeff_monomial_same _ _
    · intro a _ ha
      rw [coeff_monomial_apply, ite_eq_right (mt Fin.ext ha.symm)]
    · simp
  have nonzero (i) : p i ≠ 0 := fun e => nz i (by rw [← coeff i i,e,coeff_zero])
  have deg (i) : (p i).natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (by omega)
  let roots := fun i => (p i).roots.toFinset
  have bound := Finset.card_biUnion_le_card_mul Finset.univ roots (k-1)
    (fun i _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg i)))
  refine ⟨curve,Finset.univ.biUnion roots,by simpa using bound,?_⟩
  intro t ht i m
  apply ht
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr
    ((mem_roots (nonzero i)).mpr (show (p i).eval t = 0 by rw [ev,van i _ m]))⟩

/-- lin.dimension.union.proof-by-a-polynomial -/
theorem polynomial [Infinite K] (U : Fin k → Submodule K V) (h : ∀ i, U i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ U i := by
  obtain ⟨curve,bad,_,good⟩ := exceptional U h
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
  exact ⟨curve t,good t ht⟩

end Arche.Lessons.Dimension.Unions
