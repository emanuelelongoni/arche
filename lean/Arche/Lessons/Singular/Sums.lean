import Mathlib
import Arche.Lessons.Singular.Local

/-! The homology of a disjoint union of open pieces is the direct sum of the homologies of the
pieces (top.cells.homology.proof, Step 1). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Sums
open Pairs Chains Function Topology
open Arche.Lessons.Singular.Homotopy (mapRel_comp mapRel_id partA)
open Arche.Lessons.Singular.Small (cls_congr)
variable {R : Type} [CommRing R]

/-- A deformation of `W` that moves `N` into `A` and keeps `A` and `N`: the pairs `(W,A)` and
`(W,N)` have the same homology. -/
lemma collapse {W : Type} [TopologicalSpace W] {A N : Set W} (h : A ⊆ N) {g : C(W,W)}
    (F : g.Homotopy (ContinuousMap.id W)) (hA : ∀ t, ∀ a ∈ A, F (t,a) ∈ A)
    (hN : ∀ t, ∀ a ∈ N, F (t,a) ∈ N) (hg : Set.MapsTo g N A) (k : ℕ) :
    Bijective (mapRel R (ContinuousMap.id W) (A := A) (B := N) h k) := by
  have h' : Set.MapsTo (ContinuousMap.id W) A N := h
  refine bijective_iff_has_inverse.mpr ⟨mapRel R g hg k,fun x => ?_,fun x => ?_⟩
  · have e : mapRel R g (hg.mono_left h) k x = mapRel R (ContinuousMap.id W) (Set.mapsTo_id A) k x := by
      rw [partA F hA (hg.mono_left h) (Set.mapsTo_id A)]
    rw [mapRel_id] at e
    refine Eq.trans ?_ e
    exact (mapRel_comp _ _ hg h' k x)
  · have e : mapRel R g (hg.mono_right h) k x = mapRel R (ContinuousMap.id W) (Set.mapsTo_id N) k x := by
      rw [partA F hN (hg.mono_right h) (Set.mapsTo_id N)]
    rw [mapRel_id] at e
    refine Eq.trans ?_ e
    exact (mapRel_comp _ _ h' hg k x)

section sum
variable {U P J : Type} [TopologicalSpace U] [TopologicalSpace P] (j : J → C(P,U))
  (emb : ∀ e, IsOpenEmbedding (j e)) (cov : ∀ x, ∃ e z, j e z = x)
  (dis : ∀ e e' z z', j e z = j e' z' → e = e') {N : Set U} {M : Set P}
  (hM : ∀ e z, j e z ∈ N ↔ z ∈ M)

include emb cov dis in
/-- A simplex is connected, so it lies in one piece. -/
lemma lift {k : ℕ} (σ : C(Δ (k+1),U)) : ∃ e τ, σ = (j e).comp τ := by
  obtain ⟨e,z,hz⟩ := cov (σ (corner 0))
  have conn : IsPreconnected (Set.univ : Set (Δ (k+1))) := by
    have : PreconnectedSpace (Δ (k+1)) :=
      Subtype.preconnectedSpace (convex_splx (k+1)).isPreconnected
    exact isPreconnected_univ
  have op : IsClopen (Set.range (j e)) := by
    refine ⟨⟨?_⟩,(emb e).isOpen_range⟩
    have : (Set.range (j e))ᶜ = ⋃ e' ∈ {e' | e' ≠ e}, Set.range (j e') := by
      ext x
      simp only [Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
      constructor
      · intro h
        obtain ⟨e',z,rfl⟩ := cov x
        exact ⟨e',fun q => h (q ▸ ⟨z,rfl⟩),z,rfl⟩
      · rintro ⟨e',h,z,rfl⟩ ⟨z',h'⟩
        exact h (dis _ _ _ _ h').symm
    rw [this]
    exact isOpen_biUnion fun e' _ => (emb e').isOpen_range
  have all : ∀ t, σ t ∈ Set.range (j e) := fun t =>
    conn.subset_isClopen (op.preimage σ.continuous) ⟨corner 0,trivial,z,hz⟩ (Set.mem_univ t)
  choose f hf using all
  refine ⟨e,⟨f,(emb e).isInducing.continuous_iff.mpr ?_⟩,?_⟩
  · exact σ.continuous.congr fun t => (hf t).symm
  · ext1 t; exact (hf t).symm

include emb in
lemma comp_inj (e : J) (k : ℕ) : Injective fun τ : C(Δ k,P) => (j e).comp τ := fun τ τ' h => by
  ext1 t; exact (emb e).injective (DFunLike.congr_fun h t)

variable (R) in
/-- The part of a chain in one piece. -/
def part (e : J) (k : ℕ) : (C(Δ k,U) →₀ R) →ₗ[R] (C(Δ k,P) →₀ R) :=
  Finsupp.lcomapDomain (fun τ => (j e).comp τ) (comp_inj j emb e k)

lemma part_same (e : J) (k : ℕ) (y : C(Δ k,P) →₀ R) : part R j emb e k (psh R (j e) k y) = y := by
  refine hom_ext (f := part R j emb e k ∘ₗ psh R (j e) k) (g := LinearMap.id) (fun τ => ?_) y
  ext τ'
  change psh R (j e) k (Finsupp.single τ 1) ((j e).comp τ') = Finsupp.single τ 1 τ'
  classical
  rw [psh_single,Finsupp.single_apply,Finsupp.single_apply]
  exact if_congr (comp_inj j emb e k).eq_iff rfl rfl

include dis in
lemma part_other {e e' : J} (h : e ≠ e') (k : ℕ) (y : C(Δ (k+1),P) →₀ R) :
    part R j emb e (k+1) (psh R (j e') (k+1) y) = 0 := by
  refine hom_ext (f := part R j emb e (k+1) ∘ₗ psh R (j e') (k+1)) (g := 0) (fun τ => ?_) y
  ext τ'
  change psh R (j e') (k+1) (Finsupp.single τ 1) ((j e).comp τ') = 0
  classical
  rw [psh_single,Finsupp.single_apply]
  refine ite_eq_right fun q => h ?_
  exact dis _ _ _ _ (DFunLike.congr_fun q (corner 0))

include cov dis in
lemma part_bd (e : J) (k : ℕ) (x : C(Δ (k+2),U) →₀ R) :
    bd R P (k+1) (part R j emb e (k+2) x) = part R j emb e (k+1) (bd R U (k+1) x) := by
  refine hom_ext (f := bd R P (k+1) ∘ₗ part R j emb e (k+2))
    (g := part R j emb e (k+1) ∘ₗ bd R U (k+1)) (fun σ => ?_) x
  obtain ⟨e',τ,rfl⟩ := lift j emb cov dis σ
  simp only [LinearMap.comp_apply]
  rw [← psh_single,psh_bd]
  by_cases h : e = e'
  · subst h; rw [part_same,part_same]
  · rw [part_other j emb dis h,part_other j emb dis h,map_zero]

include cov dis in
/-- A chain is the sum of its parts. -/
lemma parts (k : ℕ) (x : C(Δ (k+1),U) →₀ R) : ∃ T : Finset J, ∀ T', T ⊆ T' →
    ∑ e ∈ T', psh R (j e) (k+1) (part R j emb e (k+1) x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨∅,fun _ _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨T,h⟩ := hx
    obtain ⟨T₂,h₂⟩ := hy
    refine ⟨T ∪ T₂,fun T' g => ?_⟩
    simp only [map_add,Finset.sum_add_distrib]
    rw [h T' (Finset.union_subset_left g),h₂ T' (Finset.union_subset_right g)]
  | single σ r =>
    obtain ⟨e,τ,rfl⟩ := lift j emb cov dis σ
    have q : (Finsupp.single ((j e).comp τ) r : C(Δ (k+1),U) →₀ R) =
        psh R (j e) (k+1) (r • Finsupp.single τ 1) := by
      rw [map_smul,psh_single]; simp
    refine ⟨{e},fun T' g => ?_⟩
    rw [q,Finset.sum_eq_single e]
    · rw [part_same]
    · intro e' _ h; rw [part_other j emb dis h,map_zero]
    · intro h; exact absurd (g (Finset.mem_singleton_self e)) h

include hM in
lemma part_within (e : J) (k : ℕ) : ∀ x ∈ (within R N).S k, part R j emb e k x ∈ (within R M).S k := by
  classical
  refine supported_into (f := part R j emb e k) fun σ hσ => ?_
  refine (Finsupp.mem_supported R _).mpr fun τ hτ => ?_
  have : (Finsupp.single σ (1:R)) ((j e).comp τ) ≠ 0 :=
    (Finsupp.mem_support_iff (f := part R j emb e k (Finsupp.single σ 1))).mp hτ
  have q : σ = (j e).comp τ := by
    by_contra h; exact this (Finsupp.single_eq_of_ne (Ne.symm h))
  exact fun t => (hM e (τ t)).mp (by have := hσ t; rwa [q] at this)

include cov dis hM in
lemma part_Z (e : J) (k : ℕ) {z : C(Δ (k+1),U) →₀ R} (hz : z ∈ Z (all (Sing R U)) (within R N) (k+1)) :
    part R j emb e (k+1) z ∈ Z (all (Sing R P)) (within R M) (k+1) := by
  refine ⟨trivial,?_⟩
  cases k with
  | zero => exact (Finsupp.mem_supported R _).mpr fun σ _ t => isEmptyElim t
  | succ k =>
    exact (congrArg (· ∈ (within R M).S (k+1)) (part_bd j emb cov dis e k z)).mpr
      (part_within j emb hM e _ _ hz.2)

include emb cov dis in
/-- The homology of the union is the direct sum. -/
theorem sum_bij (k : ℕ) : Bijective (Finsupp.lsum ℕ (R := R) (N := HRel R U N k)
    fun e => mapRel R (j e) (A := M) (B := N) (fun z hz => (hM e z).mpr hz) k) := by
  classical
  let p (e : J) : HRel R U N k →ₗ[R] HRel R P M k :=
    Submodule.mapQ _ _ ((part R j emb e (k+1)).restrict fun z hz => part_Z j emb cov dis hM e k hz)
      (by
        intro z hz
        obtain ⟨y,_,q,hq,h⟩ := mem_B.mp (Submodule.mem_comap.mp hz)
        refine mem_B.mpr ⟨part R j emb e (k+2) y,trivial,part R j emb e (k+1) q,
          part_within j emb hM e _ _ hq,?_⟩
        refine (congrArg (· + _) (part_bd j emb cov dis e k y)).trans ?_
        exact (map_add (part R j emb e (k+1)) _ _).symm.trans (congrArg _ h))
  have p₁ (e e' : J) (y : HRel R P M k) :
      p e (mapRel R (j e') (fun z hz => (hM e' z).mpr hz) k y) = if e = e' then y else 0 := by
    obtain ⟨z,hz,rfl⟩ := rep y
    split_ifs with h
    · subst h; exact cls_congr _ _ (part_same j emb e (k+1) z)
    · refine (cls_zero _).mpr ?_
      have := part_other (R := R) j emb dis h k z
      exact (congrArg (· ∈ B _ _ (k+1)) this).mpr (Submodule.zero_mem _)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    ext1 e
    have := congrArg (p e) hx
    rw [Finsupp.lsum_apply,Finsupp.sum,map_sum,map_zero] at this
    simp only [p₁] at this
    rw [Finset.sum_ite_eq] at this
    split_ifs at this with h
    · exact this
    · exact Finsupp.notMem_support_iff.mp h
  · intro y
    obtain ⟨z,hz,rfl⟩ := rep y
    obtain ⟨T,hT⟩ := parts j emb cov dis k z
    refine ⟨∑ e ∈ T, Finsupp.single e (p e (cls hz)),?_⟩
    rw [map_sum]
    simp only [Finsupp.lsum_single]
    have : ∀ T' : Finset J, ∃ h : (∑ e ∈ T', psh R (j e) (k+1) (part R j emb e (k+1) z)) ∈
        Z (all (Sing R U)) (within R N) (k+1),
        ∑ e ∈ T', mapRel R (j e) (fun z hz => (hM e z).mpr hz) k (p e (cls hz)) = cls h := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => exact ⟨Submodule.zero_mem _,by simp; rfl⟩
      | insert e T' he ih =>
        obtain ⟨h,g⟩ := ih
        have h' := (into_all (push R (j e)) (all _)).Z (push_into (A := M) (B := N) (j e)
          (fun z hz => (hM e z).mpr hz)) (part_Z j emb cov dis hM e k hz)
        refine ⟨?_,?_⟩
        · rw [Finset.sum_insert he]; exact Submodule.add_mem _ h' h
        · rw [Finset.sum_insert he,g]
          refine Eq.trans ?_ (cls_congr (Submodule.add_mem _ h' h) _ (Finset.sum_insert he).symm)
          rfl
    obtain ⟨h,g⟩ := this T
    rw [g]
    exact cls_congr _ _ (hT T (Finset.Subset.refl T))
end sum
end Arche.Lessons.Singular.Sums
