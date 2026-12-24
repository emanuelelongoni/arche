import Mathlib
import Arche.Lessons.Operator.Chains

namespace Arche.Lessons.Operator.Jordan
open Module LinearMap Polynomial Arche.Lessons.Operator.Chains
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma primary [FiniteDimensional K V] (T : End K V) (hs : T.charpoly.Splits) :
    iSup T.maxGenEigenspace = ⊤ := by
  classical
  let p := fun z : K => (X-C z)^T.charpoly.roots.count z
  have fac : T.charpoly = ∏ z ∈ T.charpoly.roots.toFinset, p z := by
    simpa only [T.charpoly_monic.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count,p]
      using hs.eq_prod_roots
  have ch := T.aeval_self_charpoly
  rw [fac] at ch
  have cover (s : Finset K) : ker (aeval T (∏ z ∈ s, p z)) ≤ iSup T.maxGenEigenspace := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      rw [mem_ker,Finset.prod_empty,map_one,one_apply_eq_self] at hx
      rw [hx]; exact Submodule.zero_mem _
    | @insert a s ha ih =>
      have cop : IsCoprime (p a) (∏ z ∈ s, p z) := by
        apply IsCoprime.prod_right
        intro z hz
        exact (isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.mpr (show a ≠ z by rintro rfl; contradiction)).isUnit).pow
      rw [Finset.prod_insert ha,← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T cop]
      apply sup_le _ ih
      apply le_trans _ (le_iSup T.maxGenEigenspace a)
      intro x hx
      rw [mem_ker] at hx
      apply (T.mem_maxGenEigenspace a x).mpr
      exact ⟨T.charpoly.roots.count a,by simpa [p,Algebra.algebraMap_eq_smul_one] using hx⟩
  have e := cover T.charpoly.roots.toFinset
  rwa [ch,ker_zero,top_le_iff] at e

def D (T : End K V) (z : K) := T - z • 1

universe u
/-- lin.operator.jordan.proof, decomposition and block action. -/
theorem blocks {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (hs : T.charpoly.Splits) :
    ∃ (I : Type u) (_ : Fintype I) (z : I → K) (m : I → ℕ) (v : I → V),
      (∀ i, 0 < m i) ∧ (∀ i, (D T (z i)^m i) (v i) = 0) ∧
      ∃ b : Basis (Idx m) K V, ∀ i j, b ⟨i,j⟩ = (D T (z i)^j.val) (v i) ∧
        T (b ⟨i,j⟩) = z i • b ⟨i,j⟩ + (D T (z i)^(j.val+1)) (v i) := by
  classical
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace (primary T hs)
  let W := T.maxGenEigenspace
  have inv (z : K) : ∀ x ∈ W z, D T z x ∈ W z :=
    fun _ hx => End.mapsTo_genEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T z) z ⊤ hx
  have chains (z : K) : HasChains ((D T z).restrict (inv z)) :=
    throughImage _ (T.isNilpotent_restrict_genEigenspace_top z)
  unfold HasChains at chains
  choose I fi m v pm stop bs using chains
  choose b hb using bs
  let J := Σ z, I z
  let l := fun a : J => m a.1 a.2
  let w := fun a : J => (v a.1 a.2).val
  let e : Idx l ≃ Σ z, Idx (m z) := Equiv.sigmaAssoc (fun z i => Fin (m z i))
  let B := (hd.collectedBasis b).reindex e.symm
  have : Finite (Idx l) := Module.Finite.finite_basis B
  have : Finite J := Finite.of_injective (fun a : J => (⟨a,⟨0,pm a.1 a.2⟩⟩ : Idx l))
    (fun _ _ h => congrArg Sigma.fst h)
  refine ⟨J,Fintype.ofFinite _,Sigma.fst,l,w,fun a => pm a.1 a.2,?_,B,?_⟩
  · rintro ⟨z,i⟩
    have h := stop z i
    rw [End.pow_restrict] at h
    exact congrArg Subtype.val h
  · rintro ⟨z,i⟩ j
    have h : B ⟨⟨z,i⟩,j⟩ = (D T z^j.val) (v z i).val := by
      rw [show B ⟨⟨z,i⟩,j⟩ = (b z ⟨i,j⟩).val by
        simp [B,e,DirectSum.IsInternal.collectedBasis_coe]; rfl,hb,End.pow_restrict]
      rfl
    refine ⟨h,?_⟩
    rw [h,pow_succ',mul_apply_eq_comp]
    simp [D,w]

open scoped Classical
variable {I : Type*} [Fintype I]
lemma blockRanks (T : End K V) (z : I → K) (m : I → ℕ) (v : I → V)
    (stop : ∀ i, (D T (z i)^m i) (v i) = 0)
    (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (D T (z i)^j.val) (v i))
    (a : K) (k : ℕ) :
    finrank K (range (D T a^k)) = ∑ i, (m i - if z i = a then k else 0) := by
  let x := fun i (j : ℕ) => (D T (z i)^j) (v i)
  have last (i j) (h : m i ≤ j) : x i j = 0 := by
    unfold x
    rw [show j = j-m i + m i by omega,pow_add,mul_apply_eq_comp,stop,map_zero]
  have step (i j) : D T a (x i j) = (z i-a) • x i j + x i (j+1) := by
    unfold x
    rw [pow_succ',mul_apply_eq_comp]
    simp [D,sub_smul]
  let cut (n : ℕ) (i : I) := if z i = a then n else 0
  let S (n : ℕ) : Set V := {y | ∃ i j, cut n i ≤ j ∧ x i j = y}
  have inside (n i j) (h : cut n i ≤ j) : x i j ∈ Submodule.span K (S n) :=
    Submodule.subset_span ⟨i,j,h,rfl⟩
  have spans (n : ℕ) : range (D T a^n) = Submodule.span K (S n) := by
    induction n with
    | zero =>
      rw [pow_zero,show range (1 : End K V) = ⊤ from range_eq_top.mpr (fun x => ⟨x,rfl⟩)]
      symm; apply top_unique
      rw [← b.span_eq,Submodule.span_le]
      rintro _ ⟨⟨i,j⟩,rfl⟩
      rw [hb]
      exact inside 0 i j.val (by simp [cut])
    | succ n ih =>
      rw [pow_succ',show D T a * D T a^n = (D T a).comp (D T a^n) from rfl,range_comp,ih,Submodule.map_span]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_,⟨i,j,h,rfl⟩,rfl⟩
        rw [step]
        apply Submodule.add_mem
        · by_cases e : z i = a
          · simp [e]
          exact Submodule.smul_mem _ _ (inside _ i j (by simp [cut,e]))
        · apply inside
          unfold cut at *
          split_ifs at * <;> omega
      · let P := Submodule.span K (D T a '' S n)
        have im (i j) (h : cut n i ≤ j) : D T a (x i j) ∈ P :=
          Submodule.subset_span ⟨_,⟨i,j,h,rfl⟩,rfl⟩
        rw [Submodule.span_le]
        rintro _ ⟨i,j,h,rfl⟩
        by_cases e : z i = a
        · simp only [cut,e,ite_true] at h
          obtain _|j := j
          · omega
          have g := im i j (by simp [cut,e]; omega)
          rw [step,e,sub_self,zero_smul,zero_add] at g
          exact g
        · have back (d j : ℕ) (bound : m i ≤ j+d) : x i j ∈ P := by
            induction d generalizing j with
            | zero => rw [last i j (by omega)]; exact P.zero_mem
            | succ d ih =>
              have g := im i j (by simp [cut,e])
              rw [step] at g
              have r := P.sub_mem g (ih (j+1) (by omega))
              rw [add_sub_cancel_right] at r
              simpa [inv_smul_smul₀ (sub_ne_zero.mpr e)] using P.smul_mem (z i-a)⁻¹ r
          exact back (m i) j (by omega)
  let t (r : Idx (fun i => m i-cut k i)) : Idx m :=
    ⟨r.1,⟨cut k r.1+r.2.val,by have : r.2.val < m r.1-cut k r.1 := r.2.isLt; omega⟩⟩
  have inj : Function.Injective t := by
    rintro ⟨i,j⟩ ⟨l,r⟩ h
    obtain rfl : i = l := congrArg Sigma.fst h
    have := congrArg (fun y : Idx m => y.2.val) h
    simp [t] at this
    simp [Fin.ext this]
  have tails : Submodule.span K (S k) = Submodule.span K (Set.range (b ∘ t)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i,j,h,rfl⟩
      by_cases hj : m i ≤ j
      · rw [last i j hj]; exact Submodule.zero_mem _
      apply Submodule.subset_span
      exact ⟨⟨i,⟨j-cut k i,by dsimp; omega⟩⟩,by simp [t,hb,x,Nat.add_sub_of_le h]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i,j⟩,rfl⟩
      simp only [Function.comp_apply,t,hb]
      exact inside k i _ (Nat.le_add_right _ _)
  rw [spans,tails,finrank_span_eq_card (b.linearIndependent.comp t inj)]
  simp [Idx,Fintype.card_sigma,cut]

/-- lin.operator.jordan.proof, rank differences for any block decomposition. -/
theorem blockCount (T : End K V) (z : I → K) (m : I → ℕ) (v : I → V)
    (stop : ∀ i, (D T (z i)^m i) (v i) = 0)
    (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (D T (z i)^j.val) (v i))
    (a : K) (k : ℕ) :
    (∑ i, if z i = a ∧ k+1 ≤ m i then 1 else 0) =
      finrank K (range (D T a^k)) - finrank K (range (D T a^(k+1))) := by
  rw [blockRanks T z m v stop b hb,blockRanks T z m v stop b hb]
  apply Nat.eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : z i = a
  · simp only [e,ite_true,true_and]; split <;> omega
  · simp [e]
/-- lin.operator.jordan.proof -/
theorem jordan {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (hs : T.charpoly.Splits) :
    (∃ (I : Type u) (_ : Fintype I) (z : I → K) (m : I → ℕ) (v : I → V),
      (∀ i, 0 < m i) ∧ (∀ i, (D T (z i)^m i) (v i) = 0) ∧
      ∃ b : Basis (Idx m) K V, ∀ i j, b ⟨i,j⟩ = (D T (z i)^j.val) (v i) ∧
        T (b ⟨i,j⟩) = z i • b ⟨i,j⟩ + (D T (z i)^(j.val+1)) (v i)) ∧
    ∀ {I : Type u} [Fintype I] (z : I → K) (m : I → ℕ) (v : I → V)
    (_stop : ∀ i, (D T (z i)^m i) (v i) = 0)
    (b : Basis (Idx m) K V) (_hb : ∀ i j, b ⟨i,j⟩ = (D T (z i)^j.val) (v i))
    (a : K) (k : ℕ),
    (∑ i, if z i = a ∧ k+1 ≤ m i then 1 else 0) =
      finrank K (range (D T a^k)) - finrank K (range (D T a^(k+1))) := by
  refine ⟨blocks T hs,?_⟩
  intro I fi z m v stop b hb a k
  exact blockCount T z m v stop b hb a k
end
end Arche.Lessons.Operator.Jordan
