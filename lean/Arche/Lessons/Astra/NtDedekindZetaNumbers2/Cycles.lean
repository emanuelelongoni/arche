import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Frob
import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Discriminant
import Arche.Lessons.Frobenius.CycleType

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cycles
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons.Frobenius

variable {f : ℤ[X]} {p : ℕ}

open Equiv.Perm in
lemma all_linear {F : Type*} [Field F] {T : Finset F[X]}
    (h : ∀ a ∈ T, a.Monic ∧ Irreducible a)
    {A : Type*} [Fintype A] [DecidableEq A] (σ : Equiv.Perm A)
    (w : σ.partition.parts = T.val.map natDegree) :
    (∏ a ∈ T, a).Splits ↔ σ = 1 := by
  rw [splits_prod_iff (fun a ha => (h a ha).1.ne_zero),← cycleType_eq_zero,
    ← filter_parts_partition_eq_cycleType,w,Multiset.filter_eq_nil]
  constructor
  · intro l n hn
    obtain ⟨a,ma,rfl⟩ := Multiset.mem_map.mp hn
    exact Nat.not_le.mpr (Nat.lt_succ_of_le ((l a ma).natDegree_le_one_of_irreducible (h a ma).2))
  · intro u a ma
    exact Splits.of_natDegree_le_one (by
      have := u a.natDegree (Multiset.mem_map.mpr ⟨a,ma,rfl⟩)
      omega)

variable {L : Type*} [Field L] [NumberField L]

lemma finiteRootsIn (L : Type*) [Field L] [NumberField L] (hf : f.Monic) :
    {x : L | aeval x f = 0}.Finite :=
  (f.rootSet_finite L).subset fun _ h => (mem_rootSet_of_ne hf.ne_zero).mpr h

lemma faithful [split : IsSplittingField ℚ L (ratPoly f)] (σ : Gal(L/ℚ)) :
    CycleType.rootPerm f σ = 1 ↔ σ = 1 := by
  constructor
  · intro w
    have fix (x : {x : L // aeval x f = 0}) : σ x = x :=
      congrArg Subtype.val (DFunLike.congr_fun w x)
    have e : σ.toAlgHom = AlgHom.id ℚ L := by
      apply AlgHom.ext_of_adjoin_eq_top (s := (ratPoly f).rootSet L) split.adjoin_rootSet
      intro x hx
      refine fix ⟨x,?_⟩
      have t := aeval_eq_zero_of_mem_rootSet hx
      rw [← t,aeval_def,aeval_def,ratPoly,eval₂_map]
      congr 1; exact RingHom.ext_int _ _
    exact AlgEquiv.ext fun x => DFunLike.congr_fun e x
  · rintro rfl; ext x; rfl

theorem splitting [Fact p.Prime] (hf : f.Monic) (n : 0 < f.natDegree)
    (d : distinct f) (good : ¬Bad f p) : full f p ↔ splitsIn (generated f) p := by
  let L := generated f
  have : IsGalois ℚ L := galoisRoots hf d
  let : Fintype {x : L // aeval x f = 0} := (finiteRootsIn L hf).fintype
  have s := (Discriminant.good hf n).mp good
  obtain ⟨T,hT,e⟩ := Discriminant.factors (hf.map (Int.castRingHom (ZMod p))) s
  obtain ⟨Q,_,hQ⟩ := Element.exists_prime L p
  obtain ⟨u,v⟩ := CycleType.cycleType hf ((distinct_iff hf).mp d) T hT e Q hQ
  obtain ⟨σ,w,_⟩ := (Element.partA Q hQ u).1
  rw [Discriminant.full_iff hf,and_iff_right s,show reduced f p = _ from e,
    all_linear hT _ (v σ w),faithful]
  exact (Frob.splits_iff Q hQ u w).symm

theorem exclude [Fact p.Prime] (hf : f.Monic) (n : 0 < f.natDegree) :
    Bad f p → ¬full f p := by
  intro b h
  exact (Discriminant.good hf n).mpr ((Discriminant.full_iff hf).mp h).1 b
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cycles
