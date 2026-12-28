import Mathlib
import Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Central
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.NoMaps
open Set
noncomputable section
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
open Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
open Arche.Lessons.Astra.SeriesKrullRemakSchmidt1
open Subgroup

variable {G : Type*} [Group G]

lemma fixed (triv : ∀ z : G →* Subgroup.center G, z = 1) (a : centralAut G) :
    a = 1 := by
  obtain ⟨z,hz,_⟩ := Central.unique (a.val.toMonoidHom) a.property
  rw [triv z] at hz
  apply Subtype.ext
  ext x
  have e := DFunLike.congr_fun hz x
  exact (show (a.val x : G) = x by simpa [Central.shift] using e.symm)

/-- View a decomposition of a complementary factor inside G. -/
lemma complement {K M : Subgroup G} (h : IsDirectProduct M K)
    (mx : MaxOn G Subgroup.Normal) (mn : MinOn G Subgroup.Normal) : Good M := by
  by_cases h0 : M = ⊥
  · rw [h0]; exact good_bot
  have inst : Nontrivial M := M.nontrivial_iff_ne_bot.mpr h0
  obtain ⟨_,b⟩ := conditions_of_factor h mx mn
  obtain ⟨r,_,H,d⟩ := (extremalCertificate M).1 (.inr b)
  refine ⟨Fin r, inferInstance, fun i => (H i).map M.subtype,
    fun i => normal_of_factor h (d.normal i),
    fun i => indecomposable_of_equiv ((H i).equivMapOfInjective M.subtype M.subtype_injective)
      (d.indecomposable i), ?_, ?_⟩
  · intro i
    simp only [disjoint_iff, ← Subgroup.map_iSup]
    rw [← Subgroup.map_inf _ _ _ M.subtype_injective, disjoint_iff.mp (d.independent i),
      Subgroup.map_bot]
  · rw [← Subgroup.map_iSup,d.generate,Subgroup.map_top,M.range_subtype]

lemma extendFactor (mx : MaxOn G Subgroup.Normal) (mn : MinOn G Subgroup.Normal)
    (K : Subgroup G) (ind : Indecomposable K) (fac : IsDirectFactor K) :
    ∃ R : RemakSets G, K ∈ R.val := by
  obtain ⟨M,nk,nm,s,d⟩ := fac
  obtain ⟨ι,_,H,hn,hi,hd,hs⟩ := complement (K := K) (M := M)
    ⟨nm,nk,(sup_comm _ _).trans s,(inf_comm _ _).trans d⟩ mx mn
  let T := Sum.elim H (fun _ : Unit => K)
  have dis : Disjoint K (⨆ i, H i) := by rw [hs,disjoint_iff,d]
  have dec : IsRemak T := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro (i|i)
      · exact hn i
      · exact nk
    · rintro (i|i)
      · exact hi i
      · exact ind
    · rintro (i|⟨⟩)
      · apply (separate dis.symm (le_iSup H i) (iSup_le fun j => iSup_le fun _ => le_iSup H j)
          (hd i) nk).mono_right
        refine iSup_le fun j => iSup_le fun h => ?_
        cases j with
        | inl j => exact le_sup_of_le_left (le_iSup₂_of_le j (fun e => h (congrArg Sum.inl e)) le_rfl)
        | inr j => exact le_sup_right
      · apply dis.mono_right
        refine iSup_le fun j => iSup_le fun h => ?_
        cases j with
        | inl j => exact le_iSup H j
        | inr j => exact (h rfl).elim
    · rw [iSup_sum]
      change (⨆ i, H i) ⊔ (⨆ _ : Unit, K) = ⊤
      rw [hs,iSup_const,sup_comm,s]
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin (ι ⊕ Unit)).symm
  exact ⟨⟨Set.range T,_,_,dec.comp e,e.surjective.range_comp T⟩,Sum.inr (),rfl⟩

theorem certificate [Nontrivial G] (mx : MaxOn G Subgroup.Normal) (mn : MinOn G Subgroup.Normal) :
    ((∀ z : G →* Subgroup.center G, z = 1) →
      ∃ R : RemakSets G, (∀ S : RemakSets G, S = R) ∧
        ∀ K : Subgroup G, Indecomposable K → IsDirectFactor K → K ∈ R.val) ∧
    (Subgroup.center G = ⊥ ∨ Central.NoAbelian G → ∀ z : G →* Subgroup.center G, z = 1) := by
  refine ⟨?_,fun h => (Central.none h).1⟩
  intro triv
  obtain ⟨r,_,H,d⟩ := (extremalCertificate G).1 (.inl mx)
  let R : RemakSets G := ⟨Set.range H,r,H,d,rfl⟩
  have eq (S : RemakSets G) : S = R := by
    obtain ⟨a,ha⟩ := transitive mx mn S R
    rwa [fixed triv a,one_smul] at ha
  refine ⟨R,eq,?_⟩
  intro K ind fac
  obtain ⟨S,h⟩ := extendFactor mx mn K ind fac
  rwa [eq S] at h
end
end Arche.Lessons.Astra.SeriesKrullRemakSchmidt2.NoMaps
