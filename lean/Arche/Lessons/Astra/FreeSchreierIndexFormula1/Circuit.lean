import Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph
import Arche.Lessons.GroupProofs.FreePresentations1.CyclicReduction


namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Circuit

open FreeGroup
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph
open Arche.Lessons.GroupProofs.FreePresentations1.CyclicReduction

theorem certificate {X : Type*} (H : Subgroup (FreeGroup X)) [H.Normal]
    (fg : H.FG) (ne : H ≠ ⊥) : H.FiniteIndex ∧ Finite X := by
  classical
  obtain ⟨w, hw, hne⟩ : ∃ w ∈ H, w ≠ (1 : FreeGroup X) := by
    by_contra! h
    exact ne (eq_bot_iff.mpr fun w hw => h w hw)
  have t := cyclic_reduction w.toWord isReduced_toWord
  obtain ⟨⟨u,c⟩,⟨eq,hc⟩,_⟩ := t.2.1
  obtain ⟨hn, he, _⟩ := t.2.2 u c eq hc
  have cne : c ≠ [] := hn (mt toWord_eq_nil_iff.mp hne)
  rw [mk_toWord] at he
  have cm : mk c ∈ H := by
    have := Subgroup.Normal.conj_mem w hw (mk u)⁻¹
    rw [he] at this
    rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at this
    exact this
  have allv : ∀ a : Cosets H, a ∈ coreVertices H := by
    rintro ⟨g⟩
    have loop : move H (mk c) (coset H g) = coset H g := by
      symm
      rw [move_coset, coset_eq]
      exact Subgroup.Normal.conj_mem _ cm g
    obtain ⟨s,hs,hl⟩ := exists_walk H c (coset H g)
    rw [loop] at hs
    have sn : s ≠ [] := by rintro rfl; exact cne hl.symm
    have sc : IsCyclicallyReduced s := by
      apply cyclic_iff.mpr
      apply XGraph.reduced_of_label (Δ := cosetGraph H)
      rw [XGraph.label_append, hl]
      exact cyclic_iff.mp hc
    exact (circuit_in_core H hs sn sc).2 _ ⟨[],s,rfl,rfl,hs⟩
  obtain ⟨fe,fv⟩ := core_finite H fg
  change Finite {x // x ∈ coreVertices H} at fv
  change Finite {x // x ∈ coreEdges H} at fe
  have : Finite (Cosets H) :=
    Finite.of_injective (fun a : Cosets H => (⟨a,allv a⟩ : (core H).V))
      (fun _ _ h => congrArg Subtype.val h)
  refine ⟨(finite_cosets_iff H).mpr this,?_⟩
  have em (x : X) : (coset H 1,x) ∈ coreEdges H := by rw [coreEdges_univ]; trivial
  exact Finite.of_injective (fun x : X => (⟨(coset H 1,x), em x⟩ : (core H).E))
    (fun _ _ h => congrArg (fun e : (core H).E => e.val.2) h)

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Circuit
