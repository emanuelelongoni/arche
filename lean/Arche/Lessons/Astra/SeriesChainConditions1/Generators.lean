import Mathlib
import Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

namespace Arche.Lessons.Astra.SeriesChainConditions1.Generators
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
open Subgroup
variable {G : Type*} [Group G]

lemma stabilize (h : ∀ H : Subgroup G, H.FG) : MaxOn G (fun _ => True) := by
  classical
  intro H _ mono
  obtain ⟨S,hs⟩ := Subgroup.isMulFG_iff.mp (h (⨆ i, H i))
  have cover (T : Finset G) (ht : (T : Set G) ⊆ ↑(⨆ i, H i : Subgroup G)) :
      ∃ n, (T : Set G) ⊆ H n := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x T _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at ht
      obtain ⟨n,hn⟩ := ih ht.2
      obtain ⟨m,hm⟩ := (mem_iSup_of_directed mono.directed_le).mp ht.1
      refine ⟨max n m,?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (mono (le_max_right _ _) hm)
        (fun _ hy => mono (le_max_left _ _) (hn hy))
  obtain ⟨n,hn⟩ := cover S (by rw [← hs]; exact subset_closure)
  refine ⟨n,fun i hi => le_antisymm ((le_iSup H i).trans ?_) (mono hi)⟩
  rw [← hs, Subgroup.closure_le]
  exact hn

lemma extend {H K : Subgroup G} (hk : K.FG) (lt : K < H) :
    ∃ L : Subgroup G, L.FG ∧ L ≤ H ∧ K < L := by
  classical
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp (show ¬(H : Set G) ⊆ K from lt.not_ge)
  obtain ⟨S,hs⟩ := Subgroup.isMulFG_iff.mp hk
  refine ⟨closure (↑(insert x S : Finset G) : Set G),Subgroup.isMulFG_iff.mpr ⟨_,rfl⟩,?_,?_⟩
  · rw [Finset.coe_insert,Subgroup.closure_le]
    exact Set.insert_subset hx ((Subgroup.closure_le _).mp (hs.le.trans lt.le))
  · apply lt_of_le_not_ge
    · rw [← hs, Finset.coe_insert]
      exact Subgroup.closure_mono (Set.subset_insert _ _)
    · exact fun h => ne (h (subset_closure (by simp)))

theorem addOne :
    (MaxOn G (fun _ => True) ↔ ∀ H : Subgroup G, H.FG) ∧
    (MaxOn G (fun _ => True) → Group.FG G) := by
  have all (h : MaxOn G (fun _ => True)) (H : Subgroup G) : H.FG := by
    by_contra hn
    let I := {K : Subgroup G // K.FG ∧ K ≤ H}
    have more (K : I) : ∃ L : I, K.val < L.val := by
      obtain ⟨L,hL,le,lt⟩ := extend K.2.1 (lt_of_le_of_ne K.2.2 fun e => hn (e ▸ K.2.1))
      exact ⟨⟨L,hL,le⟩,lt⟩
    choose step increase using more
    let start : I := ⟨⊥,Subgroup.FG.bot,bot_le⟩
    let seq := fun n : ℕ => (step^[n] start).val
    have inc (n : ℕ) : seq n < seq (n+1) := by
      rw [show seq (n+1) = (step (step^[n] start)).val by simp [seq,Function.iterate_succ_apply']]
      exact increase _
    obtain ⟨n,hn⟩ := h seq (fun _ => trivial) (monotone_nat_of_le_succ fun n => (inc n).le)
    exact (inc n).ne (hn _ n.le_succ).symm
  exact ⟨⟨all,stabilize⟩, fun h => Group.fg_def.mpr (all h ⊤)⟩

theorem maximal (h : MaxOn G (fun _ => True)) (H : Subgroup G) : H.FG := by
  let F := {K : Subgroup G | K.FG ∧ K ≤ H}
  obtain ⟨K,hk,hmax⟩ := exists_maximal_member h (F := F) (fun _ _ => trivial)
    ⟨⊥,Subgroup.FG.bot,bot_le⟩
  by_cases e : K = H
  · exact e ▸ hk.1
  obtain ⟨L,hl,le,lt⟩ := extend hk.1 (lt_of_le_of_ne hk.2 e)
  exact (hmax L ⟨hl,le⟩ lt).elim

theorem lifts (N : Subgroup G) [N.Normal] (hn : MaxOn N (fun _ => True))
    (hq : MaxOn (G ⧸ N) (fun _ => True)) : MaxOn G (fun _ => True) := by
  apply stabilize
  intro H
  let f := (QuotientGroup.mk' N).comp H.subtype
  have fg := maximal hn (H.subgroupOf N)
  let t : f.ker →* H.subgroupOf N := MonoidHom.mk' (fun x =>
    ⟨⟨x.val.val, (QuotientGroup.eq_one_iff _).mp x.property⟩, x.val.property⟩)
    (fun _ _ => rfl)
  have bij : Function.Bijective t := by
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : H.subgroupOf N => z.val.val) e))
    · rintro ⟨⟨x,hx⟩,hy⟩
      exact ⟨⟨⟨x,hy⟩,(QuotientGroup.eq_one_iff _).mpr hx⟩,rfl⟩
  let e := (MulEquiv.ofBijective t bij).symm
  have : Group.FG f.ker := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : Group.FG f.range := maximal hq f.range
  exact IsMulFG.of_ker_le f le_rfl

end Arche.Lessons.Astra.SeriesChainConditions1.Generators
