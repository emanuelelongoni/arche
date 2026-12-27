import Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph
import Arche.Lessons.GroupProofs.FreeGraphs1.EdgesOutsideTheTree
import Arche.Lessons.Astra.FreeRank1.Rank

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula2.Readout

open FreeGroup
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1
open Shared CoreDetermines

universe u v w
variable {X : Type u} {G : XGraph.{u,v,w} X} {v₀ : G.V} {H : Subgroup (FreeGroup X)}
  {m : ℕ} {h : Fin m → FreeGroup X}

/-- Read off the based core, the membership test, any spanning-tree basis,
the rank and the index. Dependence refers to the indexed input, even with repetitions. -/
def Result (G : XGraph.{u,v,w} X) (v₀ : G.V) (H : Subgroup (FreeGroup X))
    {m : ℕ} (h : Fin m → FreeGroup X) : Prop :=
  (∃! θ : BasedHom G v₀ (core H) (coreBase H), θ.IsIso) ∧
  (∀ l : List (X × Bool), IsReduced l → (mk l ∈ H ↔
    ∃ s, G.IsWalk v₀ s v₀ ∧ IsReduced s ∧ G.label s = l)) ∧
  (∀ Y : Set G.E, ∀ t : IsSpanningTree G v₀ Y,
    ∃ b : FreeGroupBasis {e // e ∉ Y} H, ∀ e, (b e : FreeGroup X) = mk (edgeWord t e.1)) ∧
  (H.FiniteIndex ↔ Complete G) ∧
  (H.FiniteIndex → H.index = Nat.card G.V) ∧
  ∃ r : ℕ, r + Nat.card G.V = Nat.card G.E + 1 ∧ Nonempty (FreeGroupBasis (Fin r) H) ∧
    (r < m → ¬ Function.Injective (FreeGroup.lift h) ∧ ¬ Nonempty (FreeGroupBasis (Fin m) H))

private theorem complete_image {G' : XGraph.{u,u,u} X} {v' : G'.V}
    (θ : BasedHom G v₀ G' v') (hi : θ.IsIso) : Complete G ↔ Complete G' := by
  constructor
  · intro hc a x
    obtain ⟨b, rfl⟩ := hi.1.2 a
    obtain ⟨⟨e, he, hs⟩, f, hf, ht⟩ := hc b x
    exact ⟨⟨θ.onE e, (θ.lab_eq e).trans he, by rw [θ.start_eq, hs]⟩,
      θ.onE f, (θ.lab_eq f).trans hf, by rw [θ.stop_eq, ht]⟩
  · intro hc b x
    obtain ⟨⟨e, he, hs⟩, f, hf, ht⟩ := hc (θ.onV b) x
    obtain ⟨e', rfl⟩ := hi.2.2 e
    obtain ⟨f', rfl⟩ := hi.2.2 f
    exact ⟨⟨e', (θ.lab_eq e').symm.trans he, hi.1.1 ((θ.start_eq e').symm.trans hs)⟩,
      f', (θ.lab_eq f').symm.trans hf, hi.1.1 ((θ.stop_eq f').symm.trans ht)⟩

theorem readout [Finite G.V] [Finite G.E] (hc : G.Connected) (hf : G.Folded)
    (hL : G.loops v₀ = H) (hE : EdgesOnCircuits G v₀)
    (hg : Subgroup.closure (Set.range h) = H) : Result G v₀ H h := by
  classical
  subst H
  obtain ⟨θ, hi⟩ := exists_iso_core hc hf rfl hE (FoldedGraphEmbeds.eta hc v₀)
    (FoldedGraphEmbeds.eta_injective_V hc hf) (FoldedGraphEmbeds.eta_injective_E hc hf)
  have fg : (G.loops v₀).FG :=
    CoreWalks.fg_iff.mpr ⟨Finite.of_surjective _ hi.1.2, Finite.of_surjective _ hi.2.2⟩
  obtain ⟨iffIdx, hIdx⟩ := (CoreGraph.core_graph.{u,v,w,v,w} (G.loops v₀)).2.2.2.1.2 fg
  refine ⟨⟨θ, hi, fun θ' _ => BasedHom.unique hc (core_folded _) θ' θ⟩,
    ?_, ?_, iffIdx.trans (complete_image θ hi).symm,
    fun hfi => (hIdx hfi).trans (Nat.card_congr (Equiv.ofBijective θ.onV hi.1)).symm, ?_⟩
  · intro l hl
    constructor
    · intro hm
      obtain ⟨s, hs, he⟩ := (XGraph.mem_loops_iff hf).mp hm
      rw [toWord_mk, isReduced_iff_reduce_eq.mp hl] at he
      exact ⟨s, hs, XGraph.reduced_of_label (he.symm ▸ hl), he⟩
    · rintro ⟨s, hs, _, rfl⟩
      exact ⟨s, hs, rfl⟩
  · intro Y t
    exact (EdgesOutsideTheTree.basis_from_spanning_tree hf t).2.2.2.1
  · obtain ⟨r, hr, ⟨b⟩⟩ := XGraph.exists_basis hf hc v₀
    refine ⟨r, hr, ⟨b⟩, fun hlt => ?_⟩
    have no : ¬ Nonempty (FreeGroupBasis (Fin m) (G.loops v₀)) := by
      rintro ⟨b'⟩
      obtain ⟨e⟩ := Arche.Lessons.Astra.FreeRank1.Rank.finiteEquiv (b.repr.symm.trans b'.repr)
      exact hlt.ne (by simpa using Fintype.card_congr e)
    refine ⟨fun inj => no ?_, no⟩
    have eq : (FreeGroup.lift h).range = G.loops v₀ := by
      rw [FreeGroup.range_lift_eq_closure, hg]
    exact ⟨⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr eq)).symm⟩⟩

end Arche.Lessons.Astra.FreeSchreierIndexFormula2.Readout
