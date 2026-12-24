import Mathlib
import Arche.Lessons.RandomGraphs.Copies

/-! Auxiliary for `Cycles` and `FalseExpectation`: the number of the injective maps that send edges to
edges is the number of the copies, as subgraphs, times the number of the symmetries of `H`. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Labelled
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Copies

variable {V W : Type} [Fintype V] [Fintype W] (H : SimpleGraph W)

lemma maps_eq_card (G : SimpleGraph V) : maps H G = Fintype.card (Copy H G) := by
  rw [maps, patterns, ← card_univ]
  symm
  refine card_bij (fun f _ => f.toEmbedding) (fun f _ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    (fun f _ g _ h => ?_) fun φ hφ => ?_
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    induction x with
    | _ u v => exact f.toHom.map_adj (by simpa using hx)
  · ext a; exact DFunLike.congr_fun h a
  · refine ⟨⟨⟨φ, fun {u v} a => ?_⟩, φ.injective⟩, mem_univ _, rfl⟩
    exact (mem_filter.mp hφ).2 s(φ u, φ v) (mem_map.mpr ⟨s(u, v), by simpa using a, rfl⟩)

/-- Each copy comes from as many maps as `H` has symmetries. -/
lemma maps_eq (G : SimpleGraph V) :
    maps H G = G.copyCount H * Nat.card (H ≃g H) := by
  rw [maps_eq_card, copyCount, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  symm
  let c (z : H.UnlabeledCopy G) : H ≃g z.1.coe := z.2.some
  let F (z : H.UnlabeledCopy G × (H ≃g H)) : Copy H G := 
    z.1.1.coeCopy.comp (Iso.toCopy (z.2.trans (c z.1)))
  have F_apply : ∀ z a, F z a = (c z.1 (z.2 a)).1 := fun z a => rfl
  have range : ∀ z, (F z).toSubgraph = z.1.1 := by
    intro z
    ext u v
    · simp only [Copy.toSubgraph, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ,
        Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩; exact (c z.1 (z.2 a)).2
      · intro h
        exact ⟨z.2.symm ((c z.1).symm ⟨u, h⟩), by
          change (c z.1 (z.2 _)).1 = u
          simp⟩
    · simp only [Copy.toSubgraph, Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
      constructor
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact (z.2.trans (c z.1)).map_rel_iff.mpr h
      · intro h
        have h' : z.1.1.coe.Adj ⟨u, z.1.1.edge_vert h⟩ ⟨v, z.1.1.edge_vert h.symm⟩ := h
        refine ⟨z.2.symm ((c z.1).symm ⟨u, z.1.1.edge_vert h⟩),
          z.2.symm ((c z.1).symm ⟨v, z.1.1.edge_vert h.symm⟩), ?_, ?_, ?_⟩
        · exact z.2.symm.map_rel_iff.mpr ((c z.1).symm.map_rel_iff.mpr h')
        · change (c z.1 (z.2 _)).1 = u
          simp
        · change (c z.1 (z.2 _)).1 = v
          simp
  refine Nat.card_eq_of_bijective F ⟨fun z y h => ?_, fun f => ?_⟩
  · have e : z.1 = y.1 := Subtype.ext (by rw [← range z, ← range y, h])
    obtain ⟨z1, z2⟩ := z
    obtain ⟨y1, y2⟩ := y
    obtain rfl : z1 = y1 := e
    refine Prod.ext rfl (DFunLike.ext _ _ fun a => (c z1).injective (Subtype.ext ?_))
    rw [← F_apply (z1, z2), ← F_apply (z1, y2), h]
  · let U : H.UnlabeledCopy G := ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩
    refine ⟨(U, f.isoToSubgraph.trans (c U).symm), ?_⟩
    ext a
    rw [F_apply]
    change ((c U) ((c U).symm (f.isoToSubgraph a))).1 = f a
    rw [RelIso.apply_symm_apply]
    rfl

/-- The expected number of copies of `H`, times the number of the symmetries of `H`. -/
lemma mean_copyCount (p : ℝ) :
    mean p (fun G : SimpleGraph V => (G.copyCount H : ℝ)) * Nat.card (H ≃g H) =
      (Fintype.card V).descFactorial (Fintype.card W) * p ^ #H.edgeFinset := by
  rw [← mean_maps, mul_comm, ← mean_smul]
  congr 1
  funext G
  rw [maps_eq, Nat.cast_mul, mul_comm]

end Arche.Lessons.RandomGraphs.Labelled
