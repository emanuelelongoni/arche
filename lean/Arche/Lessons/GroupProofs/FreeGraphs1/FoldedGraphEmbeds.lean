import Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph

universe u v w v' w'

variable {X : Type u} {Δ : XGraph.{u, v, w} X} {v₀ : Δ.V}

/-- Two words that lead from the base to the same vertex lie in one coset: the first, followed by
the inverse of the second, is read along a closed walk. -/
theorem well_defined {a : Δ.V} {s t : List (Δ.E × Bool)} (hs : Δ.IsWalk v₀ s a)
    (ht : Δ.IsWalk v₀ t a) :
    coset (Δ.loops v₀) (mk (Δ.label s)) = coset (Δ.loops v₀) (mk (Δ.label t)) := by
  rw [coset_eq]
  refine ⟨t ++ invRev s, XGraph.isWalk_append.mpr ⟨a, ht, XGraph.isWalk_invRev hs⟩, ?_⟩
  rw [XGraph.label_append, label_invRev, ← mul_mk, inv_mk]

/-- The morphism `η` to the coset graph of the subgroup: the vertex `v₀ · w` goes to `Hw`. -/
noncomputable def eta (hc : Δ.Connected) (v₀ : Δ.V) :
    BasedHom Δ v₀ (cosetGraph (Δ.loops v₀)) (coset (Δ.loops v₀) 1) where
  onV a := coset _ (mk (Δ.label (hc v₀ a).choose))
  onE e := (coset _ (mk (Δ.label (hc v₀ (Δ.start e)).choose)), Δ.lab e)
  start_eq _ := rfl
  stop_eq e := by
    change coset _ (mk (Δ.label (hc v₀ (Δ.start e)).choose) * of (Δ.lab e)) = _
    have h1 := (hc v₀ (Δ.start e)).choose_spec
    have h2 : Δ.IsWalk v₀ ((hc v₀ (Δ.start e)).choose ++ [(e, true)]) (Δ.stop e) :=
      XGraph.isWalk_append.mpr ⟨_, h1, rfl, rfl⟩
    rw [← well_defined h2 (hc v₀ (Δ.stop e)).choose_spec, XGraph.label_append, ← mul_mk]
    rfl
  lab_eq _ := rfl
  base := well_defined (hc v₀ v₀).choose_spec (show Δ.IsWalk v₀ [] v₀ from rfl)

theorem eta_onV (hc : Δ.Connected) {a : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk v₀ s a) :
    (eta hc v₀).onV a = coset (Δ.loops v₀) (mk (Δ.label s)) :=
  well_defined (hc v₀ a).choose_spec hs

/-- Injective on vertices: if `Hp = Hq`, the reduced form `r` of `p q⁻¹` is read along a closed walk
at the base; `r q` and `p` have the same reduced form, and the walks that read them have the
same end. -/
theorem eta_injective_V (hc : Δ.Connected) (hf : Δ.Folded) :
    Function.Injective (eta hc v₀).onV := by
  classical
  intro a b hab
  obtain ⟨p, hp⟩ := hc v₀ a
  obtain ⟨q, hq⟩ := hc v₀ b
  have hab' := coset_eq.mp ((eta_onV hc hq).symm.trans (hab.symm.trans (eta_onV hc hp)))
  obtain ⟨r, hr, hr'⟩ := (XGraph.mem_loops_iff hf).mp hab'
  have h1 : Δ.IsWalk v₀ (r ++ q) b := XGraph.isWalk_append.mpr ⟨_, hr, hq⟩
  have h2 : mk (Δ.label (r ++ q)) = mk (Δ.label p) := by
    rw [XGraph.label_append, ← mul_mk, hr', mk_toWord, inv_mul_cancel_right]
  -- cancel in both walks
  obtain ⟨p', -, h3, h4⟩ := XGraph.red_lift hf hp reduce.red
  obtain ⟨q', -, h5, h6⟩ := XGraph.red_lift hf h1 reduce.red
  have h7 : q' = p' := XGraph.walk_unique hf h5 h3 (by rw [h4, h6, reduce.sound h2])
  exact end_unique h3 (h7 ▸ h5)

theorem eta_injective_E (hc : Δ.Connected) (hf : Δ.Folded) :
    Function.Injective (eta hc v₀).onE := by
  intro e e' h
  refine (hf e e' (congrArg Prod.snd h)).1 (eta_injective_V (v₀ := v₀) hc hf ?_)
  exact congrArg Prod.fst h

/-- If the graph is complete, `η` is an isomorphism. -/
theorem eta_isIso (hc : Δ.Connected) (hf : Δ.Folded) (hΔ : Complete Δ) :
    (eta hc v₀).IsIso := by
  have hV : Function.Surjective (eta hc v₀).onV := by
    intro c
    induction c using Quotient.inductionOn with
    | _ g =>
      obtain ⟨l, rfl⟩ := Quot.exists_rep g
      obtain ⟨b, s, h1, h2⟩ := hΔ.exists_walk l v₀
      exact ⟨b, (eta_onV hc h1).trans (by rw [h2]; rfl)⟩
  refine ⟨⟨eta_injective_V hc hf, hV⟩, eta_injective_E hc hf, ?_⟩
  rintro ⟨c, x⟩
  obtain ⟨a, rfl⟩ := hV c
  obtain ⟨e, rfl, rfl⟩ := (hΔ a x).1
  exact ⟨e, rfl⟩

/-- `grp.free.folded-graph-embeds.proof-send-a-vertex-to-the-coset-of-a-word-reaching-it`.

1. For a connected folded based `X`-graph with subgroup `H` there is a morphism `η` of based graphs
to the coset graph of `H` that sends the end of a walk from the base with label `w` to `Hw`; it is
injective on vertices and on edges, and it is the only morphism of based graphs.
2. If the graph is complete, `η` is an isomorphism, and the index of `H` is the number of vertices.
3. The coset graph of every subgroup `H` is connected, complete and folded and has the subgroup `H`;
two connected, complete, folded based graphs have the same subgroup exactly when they are isomorphic
as based graphs; and between two connected folded based graphs there is at most one morphism. -/
theorem folded_graph_embeds (X : Type u) :
    (∀ (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V), Δ.Connected → Δ.Folded →
      ∃ η : BasedHom Δ v₀ (cosetGraph (Δ.loops v₀)) (coset (Δ.loops v₀) 1),
        (∀ a s, Δ.IsWalk v₀ s a → η.onV a = coset (Δ.loops v₀) (mk (Δ.label s))) ∧
        Function.Injective η.onV ∧ Function.Injective η.onE ∧ (∀ θ, θ = η) ∧
        (Complete Δ → η.IsIso ∧ (Δ.loops v₀).index = Nat.card Δ.V)) ∧
    (∀ H : Subgroup (FreeGroup X), (cosetGraph H).Connected ∧ Complete (cosetGraph H) ∧
      (cosetGraph H).Folded ∧ (cosetGraph H).loops (coset H 1) = H) ∧
    (∀ (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V) (Δ' : XGraph.{u, v', w'} X) (v₀' : Δ'.V),
      Δ.Connected → Δ.Folded → Δ'.Connected → Δ'.Folded →
      (∀ θ η : BasedHom Δ v₀ Δ' v₀', θ = η) ∧
      (Complete Δ → Complete Δ' →
        (Δ.loops v₀ = Δ'.loops v₀' ↔ ∃ θ : BasedHom Δ v₀ Δ' v₀', θ.IsIso))) := by
  refine ⟨fun Δ v₀ hc hf => ⟨eta hc v₀, fun a s hs => eta_onV hc hs, eta_injective_V hc hf,
      eta_injective_E hc hf, fun θ => θ.unique hc (cosetGraph_folded _) _, fun hΔ => ?_⟩,
    fun H => ⟨cosetGraph_connected H, cosetGraph_complete H, cosetGraph_folded H, loops_base H⟩,
    fun Δ v₀ Δ' v₀' hc hf hc' hf' => ⟨BasedHom.unique hc hf', fun hΔ hΔ' => ⟨fun h => ?_, ?_⟩⟩⟩
  · have h := eta_isIso (v₀ := v₀) hc hf hΔ
    exact ⟨h, by rw [← card_vertices]; exact (Nat.card_congr (Equiv.ofBijective _ h.1)).symm⟩
  · -- both graphs are isomorphic to the coset graph
    have h1 := eta_isIso (v₀ := v₀) hc hf hΔ
    have h2 := eta_isIso (v₀ := v₀') hc' hf' hΔ'
    revert h1
    generalize eta hc v₀ = η
    revert η
    rw [h]
    exact fun η h1 => ⟨η.trans ((eta hc' v₀').symm h2),
      BasedHom.trans_isIso h1 (BasedHom.symm_isIso _ h2)⟩
  · rintro ⟨θ, hθ⟩
    exact θ.loops_eq hθ

end Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds
