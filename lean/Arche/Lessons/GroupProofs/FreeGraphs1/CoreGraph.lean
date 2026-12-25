import Arche.Lessons.GroupProofs.FreeGraphs1.CoreDetermines
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreDetermines

universe u v w v' w'

variable {X : Type u} (H : Subgroup (FreeGroup X))

/-! ### Statement 4: finite index -/

theorem move_injective (a : FreeGroup X) : Function.Injective (move H a) := by
  intro c c' h
  have h1 := congrArg (move H a⁻¹) h
  rwa [move_move, move_move, mul_inv_cancel, move_one, move_one] at h1

/-- Pigeonhole on powers: if there are finitely many cosets, `c xⁿ = c` for some `n > 0`. -/
theorem exists_pow_fix [Finite (Cosets H)] (c : Cosets H) (x : X) :
    ∃ n, 0 < n ∧ move H (of x ^ n) c = c := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun i : ℕ => move H (of x ^ i) c
  have key (i j : ℕ) (hij : i < j) (h : move H (of x ^ i) c = move H (of x ^ j) c) :
      ∃ n, 0 < n ∧ move H (of x ^ n) c = c := by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, move_injective H (of x ^ i) ?_⟩
    rw [move_move, ← pow_add, Nat.sub_add_cancel hij.le, h]
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

/-- If there are finitely many cosets, every edge of the coset graph lies on a circuit that reads a
power of its label, so it lies in the core. -/
theorem coreEdges_univ [Finite (Cosets H)] : coreEdges H = Set.univ := by
  refine Set.eq_univ_of_forall ?_
  rintro ⟨c, x⟩
  obtain ⟨n, hn, hc⟩ := exists_pow_fix H c x
  obtain ⟨s, h1, h2⟩ := exists_walk H (List.replicate n (x, true)) c
  have h3 : (mk (List.replicate n (x, true)) : FreeGroup X) = of x ^ n := by
    classical
    rw [← toWord_of_pow, mk_toWord]
  rw [h3, hc] at h1
  -- all steps go forwards
  have hfw : ∀ p ∈ s, (cosetGraph H).lab p.1 = x ∧ p.2 = true := fun p hp => by
    have h4 : ((cosetGraph H).lab p.1, p.2) ∈ (cosetGraph H).label s :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [h2] at h4
    exact Prod.mk.inj (List.eq_of_mem_replicate h4)
  have hred {l : List ((cosetGraph H).E × Bool)} (hl : ∀ p ∈ l, p.2 = true) : IsReduced l := by
    induction l with
    | nil => exact IsReduced.nil
    | cons p l ih =>
      rw [← List.singleton_append, isReduced_append]
      refine ⟨IsReduced.singleton, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), ?_⟩
      intro a ha b hb hab
      obtain rfl : p = a := by simpa using ha
      have h5 := hl b (List.mem_cons_of_mem _ (List.mem_of_mem_head? hb))
      rw [hab] at h5
      have h6 := hl p (by simp)
      simp [bar, h6] at h5
  have hcyc : IsCyclicallyReduced s := cyclic_iff.mpr (hred fun p hp =>
    (List.mem_append.mp hp).elim (fun h => (hfw p h).2) fun h => (hfw p h).2)
  cases s with
  | nil =>
    have h4 := congrArg List.length h2
    simp [XGraph.label] at h4
    omega
  | cons p s =>
    have h4 := (circuit_in_core H h1 (by simp) hcyc).1 p (by simp)
    obtain ⟨h5, h6⟩ := hfw p (by simp)
    obtain ⟨⟨c', x'⟩, d⟩ := p
    obtain rfl : d = true := h6
    obtain rfl : x' = x := h5
    obtain rfl : c' = c := h1.1
    exact h4

theorem coreVertices_univ [Finite (Cosets H)] : coreVertices H = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · -- `F(X)` is trivial and the base is the only vertex
    induction c using Quotient.inductionOn with
    | _ g =>
      obtain rfl : g = 1 := Subsingleton.elim _ _
      exact (coreBase H).2
  · exact (core_closed H (c, x) (coreEdges_univ H ▸ Set.mem_univ _)).1

variable {H} in
/-- If the core is complete, a walk in the coset graph that starts in the core stays there. -/
theorem stays (hC : Complete (core H)) {a b : Cosets H} {s : List ((cosetGraph H).E × Bool)}
    (hs : (cosetGraph H).IsWalk a s b) (ha : a ∈ coreVertices H) : b ∈ coreVertices H := by
  induction s generalizing a with
  | nil => exact (show a = b from hs) ▸ ha
  | cons p s ih =>
    refine ih hs.2 ?_
    obtain ⟨e, d⟩ := p
    have he : e ∈ coreEdges H := by
      cases d
      · obtain ⟨e', h1, h2⟩ := (hC ⟨a, ha⟩ ((cosetGraph H).lab e)).2
        have h3 := (cosetGraph_folded H e'.1 e h1).2 ((congrArg Subtype.val h2).trans hs.1.symm)
        exact h3 ▸ e'.2
      · obtain ⟨e', h1, h2⟩ := (hC ⟨a, ha⟩ ((cosetGraph H).lab e)).1
        have h3 := (cosetGraph_folded H e'.1 e h1).1 ((congrArg Subtype.val h2).trans hs.1.symm)
        exact h3 ▸ e'.2
    cases d
    · exact (core_closed H e he).1
    · exact (core_closed H e he).2

theorem finite_cosets_iff : H.FiniteIndex ↔ Finite (Cosets H) := by
  rw [(QuotientGroup.quotientRightRelEquivQuotientLeftRel H).finite_iff]
  exact ⟨fun _ => inferInstance, fun _ => Subgroup.finiteIndex_of_finite_quotient⟩

/-- For a finitely generated `H` the index is finite exactly when the core is complete. -/
theorem finiteIndex_iff (hH : H.FG) : H.FiniteIndex ↔ Complete (core H) := by
  rw [finite_cosets_iff]
  constructor
  · intro _ a x
    obtain ⟨⟨e, h1, h2⟩, ⟨e', h3, h4⟩⟩ := cosetGraph_complete H a.1 x
    exact ⟨⟨⟨e, coreEdges_univ H ▸ Set.mem_univ _⟩, h1, Subtype.ext h2⟩,
      ⟨⟨e', coreEdges_univ H ▸ Set.mem_univ _⟩, h3, Subtype.ext h4⟩⟩
  · intro hC
    have h1 := (fg_iff.mp hH).1
    have h2 : coreVertices H = Set.univ := Set.eq_univ_of_forall fun c => by
      obtain ⟨s, hs⟩ := cosetGraph_connected H (coset H 1) c
      exact stays hC hs (coreBase H).2
    have h3 : (coreVertices H).Finite := h1
    rw [h2] at h3
    exact Set.finite_univ_iff.mp h3

/-- `grp.free.core-graph.proof-shortest-walk-to-a-circuit`. For a subgroup `H` of `F(X)` with core
`core H`, the subgraph of the coset graph made of the vertices and edges on reduced closed walks at
the base vertex:
1. the core is connected and folded and has the subgroup `H`, and a reduced word lies in `H` exactly
when it is read along a closed walk at the base of the core;
2. in a connected graph there is, for every cyclically reduced closed walk `C` with at least one
step, a reduced closed walk at the base that passes through every step of `C`; so the vertices and
edges of such walks in the coset graph lie in the core;
3. `H` is finitely generated exactly when the core is finite; if finitely many elements `h i`
generate `H`, the core consists of the base vertex and the closed walks that read the reduced words
`h i`, and it has at most `∑ ℓ(h i)` edges;
4. if the index is finite, the core is the whole coset graph; if `H` is finitely generated, the
index is finite exactly when the core is complete, and then it is the number of vertices of the core;
5. a connected folded based graph with subgroup `H` in which every edge lies on a reduced closed walk
at the base is mapped isomorphically onto the core by its only morphism `η` to the coset graph, and
two such graphs are isomorphic as based graphs by exactly one isomorphism;
and the remark on a vertex that is an end of only one edge. -/
theorem core_graph [DecidableEq X] :
    ((core H).Connected ∧ (core H).Folded ∧ (core H).loops (coreBase H) = H ∧
      ∀ a : FreeGroup X, a ∈ H ↔ ∃ s, (core H).IsWalk (coreBase H) s (coreBase H) ∧
        (core H).label s = a.toWord) ∧
    ((∀ (Δ : XGraph.{u, v, w} X) (v₀ c : Δ.V) (C : List (Δ.E × Bool)), Δ.Connected →
        Δ.IsWalk c C c → C ≠ [] → IsCyclicallyReduced C →
        ∃ W, Δ.IsWalk v₀ W v₀ ∧ IsReduced W ∧ ∀ p ∈ C, p ∈ W) ∧
      ∀ (c : Cosets H) (C : List ((cosetGraph H).E × Bool)), (cosetGraph H).IsWalk c C c →
        C ≠ [] → IsCyclicallyReduced C →
        (∀ p ∈ C, p.1 ∈ coreEdges H) ∧ ∀ z, OnWalk c C z → z ∈ coreVertices H) ∧
    ((H.FG ↔ Finite (core H).V ∧ Finite (core H).E) ∧
      ∀ (m : ℕ) (h : Fin m → FreeGroup X), Subgroup.closure (Set.range h) = H →
        coreEdges H = genEdges H h ∧ coreVertices H = genVertices H h ∧
        Finite (core H).E ∧ Nat.card (core H).E ≤ ∑ i, (h i).toWord.length) ∧
    ((H.FiniteIndex → coreVertices H = Set.univ ∧ coreEdges H = Set.univ) ∧
      (H.FG → (H.FiniteIndex ↔ Complete (core H)) ∧
        (H.FiniteIndex → H.index = Nat.card (core H).V))) ∧
    ((∀ (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V), Δ.Connected → Δ.Folded → Δ.loops v₀ = H →
        EdgesOnCircuits Δ v₀ →
        ∃ η : BasedHom Δ v₀ (cosetGraph H) (coset H 1), (∀ θ, θ = η) ∧
          Function.Injective η.onV ∧ Function.Injective η.onE ∧
          Set.range η.onV = coreVertices H ∧ Set.range η.onE = coreEdges H) ∧
      ∀ (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V) (Δ' : XGraph.{u, v', w'} X) (v₀' : Δ'.V),
        Δ.Connected → Δ.Folded → Δ.loops v₀ = H → EdgesOnCircuits Δ v₀ →
        Δ'.Connected → Δ'.Folded → Δ'.loops v₀' = H → EdgesOnCircuits Δ' v₀' →
        ∃! θ : BasedHom Δ v₀ Δ' v₀', θ.IsIso) ∧
    (∀ (Δ : XGraph.{u, v, w} X) (v₀ z : Δ.V) (e : Δ.E), z ≠ v₀ → Δ.start e ≠ Δ.stop e →
      (Δ.start e = z ∨ Δ.stop e = z) → (∀ e', Δ.start e' = z ∨ Δ.stop e' = z → e' = e) →
      ¬ EdgesOnCircuits Δ v₀) := by
  refine ⟨⟨core_connected H, core_folded H, core_loops H, fun a => ?_⟩,
    ⟨fun Δ v₀ c C hc => circuit hc v₀, fun c C => circuit_in_core H⟩,
    ⟨fg_iff, fun m h hH => ⟨coreEdges_eq hH, coreVertices_eq hH,
      (card_coreEdges_le hH).1.to_subtype, (card_coreEdges_le hH).2⟩⟩,
    ⟨fun hi => ?_, fun hH => ⟨finiteIndex_iff H hH, fun hi => ?_⟩⟩, ⟨?_, ?_⟩,
    fun Δ v₀ z e hz h1 h2 h3 hE => leaf hz h1 h2 h3 (hE e)⟩
  · conv_lhs => rw [← core_loops H]
    exact XGraph.mem_loops_iff (core_folded H)
  · have := (finite_cosets_iff H).mp hi
    exact ⟨coreVertices_univ H, coreEdges_univ H⟩
  · have := (finite_cosets_iff H).mp hi
    rw [← card_vertices H]
    change Nat.card (Cosets H) = Nat.card (coreVertices H)
    rw [coreVertices_univ H]
    exact (Nat.card_congr (Equiv.Set.univ _)).symm
  · rintro Δ v₀ hc hf rfl hE
    have hV := FoldedGraphEmbeds.eta_injective_V (v₀ := v₀) hc hf
    have hE' := FoldedGraphEmbeds.eta_injective_E (v₀ := v₀) hc hf
    exact ⟨FoldedGraphEmbeds.eta hc v₀, fun θ => θ.unique hc (cosetGraph_folded _) _, hV, hE',
      range_onV hc hf rfl hE _, range_onE hf rfl hE _⟩
  · intro Δ v₀ Δ' v₀' hc hf hL hE hc' hf' hL' hE'
    obtain ⟨θ, hθ⟩ : ∃ θ : BasedHom Δ v₀ (core H) (coreBase H), θ.IsIso := by
      subst hL
      exact exists_iso_core hc hf rfl hE (FoldedGraphEmbeds.eta hc v₀)
        (FoldedGraphEmbeds.eta_injective_V hc hf) (FoldedGraphEmbeds.eta_injective_E hc hf)
    obtain ⟨θ', hθ'⟩ : ∃ θ : BasedHom Δ' v₀' (core H) (coreBase H), θ.IsIso := by
      subst hL'
      exact exists_iso_core hc' hf' rfl hE' (FoldedGraphEmbeds.eta hc' v₀')
        (FoldedGraphEmbeds.eta_injective_V hc' hf') (FoldedGraphEmbeds.eta_injective_E hc' hf')
    exact ⟨θ.trans (θ'.symm hθ'), BasedHom.trans_isIso hθ (BasedHom.symm_isIso _ hθ'),
      fun _ _ => BasedHom.unique hc hf' _ _⟩

end Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph
