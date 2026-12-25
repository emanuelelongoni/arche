import Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds
import Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis
import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.TreeTransversal

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

universe u v w

variable {X : Type u} {Δ : XGraph.{u, v, w} X} {v₀ : Δ.V} {Y : Set Δ.E}

theorem treeLabel_reduced (hf : Δ.Folded) (h : IsSpanningTree Δ v₀ Y) (z : Δ.V) :
    IsReduced (treeLabel h z) := XGraph.label_reduced hf (h.isWalk z) (h.reduced z)

/-- The set `T = T_Y` of the tree labels, as elements of `F(X)`. -/
noncomputable def labels (h : IsSpanningTree Δ v₀ Y) : Set (FreeGroup X) :=
  Set.range fun z => mk (treeLabel h z)

/-- The claim in the text: `t_u x ∈ T` if and only if `e ∈ Y`, for an edge `e` from `u` labelled
`x`. -/
theorem mem_tree_iff (hf : Δ.Folded) (h : IsSpanningTree Δ v₀ Y) (e : Δ.E) :
    e ∈ Y ↔ mk (treeLabel h (Δ.start e)) * of (Δ.lab e) ∈ labels h := by
  constructor
  · exact fun he => ⟨Δ.stop e, (h.value_step he).symm⟩
  rintro ⟨z, hz⟩
  have hz' : mk (treeLabel h z) = mk (treeLabel h (Δ.start e) ++ [(Δ.lab e, true)]) := by
    rw [← mul_mk]; exact hz
  by_cases hr : IsReduced (treeLabel h (Δ.start e) ++ [(Δ.lab e, true)])
  · -- the word `t x` is a tree label, and its tree walk ends with the step along `e`
    have h1 : Δ.label (h.walk z) = _ := eq_of_mk (treeLabel_reduced hf h z) hr hz'
    obtain ⟨s, s', h2, h3, h4⟩ := List.map_eq_append_iff.mp h1
    obtain ⟨p, rfl, h5⟩ := List.map_eq_singleton_iff.mp h4
    obtain ⟨m, h6, h7⟩ := h.walk_prefix h2
    have h8 : s = h.walk (Δ.start e) := XGraph.walk_unique hf (h6 ▸ h.isWalk m) (h.isWalk _) h3
    have h9 : m = Δ.start e := end_unique (h6 ▸ h.isWalk m) (h8 ▸ h.isWalk _)
    have h10 : p = (e, true) := XGraph.step_unique hf (h7.1.trans h9) h5
    have h11 := h.inside z p (by rw [h2]; simp)
    rwa [h10] at h11
  · -- the word `t` ends with `x⁻¹`; the last step of its tree walk goes backwards along `e`
    obtain ⟨a, ha, hax⟩ : ∃ a ∈ (treeLabel h (Δ.start e)).getLast?, (Δ.lab e, true) = bar a := by
      by_contra! hall
      exact hr (isReduced_append.mpr ⟨treeLabel_reduced hf h _, IsReduced.singleton,
        fun a ha b hb => by
          obtain rfl : (Δ.lab e, true) = b := by simpa using hb
          exact hall a ha⟩)
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp ha
    obtain ⟨s, s', h2, -, h4⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨p, rfl, h5⟩ := List.map_eq_singleton_iff.mp h4
    obtain ⟨m, -, h7⟩ := h.walk_prefix h2
    have h8 : bar p = (e, true) := by
      refine XGraph.step_unique hf ((from_bar p).trans h7.2) ?_
      change (Δ.lab p.1, !p.2) = (Δ.lab e, true)
      rw [hax, ← h5]
      rfl
    have h11 := h.inside _ p (by rw [h2]; simp)
    exact (show p.1 = e from congrArg Prod.fst h8) ▸ h11

section Complete

variable (hf : Δ.Folded) (hΔ : Complete Δ) (h : IsSpanningTree Δ v₀ Y)

/-- The bijection `η` from the vertices to the right cosets of `H = L(Δ, v₀)`. -/
noncomputable def vertexEquiv : Δ.V ≃ Cosets (Δ.loops v₀) :=
  Equiv.ofBijective _ (eta_isIso (v₀ := v₀) h.connected hf hΔ).1

/-- The representative of a coset: the tree label of the vertex that corresponds to it. -/
noncomputable def rep (c : Cosets (Δ.loops v₀)) : FreeGroup X :=
  mk (treeLabel h ((vertexEquiv hf hΔ h).symm c))

theorem rep_vertex (z : Δ.V) : rep hf hΔ h (vertexEquiv hf hΔ h z) = mk (treeLabel h z) := by
  rw [rep, Equiv.symm_apply_apply]

theorem range_rep : Set.range (rep hf hΔ h) = labels h :=
  (vertexEquiv hf hΔ h).symm.surjective.range_comp fun z => mk (treeLabel h z)

/-- The tree labels are a Schreier transversal of `H`. -/
theorem rep_isSchreier : IsSchreier (Δ.loops v₀) (rep hf hΔ h) where
  mem c := by
    have h1 : vertexEquiv hf hΔ h ((vertexEquiv hf hΔ h).symm c) = _ :=
      eta_onV h.connected (h.isWalk ((vertexEquiv hf hΔ h).symm c))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  pre c l l' hl hc := by
    have h1 : Δ.label (h.walk ((vertexEquiv hf hΔ h).symm c)) = l ++ l' :=
      eq_of_mk (treeLabel_reduced hf h _) hl hc
    obtain ⟨s, s', h2, h3, -⟩ := List.map_eq_append_iff.mp h1
    obtain ⟨m, h4, -⟩ := h.walk_prefix h2
    rw [range_rep, ← h3, h4]
    exact ⟨m, rfl⟩

/-- An edge labelled `x` from `u` to `v`: the coset of `v` is that of `u`, moved by `x`. -/
theorem move_vertex (e : Δ.E) : move (Δ.loops v₀) (of (Δ.lab e))
    (vertexEquiv hf hΔ h (Δ.start e)) = vertexEquiv hf hΔ h (Δ.stop e) :=
  (eta h.connected v₀).stop_eq e

/-- `g_e = t x (rep (t x))⁻¹ = γ(t, x)`. -/
theorem gen_eq (e : Δ.E) :
    gen (rep hf hΔ h) (vertexEquiv hf hΔ h (Δ.start e)) (Δ.lab e) = mk (edgeWord h e) := by
  rw [gen, move_vertex, rep_vertex, rep_vertex, edgeWord, inv_mk, of, mul_mk, mul_mk,
    List.append_assoc]
  rfl

/-- The pairs `(t, x)` with `t x ∉ T` correspond to the edges outside the tree. -/
noncomputable def pairsEquiv : Pairs (rep hf hΔ h) ≃ {e // e ∉ Y} :=
  ((Equiv.ofBijective _ (eta_isIso (v₀ := v₀) h.connected hf hΔ).2).subtypeEquiv fun e => by
    rw [mem_tree_iff hf h e, ← range_rep hf hΔ h, ← rep_vertex hf hΔ h]
    rfl).symm

theorem pairsEquiv_symm (e : {e // e ∉ Y}) : ((pairsEquiv hf hΔ h).symm e).1 =
    (vertexEquiv hf hΔ h (Δ.start e.1), Δ.lab e.1) := rfl

end Complete

/-- `grp.free.basis-from-spanning-tree.proof-schreier-basis-of-the-tree-transversal`, for the
statement `grp.free.basis-from-spanning-tree-in-complete-graphs`.
Let `Y` be a spanning tree of a complete folded based `X`-graph (which is then connected) with
subgroup `H`, `t_z` the label of the tree walk to `z`, and `g_e = t_u x t_v⁻¹` for an edge `e` from `u` to
`v` labelled `x`. Then `g_e ∈ H`; `e ∈ Y` exactly when `t_u x` is one of the elements `t_z`, and then
`g_e = 1`; for `e ∉ Y` the word `t_u x t_v⁻¹` is reduced as written; the `g_e` with `e ∉ Y` are pairwise
different and are a free basis of `H`; if the graph is finite, the basis has `|E| - |V| + 1`
elements. -/
theorem basis_in_complete_graphs (hf : Δ.Folded) (hΔ : Complete Δ)
    (h : IsSpanningTree Δ v₀ Y) :
    (∀ e, mk (edgeWord h e) ∈ Δ.loops v₀) ∧
    (∀ e, e ∈ Y ↔ mk (treeLabel h (Δ.start e)) * of (Δ.lab e) ∈
      Set.range fun z => mk (treeLabel h z)) ∧
    (∀ e ∈ Y, mk (edgeWord h e) = 1) ∧
    (∀ e ∉ Y, IsReduced (edgeWord h e)) ∧
    (∀ e ∉ Y, ∀ e' ∉ Y, mk (edgeWord h e) = mk (edgeWord h e') → e = e') ∧
    (∃ b : FreeGroupBasis {e // e ∉ Y} (Δ.loops v₀), ∀ e, (b e : FreeGroup X) =
      mk (edgeWord h e.1)) ∧
    (Finite Δ.V → Finite Δ.E → ∃ n : ℕ, n + Nat.card Δ.V = Nat.card Δ.E + 1 ∧
      Nat.card {e // e ∉ Y} = n ∧ Nonempty (FreeGroupBasis (Fin n) (Δ.loops v₀))) := by
  classical
  have hT := rep_isSchreier hf hΔ h
  have hmem (e : Δ.E) : rep hf hΔ h (vertexEquiv hf hΔ h (Δ.start e)) * of (Δ.lab e) ∈
      Set.range (rep hf hΔ h) ↔ e ∈ Y := by
    rw [mem_tree_iff hf h e, range_rep, rep_vertex]
  obtain ⟨b₀, hb₀⟩ := hT.exists_basis
  let b := b₀.reindex (pairsEquiv hf hΔ h)
  have hb (e : {e // e ∉ Y}) : (b e : FreeGroup X) = mk (edgeWord h e.1) := by
    change ((b₀ ((pairsEquiv hf hΔ h).symm e) : Δ.loops v₀) : FreeGroup X) = _
    rw [hb₀, pairsEquiv_symm, gen_eq]
  refine ⟨fun e => gen_eq hf hΔ h e ▸ hT.gen_mem _ _, mem_tree_iff hf h, fun e he => ?_,
    fun e he => ?_, fun e he e' he' hee => ?_, ⟨b, hb⟩, fun _ _ => ?_⟩
  · rw [← gen_eq hf hΔ h, hT.gen_eq_one_iff]
    exact (hmem e).mpr he
  · have h1 := hT.gen_reduced (mt (hmem e).mp he)
    rwa [move_vertex, rep_vertex, rep_vertex, toWord_mk, toWord_mk,
      (treeLabel_reduced hf h _).reduce_eq, (treeLabel_reduced hf h _).reduce_eq] at h1
  · rw [← hb ⟨e, he⟩, ← hb ⟨e', he'⟩] at hee
    exact congrArg Subtype.val (b.injective (Subtype.ext hee))
  · exact ⟨_, h.card_outside, rfl, ⟨b.reindex (Finite.equivFin _)⟩⟩

end Arche.Lessons.GroupProofs.FreeGraphs1.TreeTransversal
