import Arche.Lessons.GroupProofs.FreeGraphs1.Shared
import Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.EdgesOutsideTheTree

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion

universe u v w

variable {X : Type u} {Δ : XGraph.{u, v, w} X} {v₀ : Δ.V} {Y : Set Δ.E}
variable (h : IsSpanningTree Δ v₀ Y)

/-- `g(s) = t_u y t_v⁻¹` for a step `s` from `u` to `v` that reads `y`. -/
noncomputable def g (p : Δ.E × Bool) : FreeGroup X :=
  mk (treeLabel h (Δ.from' p)) * mk [(Δ.lab p.1, p.2)] * (mk (treeLabel h (Δ.to' p)))⁻¹

theorem mk_edgeWord (e : Δ.E) : mk (edgeWord h e) = g h (e, true) := by
  change _ = mk (treeLabel h (Δ.start e)) * mk [(Δ.lab e, true)] *
    (mk (treeLabel h (Δ.stop e)))⁻¹
  rw [inv_mk, mul_mk, mul_mk, edgeWord, List.append_assoc]
  rfl

theorem g_false (e : Δ.E) : g h (e, false) = (g h (e, true))⁻¹ := by
  change mk (treeLabel h (Δ.stop e)) * (of (Δ.lab e))⁻¹ * (mk (treeLabel h (Δ.start e)))⁻¹ =
    (mk (treeLabel h (Δ.start e)) * of (Δ.lab e) * (mk (treeLabel h (Δ.stop e)))⁻¹)⁻¹
  simp [mul_assoc]

/-- Equation (1) of the text: `t_u w t_v⁻¹ = g(s₁) ⋯ g(s_r)` for a walk from `u` to `v` with
steps `s₁, …, s_r` and label `w`. -/
theorem telescope {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b) :
    mk (treeLabel h a) * mk (Δ.label s) * (mk (treeLabel h b))⁻¹ = (s.map (g h)).prod := by
  induction s generalizing a with
  | nil =>
    obtain rfl : a = b := hs
    rw [show mk (Δ.label []) = (1 : FreeGroup X) from rfl, mul_one, mul_inv_cancel]
    rfl
  | cons p s ih =>
    have h1 : (mk (Δ.label (p :: s)) : FreeGroup X) =
        mk [(Δ.lab p.1, p.2)] * mk (Δ.label s) := by rw [mul_mk]; rfl
    rw [List.map_cons, List.prod_cons, ← ih hs.2, h1, g, hs.1]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Statement 1: `g_e` lies in the subgroup. -/
theorem g_mem (p : Δ.E × Bool) : g h p ∈ Δ.loops v₀ := by
  refine ⟨h.walk (Δ.from' p) ++ ([p] ++ invRev (h.walk (Δ.to' p))), XGraph.isWalk_append.mpr
    ⟨_, h.isWalk _, rfl, XGraph.isWalk_invRev (h.isWalk _)⟩, ?_⟩
  rw [XGraph.label_append, XGraph.label_append, label_invRev, ← mul_mk, ← mul_mk, ← inv_mk,
    ← mul_assoc]
  rfl

/-- Statement 1: `g_e = 1` for an edge of the tree. -/
theorem g_tree {p : Δ.E × Bool} (hp : p.1 ∈ Y) : g h p = 1 := by
  have h1 : g h (p.1, true) = 1 := by
    change mk (treeLabel h (Δ.start p.1)) * of (Δ.lab p.1) *
      (mk (treeLabel h (Δ.stop p.1)))⁻¹ = 1
    rw [mul_inv_eq_one]
    exact h.value_step hp
  obtain ⟨e, c⟩ := p
  cases c
  · rw [g_false, h1, inv_one]
  · exact h1

/-- Statement 2: for an edge outside the tree the walk "to the start, along `e`, back from the
end" does not backtrack. -/
theorem edge_walk_reduced {e : Δ.E} (he : e ∉ Y) :
    IsReduced (h.walk (Δ.start e) ++ (e, true) :: invRev (h.walk (Δ.stop e))) := by
  have hne {z : Δ.V} {q : Δ.E × Bool} (hq : q ∈ h.walk z) : q.1 ≠ e := fun h0 =>
    he (h0 ▸ h.inside z q hq)
  rw [isReduced_append, ← List.singleton_append, isReduced_append]
  refine ⟨h.reduced _, ⟨IsReduced.singleton, isReduced_invRev (h.reduced _), ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain rfl : (e, true) = a := by simpa using ha
    have hb' := List.mem_of_mem_head? hb
    rw [invRev, List.mem_reverse, List.mem_map] at hb'
    obtain ⟨q, hq, rfl⟩ := hb'
    exact hne hq (congrArg Prod.fst hab)
  · intro a ha b hb hab
    obtain rfl : (e, true) = b := by simpa using hb
    exact hne (List.mem_of_mem_getLast? ha) (congrArg Prod.fst hab).symm

theorem edgeWord_reduced (hf : Δ.Folded) {e : Δ.E} (he : e ∉ Y) : IsReduced (edgeWord h e) := by
  have h1 : Δ.IsWalk v₀ (h.walk (Δ.start e) ++ (e, true) :: invRev (h.walk (Δ.stop e))) v₀ :=
    XGraph.isWalk_append.mpr ⟨_, h.isWalk _, rfl, XGraph.isWalk_invRev (h.isWalk _)⟩
  have h2 := XGraph.label_reduced hf h1 (edge_walk_reduced h he)
  rw [XGraph.label_append, show Δ.label ((e, true) :: invRev (h.walk (Δ.stop e))) =
    (Δ.lab e, true) :: Δ.label (invRev (h.walk (Δ.stop e))) from rfl, label_invRev] at h2
  exact h2

include h in
/-- Travel inside the tree: a reduced walk `τ(p, q)` along edges of `Y`, empty for `p = q`. -/
theorem exists_travel (p q : Δ.V) : ∃ s, Δ.IsWalk p s q ∧ IsReduced s ∧ (∀ r ∈ s, r.1 ∈ Y) ∧
    (p = q → s = []) := by
  by_cases hpq : p = q
  · exact ⟨[], hpq, IsReduced.nil, by simp, fun _ => rfl⟩
  · obtain ⟨s, h1, h2, -, h3⟩ := exists_reduced
      (XGraph.isWalk_append.mpr ⟨_, XGraph.isWalk_invRev (h.isWalk p), h.isWalk q⟩)
    refine ⟨s, h1, h2, fun r hr => ?_, fun h0 => (hpq h0).elim⟩
    rcases List.mem_append.mp (h3 r hr) with h4 | h4
    · rw [invRev, List.mem_reverse, List.mem_map] at h4
      obtain ⟨r', hr', rfl⟩ := h4
      exact h.inside p r' hr'
    · exact h.inside q r h4

/-- The walk `Z` of the text, from any vertex `a`: for steps `s₁, …, s_n` along edges outside the
tree, none followed by its inverse, there is a reduced walk from `a` to the base that crosses
`s₁, …, s_n` in turn and travels inside the tree in between. Its first step is along an edge of
the tree, or it is `s₁`. -/
theorem exists_Z (l : List ({e // e ∉ Y} × Bool)) (hl : IsReduced l) (a : Δ.V) :
    ∃ Z : List (Δ.E × Bool), Δ.IsWalk a Z v₀ ∧ IsReduced Z ∧ l.length ≤ Z.length ∧
      (Z.map (g h)).prod = value (fun e : {e // e ∉ Y} => g h (e.1, true)) l ∧
      ∀ p ∈ Z.head?, p.1 ∈ Y ∨ ∃ q ∈ l.head?, p = (q.1.1, q.2) := by
  -- tree steps have value `1`
  have hone (s : List (Δ.E × Bool)) (hs : ∀ r ∈ s, r.1 ∈ Y) : (s.map (g h)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact g_tree h (hs r hr)
  induction l generalizing a with
  | nil =>
    obtain ⟨s, h1, h2, h3, -⟩ := exists_travel h a v₀
    exact ⟨s, h1, h2, Nat.zero_le _, hone s h3,
      fun p hp => Or.inl (h3 p (List.mem_of_mem_head? hp))⟩
  | cons y l ih =>
    obtain ⟨⟨e, he⟩, c⟩ := y
    have hl' : IsReduced ([(⟨e, he⟩, c)] ++ l) := hl
    rw [isReduced_append] at hl'
    obtain ⟨Z, h1, h2, h3, h4, h5⟩ := ih hl'.2.1 (Δ.to' (e, c))
    obtain ⟨s, h6, h7, h8, -⟩ := exists_travel h a (Δ.from' (e, c))
    refine ⟨s ++ ((e, c) :: Z), XGraph.isWalk_append.mpr ⟨_, h6, rfl, h1⟩, ?_, ?_, ?_, ?_⟩
    · rw [isReduced_append, ← List.singleton_append, isReduced_append]
      refine ⟨h7, ⟨IsReduced.singleton, h2, ?_⟩, ?_⟩
      · -- after `s_i` comes a tree step, or `s_{i+1}` directly
        intro p hp q hq hqp
        obtain rfl : (e, c) = p := by simpa using hp
        rcases h5 q hq with h9 | ⟨r, hr, h9⟩
        · exact he (by rw [hqp] at h9; exact h9)
        · refine hl'.2.2 (⟨e, he⟩, c) (by simp) r hr ?_
          rw [h9] at hqp
          exact Prod.ext (Subtype.ext (Prod.mk.inj hqp).1) (Prod.mk.inj hqp).2
      · intro p hp q hq hqp
        obtain rfl : (e, c) = q := by simpa using hq
        have h9 := h8 p (List.mem_of_mem_getLast? hp)
        exact he ((show e = p.1 from congrArg Prod.fst hqp) ▸ h9)
    · simp only [List.length_append, List.length_cons]
      omega
    · rw [List.map_append, List.prod_append, hone s h8, one_mul, List.map_cons, List.prod_cons,
        h4, value, value, List.map_cons, List.prod_cons]
      congr 1
      cases c
      · exact g_false h e
      · rfl
    · intro p hp
      cases s with
      | nil => exact Or.inr ⟨(⟨e, he⟩, c), rfl, by simpa using hp.symm⟩
      | cons r s =>
        obtain rfl : r = p := by simpa using hp
        exact Or.inl (h8 r (by simp))

/-- Equation (2) of the text: a non-empty reduced product of the `g_e`, `e ∉ Y`, is not `1`,
because it is the value of the label of the reduced closed walk `Z`. -/
theorem no_relation (hf : Δ.Folded) (l : List ({e // e ∉ Y} × Bool)) (hl : IsReduced l)
    (hne : l ≠ []) : value (fun e : {e // e ∉ Y} => g h (e.1, true)) l ≠ 1 := by
  obtain ⟨Z, h1, h2, h3, h4, -⟩ := exists_Z h l hl v₀
  intro h5
  have h6 := telescope h h1
  have h7 : mk (treeLabel h v₀) = 1 := by rw [treeLabel, h.walk_base]; rfl
  rw [h7, one_mul, inv_one, mul_one, h4, h5] at h6
  have h8 : Δ.label Z = [] := eq_of_mk (XGraph.label_reduced hf h1 h2) IsReduced.nil h6
  rw [List.map_eq_nil_iff.mp h8] at h3
  exact hne (List.length_eq_zero_iff.mp (Nat.le_zero.mp h3))

/-- Generation: the `g_e` with `e ∉ Y` generate the subgroup of the graph. -/
theorem closure_eq :
    Subgroup.closure (Set.range fun e : {e // e ∉ Y} => g h (e.1, true)) = Δ.loops v₀ := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨e, rfl⟩
    exact g_mem h _
  · rintro _ ⟨s, hs, rfl⟩
    have h6 := telescope h hs
    have h7 : mk (treeLabel h v₀) = 1 := by rw [treeLabel, h.walk_base]; rfl
    rw [h7, one_mul, inv_one, mul_one] at h6
    rw [h6]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨⟨e, c⟩, -, rfl⟩ := List.mem_map.mp hx
    by_cases he : e ∈ Y
    · rw [g_tree h he]
      exact one_mem _
    · have h8 : g h (e, true) ∈
          Subgroup.closure (Set.range fun e : {e // e ∉ Y} => g h (e.1, true)) :=
        Subgroup.subset_closure ⟨⟨e, he⟩, rfl⟩
      cases c
      · rw [g_false]
        exact inv_mem h8
      · exact h8

/-- `grp.free.basis-from-spanning-tree.proof-edges-outside-the-tree-survive`.
Let `Y` be a spanning tree of a folded based `X`-graph (which is then connected), `t_z` the label of
the tree walk to `z`, and `g_e = t_u x t_v⁻¹` for an edge `e` from `u` to `v` labelled `x`; so `g_e` is
the value of the word `edgeWord h e`. Then:
1. `g_e ∈ H = L(Δ, v₀)`, and `g_e = 1` for `e ∈ Y`;
2. for `e ∉ Y` the word `t_u x t_v⁻¹` is reduced as written, and `g_e ≠ 1`;
3. the `g_e` with `e ∉ Y` are pairwise different and are a free basis of `H`;
4. if the graph is finite, this basis has `|E| - |V| + 1` elements. -/
theorem basis_from_spanning_tree (hf : Δ.Folded) (h : IsSpanningTree Δ v₀ Y) :
    (∀ e, mk (edgeWord h e) ∈ Δ.loops v₀ ∧ (e ∈ Y → mk (edgeWord h e) = 1)) ∧
    (∀ e ∉ Y, IsReduced (edgeWord h e) ∧ mk (edgeWord h e) ≠ 1) ∧
    (∀ e ∉ Y, ∀ e' ∉ Y, mk (edgeWord h e) = mk (edgeWord h e') → e = e') ∧
    (∃ b : FreeGroupBasis {e // e ∉ Y} (Δ.loops v₀), ∀ e, (b e : FreeGroup X) =
      mk (edgeWord h e.1)) ∧
    (Finite Δ.V → Finite Δ.E → ∃ n : ℕ, n + Nat.card Δ.V = Nat.card Δ.E + 1 ∧
      Nat.card {e // e ∉ Y} = n ∧ Nonempty (FreeGroupBasis (Fin n) (Δ.loops v₀))) := by
  obtain ⟨b, hb⟩ := exists_basis _ _ (closure_eq h) (no_relation h hf)
  refine ⟨fun e => ?_, fun e he => ⟨edgeWord_reduced h hf he, fun h1 => ?_⟩,
    fun e he e' he' hee => ?_, ⟨b, fun e => by rw [hb, mk_edgeWord]⟩, fun _ _ => ?_⟩
  · rw [mk_edgeWord]
    exact ⟨g_mem h _, fun he => g_tree h he⟩
  · have := eq_of_mk (edgeWord_reduced h hf he) IsReduced.nil h1
    simp [edgeWord] at this
  · -- the product `g_e g_e'⁻¹` is an instance of (2)
    by_contra hne
    refine no_relation h hf [(⟨e, he⟩, true), (⟨e', he'⟩, false)] ?_ (by simp) ?_
    · exact List.isChain_pair.mpr fun h1 => (hne (congrArg Subtype.val h1)).elim
    · rw [mk_edgeWord, mk_edgeWord] at hee
      simp [value, hee]
  · exact ⟨_, h.card_outside, rfl, ⟨b.reindex (Finite.equivFin _)⟩⟩

end Arche.Lessons.GroupProofs.FreeGraphs1.EdgesOutsideTheTree
