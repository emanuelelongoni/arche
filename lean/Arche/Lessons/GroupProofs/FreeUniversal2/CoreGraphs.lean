import Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs

universe u v w

variable {X : Type u}

/-! ### The coset graph of a subgroup -/

/-- The right cosets `Hg` of `H` in `F(X)`. -/
abbrev Cosets (H : Subgroup (FreeGroup X)) : Type u := Quotient (QuotientGroup.rightRel H)

variable (H : Subgroup (FreeGroup X))

/-- The coset `Hg`. -/
def coset (g : FreeGroup X) : Cosets H := Quotient.mk _ g

variable {H} in
theorem coset_eq {g g' : FreeGroup X} : coset H g = coset H g' ↔ g' * g⁻¹ ∈ H := by
  unfold coset
  rw [Quotient.eq, QuotientGroup.rightRel_apply]

/-- `Hg ↦ Hga`. -/
def move (a : FreeGroup X) : Cosets H → Cosets H :=
  Quotient.map' (· * a) fun g g' h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h

theorem move_coset (a g : FreeGroup X) : move H a (coset H g) = coset H (g * a) := rfl

theorem move_move (a b : FreeGroup X) (c : Cosets H) :
    move H b (move H a c) = move H (a * b) c := by
  induction c using Quotient.inductionOn with
  | _ g => exact congrArg (coset H) (mul_assoc g a b)

theorem move_one (c : Cosets H) : move H 1 c = c := by
  induction c using Quotient.inductionOn with
  | _ g => exact congrArg (coset H) (mul_one g)

/-- The coset graph `Γ_H`: the vertices are the right cosets of `H`, and for each coset `c` and
each symbol `x` there is one edge labelled `x` from `c` to `c x`. -/
def cosetGraph : XGraph.{u, u, u} X where
  V := Cosets H
  E := Cosets H × X
  start e := e.1
  stop e := move H (of e.2) e.1
  lab e := e.2

theorem cosetGraph_folded : (cosetGraph H).Folded := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  obtain rfl : x = x' := h
  refine ⟨fun h => Prod.ext h rfl, fun h => Prod.ext ?_ rfl⟩
  have h1 := congrArg (move H (of x)⁻¹) (show move H (of x) c = move H (of x) c' from h)
  rwa [move_move, move_move, mul_inv_cancel, move_one, move_one] at h1

/-- A walk in the coset graph from `c` that reads `w` ends at `c w`. -/
theorem walk_end {a b : Cosets H} {s : List ((cosetGraph H).E × Bool)}
    (hs : (cosetGraph H).IsWalk a s b) : b = move H (mk ((cosetGraph H).label s)) a := by
  induction s generalizing a with
  | nil => exact (show a = b from hs).symm.trans (move_one H a).symm
  | cons p s ih =>
    have h1 : (cosetGraph H).to' p = move H (mk [((cosetGraph H).lab p.1, p.2)]) a := by
      rw [← hs.1]
      obtain ⟨⟨c, x⟩, e⟩ := p
      cases e
      · change c = move H (mk [(x, false)]) (move H (of x) c)
        rw [move_move, mk_eq_inv_of, mul_inv_cancel, move_one]
      · rfl
    rw [ih hs.2, h1, move_move, mul_mk]
    rfl

/-- Every word can be read from every vertex of the coset graph. -/
theorem exists_walk (l : List (X × Bool)) (a : Cosets H) :
    ∃ s, (cosetGraph H).IsWalk a s (move H (mk l) a) ∧ (cosetGraph H).label s = l := by
  induction l generalizing a with
  | nil => exact ⟨[], (move_one H a).symm, rfl⟩
  | cons y l ih =>
    have hmk : (mk (y :: l) : FreeGroup X) = mk [y] * mk l := by rw [mul_mk]; rfl
    obtain ⟨s, h1, h2⟩ := ih (move H (mk [y]) a)
    rw [move_move, ← hmk] at h1
    obtain ⟨x, e⟩ := y
    cases e
    · refine ⟨((move H (mk [(x, false)]) a, x), false) :: s, ⟨?_, h1⟩, congrArg _ h2⟩
      change move H (of x) (move H (mk [(x, false)]) a) = a
      rw [move_move, mk_eq_inv_of, inv_mul_cancel, move_one]
    · exact ⟨((a, x), true) :: s, ⟨rfl, h1⟩, congrArg _ h2⟩

/-- An element `g` is read from the vertex `H` to the vertex `H` exactly when `g ∈ H`. -/
theorem move_base (g : FreeGroup X) : move H g (coset H 1) = coset H 1 ↔ g ∈ H := by
  rw [move_coset, one_mul, coset_eq, one_mul, inv_mem_iff]

/-! ### The core -/

/-- The edges that lie on reduced closed walks at the base vertex. -/
def coreEdges : Set (cosetGraph H).E :=
  {e | ∃ s, (cosetGraph H).IsWalk (coset H 1) s (coset H 1) ∧ IsReduced s ∧ ∃ c, (e, c) ∈ s}

/-- The vertices that lie on reduced closed walks at the base vertex. -/
def coreVertices : Set (cosetGraph H).V :=
  {z | ∃ s s', (cosetGraph H).IsWalk (coset H 1) s z ∧ (cosetGraph H).IsWalk z s' (coset H 1) ∧
    IsReduced (s ++ s')}

theorem core_closed : ∀ e ∈ coreEdges H,
    (cosetGraph H).start e ∈ coreVertices H ∧ (cosetGraph H).stop e ∈ coreVertices H := by
  rintro e ⟨s, hs, hr, c, hc⟩
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hc
  obtain ⟨m, h1, h2, h3⟩ := XGraph.isWalk_append.mp hs
  have hfrom : (cosetGraph H).from' (e, c) ∈ coreVertices H :=
    ⟨s₁, (e, c) :: s₂, h2 ▸ h1, ⟨rfl, h3⟩, hr⟩
  have hto : (cosetGraph H).to' (e, c) ∈ coreVertices H :=
    ⟨s₁ ++ [(e, c)], s₂, XGraph.isWalk_append.mpr ⟨m, h1, h2, rfl⟩, h3, by simpa using hr⟩
  cases c
  · exact ⟨hto, hfrom⟩
  · exact ⟨hfrom, hto⟩

/-- `Core(H)`: the vertices and the edges of the coset graph that lie on reduced closed walks at
the vertex `H`. -/
def core : XGraph X := (cosetGraph H).sub (coreVertices H) (coreEdges H) (core_closed H)

/-- The base vertex of the core; it lies on the empty walk. -/
def coreBase : (core H).V := ⟨coset H 1, [], [], rfl, rfl, IsReduced.nil⟩

theorem core_folded : (core H).Folded := XGraph.sub_folded (cosetGraph_folded H)

theorem core_connected : (core H).Connected := by
  -- the initial part of a reduced closed walk through a vertex joins the base to it
  have h (z : (core H).V) : ∃ s, (core H).IsWalk (coreBase H) s z := by
    obtain ⟨z, s, s', h1, h2, h3⟩ := z
    obtain ⟨t, ht, -⟩ := XGraph.walk_to_sub (h := core_closed H) h1 (fun p hp =>
      ⟨s ++ s', XGraph.isWalk_append.mpr ⟨z, h1, h2⟩, h3, p.2, List.mem_append_left _ hp⟩)
      (coreBase H).2 ⟨s, s', h1, h2, h3⟩
    exact ⟨t, ht⟩
  intro a b
  obtain ⟨s, hs⟩ := h a
  obtain ⟨t, ht⟩ := h b
  exact ⟨invRev s ++ t, XGraph.isWalk_append.mpr ⟨_, XGraph.isWalk_invRev hs, ht⟩⟩

/-- The subgroup of the core is `H`. -/
theorem core_loops : (core H).loops (coreBase H) = H := by
  classical
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, h1, h2⟩ := XGraph.walk_of_sub hs
    have h3 := walk_end H h1
    rw [h2] at h3
    exact (move_base H _).mp h3.symm
  · intro hg
    obtain ⟨s, h1, h2⟩ := exists_walk H g.toWord (coset H 1)
    rw [mk_toWord, (move_base H g).mpr hg] at h1
    have h3 : IsReduced s := XGraph.reduced_of_label (Δ := cosetGraph H)
      (by rw [h2]; exact isReduced_toWord)
    obtain ⟨t, h4, h5⟩ := XGraph.walk_to_sub (h := core_closed H) h1
      (fun p hp => ⟨s, h1, h3, p.2, hp⟩) (coreBase H).2 (coreBase H).2
    exact ⟨t, h4, by rw [show (core H).label t = _ from h5, h2, mk_toWord]⟩

/-- A connected graph with finitely many edges has finitely many vertices. -/
theorem finite_vertices {Δ : XGraph.{u, v, w} X} (hc : Δ.Connected) (v₀ : Δ.V) [Finite Δ.E] :
    Finite Δ.V := by
  have hfin : ({v₀} ∪ (Set.range Δ.start ∪ Set.range Δ.stop) : Set Δ.V).Finite :=
    (Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))
  refine Set.finite_univ_iff.mp (hfin.subset fun z _ => ?_)
  obtain ⟨s, hs⟩ := hc z v₀
  cases s with
  | nil => exact Or.inl hs
  | cons p s =>
    rw [← hs.1]
    obtain ⟨e, c⟩ := p
    cases c
    · exact Or.inr (Or.inr ⟨e, rfl⟩)
    · exact Or.inr (Or.inl ⟨e, rfl⟩)

/-- If `H` is finitely generated, its core is finite: all reduced closed walks at the base run
along the closed walks that read the generators. -/
theorem core_finite (hH : H.FG) : Finite (core H).E ∧ Finite (core H).V := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH
  choose W hW hlab using fun g : FreeGroup X => exists_walk H g.toWord (coset H 1)
  -- the edges on the walks that read the generators
  let U : Set (cosetGraph H).E := ⋃ g ∈ S, {e | ∃ p ∈ W g, p.1 = e}
  have hU : U.Finite := S.finite_toSet.biUnion fun g _ =>
    ((W g).toFinset.finite_toSet.image Prod.fst).subset (by
      rintro e ⟨p, hp, rfl⟩
      exact ⟨p, by simpa using hp, rfl⟩)
  -- every element of `H` is read along a closed walk inside `U`
  have hread : ∀ g ∈ H, ∃ s, (cosetGraph H).IsWalk (coset H 1) s (coset H 1) ∧
      (∀ p ∈ s, p.1 ∈ U) ∧ mk ((cosetGraph H).label s) = g := by
    intro g hg
    rw [← hS] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      have hgH : g ∈ H := hS ▸ Subgroup.subset_closure hg
      have h1 := hW g
      rw [mk_toWord, (move_base H g).mpr hgH] at h1
      exact ⟨W g, h1, fun p hp => Set.mem_biUnion hg ⟨p, hp, rfl⟩, by rw [hlab, mk_toWord]⟩
    | one => exact ⟨[], rfl, by simp, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨s, h1, h2, rfl⟩ := ha
      obtain ⟨t, h3, h4, rfl⟩ := hb
      refine ⟨s ++ t, XGraph.isWalk_append.mpr ⟨_, h1, h3⟩, fun p hp => ?_, by
        rw [XGraph.label_append, mul_mk]⟩
      exact (List.mem_append.mp hp).elim (h2 p) (h4 p)
    | inv a _ ha =>
      obtain ⟨s, h1, h2, rfl⟩ := ha
      refine ⟨invRev s, XGraph.isWalk_invRev h1, fun p hp => ?_, by
        rw [XGraph.mk_label, XGraph.mk_label, ← inv_mk, map_inv]⟩
      rw [invRev, List.mem_reverse, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact h2 q hq
  -- delete the backtracks: a reduced closed walk is what is left of such a walk
  have hle : coreEdges H ⊆ U := by
    rintro e ⟨s, hs, hr, c, hc⟩
    have hgH : mk ((cosetGraph H).label s) ∈ H := (move_base H _).mp (walk_end H hs).symm
    obtain ⟨t, h1, h2, h3⟩ := hread _ hgH
    have hred := XGraph.label_reduced (cosetGraph_folded H) hs hr
    have h4 : Red ((cosetGraph H).label t) ((cosetGraph H).label s) := by
      have h5 := reduce.red (L := (cosetGraph H).label t)
      rwa [← toWord_mk, h3, toWord_mk, hred.reduce_eq] at h5
    obtain ⟨t', h5, h6, h7⟩ := XGraph.red_lift (cosetGraph_folded H) h1 h4
    obtain rfl := XGraph.walk_unique (cosetGraph_folded H) h6 hs h7
    exact h2 _ (h5.sublist.subset hc)
  have hE : Finite (core H).E := (hU.subset hle).to_subtype
  exact ⟨hE, finite_vertices (core_connected H) (coreBase H)⟩

end Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
