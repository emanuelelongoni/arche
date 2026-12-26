import Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
import Arche.Lessons.GroupProofs.FreeWords1.Shared

/-! Complete graphs, morphisms of based graphs, and spanning trees given as sets of edges, for the
labelled graphs of `FreeUniversal2.Graphs`. A list of steps is *reduced* in the sense of Mathlib's
`FreeGroup.IsReduced`: no step is followed by its inverse. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.Shared

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared

universe u v w v' w' v'' w''

variable {X : Type u} {Δ : XGraph.{u, v, w} X} {Δ' : XGraph.{u, v', w'} X}
  {Δ'' : XGraph.{u, v'', w''} X}

/-! ### Steps and walks -/

theorem from_bar (p : Δ.E × Bool) : Δ.from' (bar p) = Δ.to' p := by
  obtain ⟨e, c⟩ := p
  cases c <;> rfl

theorem to_bar (p : Δ.E × Bool) : Δ.to' (bar p) = Δ.from' p := by
  obtain ⟨e, c⟩ := p
  cases c <;> rfl

/-- The end of a walk is determined by its start and its steps. -/
theorem end_unique {a b b' : Δ.V} {s : List (Δ.E × Bool)} (h : Δ.IsWalk a s b)
    (h' : Δ.IsWalk a s b') : b = b' := by
  induction s generalizing a with
  | nil => exact (show a = b from h).symm.trans h'
  | cons p s ih => exact ih h.2 h'.2

theorem start_unique {a a' b : Δ.V} {s : List (Δ.E × Bool)} (h : Δ.IsWalk a s b)
    (h' : Δ.IsWalk a' s b) : a = a' := by
  cases s with
  | nil => exact (show a = b from h).trans (show a' = b from h').symm
  | cons p s => exact h.1.symm.trans h'.1

/-- Deleting a backtrack leaves a walk with the same ends. -/
theorem walk_step {a b : Δ.V} {s s' : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    (h : Red.Step s s') : Δ.IsWalk a s' b := by
  cases h with
  | @not s₁ s₂ e c =>
    obtain ⟨m, h1, h2, h3, h4⟩ := XGraph.isWalk_append.mp hs
    have h5 : Δ.to' (e, !c) = m := (to_bar (e, c)).trans h2
    exact XGraph.isWalk_append.mpr ⟨m, h1, h5 ▸ h4⟩

theorem walk_red {a b : Δ.V} {s s' : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    (h : Red s s') : Δ.IsWalk a s' b := by
  induction h with
  | refl => exact hs
  | tail _ step ih => exact walk_step ih step

/-- Deleting backtracks until none is left: the ends and the element of `F(E)` stay, and no step is
added. -/
theorem exists_reduced {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b) :
    ∃ s', Δ.IsWalk a s' b ∧ IsReduced s' ∧ mk s' = mk s ∧ ∀ p ∈ s', p ∈ s := by
  classical
  have h : Red s (reduce s) := reduce.red
  exact ⟨reduce s, walk_red hs h, isReduced_iff_reduce_eq.mpr reduce.idem, reduce.self,
    fun p hp => h.sublist.subset hp⟩

theorem label_invRev (s : List (Δ.E × Bool)) : Δ.label (invRev s) = invRev (Δ.label s) := by
  simp [XGraph.label, invRev]

/-! ### Complete graphs and morphisms -/

/-- For every vertex and every symbol `x` an edge labelled `x` starts there and one ends there. -/
def Complete (Δ : XGraph.{u, v, w} X) : Prop :=
  ∀ (a : Δ.V) (x : X), (∃ e, Δ.lab e = x ∧ Δ.start e = a) ∧ ∃ e, Δ.lab e = x ∧ Δ.stop e = a

/-- In a complete graph every word can be read from every vertex. -/
theorem Complete.exists_walk (h : Complete Δ) (l : List (X × Bool)) (a : Δ.V) :
    ∃ b s, Δ.IsWalk a s b ∧ Δ.label s = l := by
  induction l generalizing a with
  | nil => exact ⟨a, [], rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨x, c⟩ := y
    obtain ⟨p, hp, hl⟩ : ∃ p : Δ.E × Bool, Δ.from' p = a ∧ (Δ.lab p.1, p.2) = (x, c) := by
      cases c
      · obtain ⟨e, h1, h2⟩ := (h a x).2
        exact ⟨(e, false), h2, by rw [h1]⟩
      · obtain ⟨e, h1, h2⟩ := (h a x).1
        exact ⟨(e, true), h2, by rw [h1]⟩
    obtain ⟨b, s, h1, h2⟩ := ih (Δ.to' p)
    exact ⟨b, p :: s, ⟨hp, h1⟩, by rw [← h2, ← hl]; rfl⟩

/-- A morphism of based graphs: a map of vertices and a map of edges that keep starts, ends,
labels and the base vertex. -/
@[ext] structure BasedHom (Δ : XGraph.{u, v, w} X) (a : Δ.V) (Δ' : XGraph.{u, v', w'} X)
    (a' : Δ'.V) where
  onV : Δ.V → Δ'.V
  onE : Δ.E → Δ'.E
  start_eq : ∀ e, Δ'.start (onE e) = onV (Δ.start e)
  stop_eq : ∀ e, Δ'.stop (onE e) = onV (Δ.stop e)
  lab_eq : ∀ e, Δ'.lab (onE e) = Δ.lab e
  base : onV a = a'

namespace BasedHom

variable {a : Δ.V} {a' : Δ'.V} {a'' : Δ''.V}

/-- An isomorphism is a morphism that is bijective on vertices and on edges. -/
def IsIso (θ : BasedHom Δ a Δ' a') : Prop :=
  Function.Bijective θ.onV ∧ Function.Bijective θ.onE

/-- The image of a list of steps. -/
def onSteps (θ : BasedHom Δ a Δ' a') (s : List (Δ.E × Bool)) : List (Δ'.E × Bool) :=
  s.map fun p => (θ.onE p.1, p.2)

/-- A morphism carries a walk to a walk. -/
theorem walk (θ : BasedHom Δ a Δ' a') {b c : Δ.V} {s : List (Δ.E × Bool)}
    (h : Δ.IsWalk b s c) : Δ'.IsWalk (θ.onV b) (θ.onSteps s) (θ.onV c) := by
  induction s generalizing b with
  | nil => exact congrArg θ.onV h
  | cons p s ih =>
    obtain ⟨e, d⟩ := p
    have h1 := h.1
    have h2 := ih h.2
    cases d
    · refine ⟨(θ.stop_eq e).trans (congrArg θ.onV h1), ?_⟩
      change Δ'.IsWalk (Δ'.start (θ.onE e)) _ _
      rw [θ.start_eq]
      exact h2
    · refine ⟨(θ.start_eq e).trans (congrArg θ.onV h1), ?_⟩
      change Δ'.IsWalk (Δ'.stop (θ.onE e)) _ _
      rw [θ.stop_eq]
      exact h2

/-- The image walk has the same label. -/
theorem label (θ : BasedHom Δ a Δ' a') (s : List (Δ.E × Bool)) :
    Δ'.label (θ.onSteps s) = Δ.label s := by
  simp [XGraph.label, onSteps, θ.lab_eq]

theorem loops_le (θ : BasedHom Δ a Δ' a') : Δ.loops a ≤ Δ'.loops a' := by
  rintro _ ⟨s, hs, rfl⟩
  have h := θ.walk hs
  rw [θ.base] at h
  exact ⟨_, h, by rw [θ.label]⟩

/-- The inverse of an isomorphism. -/
noncomputable def symm (θ : BasedHom Δ a Δ' a') (h : θ.IsIso) : BasedHom Δ' a' Δ a where
  onV := (Equiv.ofBijective _ h.1).symm
  onE := (Equiv.ofBijective _ h.2).symm
  start_eq e := by
    rw [Equiv.eq_symm_apply]
    change θ.onV _ = _
    rw [← θ.start_eq]
    exact congrArg Δ'.start ((Equiv.ofBijective _ h.2).apply_symm_apply e)
  stop_eq e := by
    rw [Equiv.eq_symm_apply]
    change θ.onV _ = _
    rw [← θ.stop_eq]
    exact congrArg Δ'.stop ((Equiv.ofBijective _ h.2).apply_symm_apply e)
  lab_eq e := by
    rw [← θ.lab_eq]
    exact congrArg Δ'.lab ((Equiv.ofBijective _ h.2).apply_symm_apply e)
  base := (Equiv.ofBijective _ h.1).symm_apply_eq.mpr θ.base.symm

theorem symm_isIso (θ : BasedHom Δ a Δ' a') (h : θ.IsIso) : (θ.symm h).IsIso :=
  ⟨(Equiv.ofBijective _ h.1).symm.bijective, (Equiv.ofBijective _ h.2).symm.bijective⟩

/-- The composite of two morphisms. -/
def trans (θ : BasedHom Δ a Δ' a') (θ' : BasedHom Δ' a' Δ'' a'') : BasedHom Δ a Δ'' a'' where
  onV := θ'.onV ∘ θ.onV
  onE := θ'.onE ∘ θ.onE
  start_eq e := by simp [θ'.start_eq, θ.start_eq]
  stop_eq e := by simp [θ'.stop_eq, θ.stop_eq]
  lab_eq e := by simp [θ'.lab_eq, θ.lab_eq]
  base := by simp [θ.base, θ'.base]

theorem trans_isIso {θ : BasedHom Δ a Δ' a'} {θ' : BasedHom Δ' a' Δ'' a''} (h : θ.IsIso)
    (h' : θ'.IsIso) : (θ.trans θ').IsIso := ⟨h'.1.comp h.1, h'.2.comp h.2⟩

/-- Isomorphic based graphs have the same subgroup. -/
theorem loops_eq (θ : BasedHom Δ a Δ' a') (h : θ.IsIso) : Δ.loops a = Δ'.loops a' :=
  le_antisymm θ.loops_le (θ.symm h).loops_le

/-- Between a connected based graph and a folded based graph there is at most one morphism. -/
theorem unique (hc : Δ.Connected) (hf : Δ'.Folded) (θ η : BasedHom Δ a Δ' a') : θ = η := by
  have hV : θ.onV = η.onV := by
    funext b
    obtain ⟨s, hs⟩ := hc a b
    have h1 := θ.walk hs
    have h2 := η.walk hs
    rw [θ.base] at h1
    rw [η.base] at h2
    rw [XGraph.walk_unique hf h1 h2 (by rw [θ.label, η.label])] at h1
    exact end_unique h1 h2
  refine BasedHom.ext hV (funext fun e => ?_)
  exact (hf _ _ (by rw [θ.lab_eq, η.lab_eq])).1 (by rw [θ.start_eq, η.start_eq, hV])

end BasedHom

/-! ### Spanning trees -/

/-- A spanning tree of a graph with base vertex `v₀`: a set `Y` of edges such that for every vertex
there is exactly one reduced walk from `v₀` to it all of whose steps use edges of `Y`. -/
def IsSpanningTree (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V) (Y : Set Δ.E) : Prop :=
  ∀ z : Δ.V, ∃! s, Δ.IsWalk v₀ s z ∧ IsReduced s ∧ ∀ p ∈ s, p.1 ∈ Y

namespace IsSpanningTree

variable {v₀ : Δ.V} {Y : Set Δ.E}

/-- The tree walk to a vertex. -/
noncomputable def walk (h : IsSpanningTree Δ v₀ Y) (z : Δ.V) : List (Δ.E × Bool) := (h z).choose

variable (h : IsSpanningTree Δ v₀ Y)
include h

theorem isWalk (z : Δ.V) : Δ.IsWalk v₀ (h.walk z) z := (h z).choose_spec.1.1

theorem reduced (z : Δ.V) : IsReduced (h.walk z) := (h z).choose_spec.1.2.1

theorem inside (z : Δ.V) : ∀ p ∈ h.walk z, p.1 ∈ Y := (h z).choose_spec.1.2.2

theorem eq_walk {z : Δ.V} {s : List (Δ.E × Bool)} (h1 : Δ.IsWalk v₀ s z) (h2 : IsReduced s)
    (h3 : ∀ p ∈ s, p.1 ∈ Y) : s = h.walk z := (h z).choose_spec.2 s ⟨h1, h2, h3⟩

theorem walk_base : h.walk v₀ = [] := 
  (h.eq_walk (show Δ.IsWalk v₀ [] v₀ from rfl) IsReduced.nil (by simp)).symm

theorem connected : Δ.Connected := fun a b =>
  ⟨invRev (h.walk a) ++ h.walk b,
    XGraph.isWalk_append.mpr ⟨_, XGraph.isWalk_invRev (h.isWalk a), h.isWalk b⟩⟩

/-- An initial part of a tree walk is a tree walk. -/
theorem walk_prefix {z : Δ.V} {s s' : List (Δ.E × Bool)} (hz : h.walk z = s ++ s') :
    ∃ m, s = h.walk m ∧ Δ.IsWalk m s' z := by
  have h1 := h.isWalk z
  rw [hz] at h1
  obtain ⟨m, h2, h3⟩ := XGraph.isWalk_append.mp h1
  have h4 := h.reduced z
  rw [hz] at h4
  exact ⟨m, h.eq_walk h2 (h4.infix ⟨[], s', rfl⟩)
    fun p hp => h.inside z p (by rw [hz]; exact List.mem_append_left _ hp), h3⟩

/-- For a step `p` along an edge of the tree, the tree walk to its end is the tree walk to its start
followed by `p`, or the tree walk to its start is the tree walk to its end followed by the inverse
of `p`. -/
theorem step_cases {p : Δ.E × Bool} (hp : p.1 ∈ Y) :
    h.walk (Δ.to' p) = h.walk (Δ.from' p) ++ [p] ∨
      h.walk (Δ.from' p) = h.walk (Δ.to' p) ++ [bar p] := by
  by_cases hr : IsReduced (h.walk (Δ.from' p) ++ [p])
  · have hw : Δ.IsWalk v₀ (h.walk (Δ.from' p) ++ [p]) (Δ.to' p) :=
      XGraph.isWalk_append.mpr ⟨Δ.from' p, h.isWalk _, rfl, rfl⟩
    refine Or.inl (h.eq_walk hw hr ?_).symm
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.inside _ q hq
    · exact List.mem_singleton.mp hq ▸ hp
  · right
    rw [isReduced_append] at hr
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ (h.walk (Δ.from' p)).getLast?, p = bar q := by
      by_contra! hall
      exact hr ⟨h.reduced _, IsReduced.singleton, fun q hq b hb => by
        obtain rfl : p = b := by simpa using hb
        exact hall q hq⟩
    obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp hq
    obtain ⟨m, h1, h2⟩ := h.walk_prefix hs
    have h3 : Δ.to' p = m := by rw [hqp, to_bar]; exact h2.1
    rw [h3, ← h1, hs, hqp, bar_bar]

/-- The value of the tree label at the end of a tree step. -/
theorem value_step {e : Δ.E} (he : e ∈ Y) :
    mk (Δ.label (h.walk (Δ.start e))) * of (Δ.lab e) = mk (Δ.label (h.walk (Δ.stop e))) := by
  rcases h.step_cases (p := (e, true)) he with h1 | h1
  · rw [show Δ.stop e = Δ.to' (e, true) from rfl, h1, XGraph.label_append, ← mul_mk]
    rfl
  · rw [show Δ.start e = Δ.from' (e, true) from rfl, h1, XGraph.label_append, ← mul_mk]
    exact inv_mul_cancel_right (G := FreeGroup X) _ (of (Δ.lab e))

/-- A finite spanning tree has one edge fewer than the graph has vertices: a vertex other than the
base corresponds to the edge of the last step of its tree walk. -/
theorem card_add_one [Finite Δ.V] : Nat.card Y + 1 = Nat.card Δ.V := by
  classical
  have hne (z : {z // z ≠ v₀}) : h.walk z.1 ≠ [] := fun h0 => by
    have := h.isWalk z.1
    rw [h0] at this
    exact z.2 (show v₀ = z.1 from this).symm
  let f : {z // z ≠ v₀} → Y := fun z =>
    ⟨((h.walk z.1).getLast (hne z)).1, h.inside _ _ (List.getLast_mem _)⟩
  -- the last step of a tree walk
  have hlast (z : {z // z ≠ v₀}) : ∃ p : Δ.E × Bool, p.1 = (f z).1 ∧ Δ.to' p = z.1 ∧
      h.walk z.1 = h.walk (Δ.from' p) ++ [p] := by
    have h1 := (List.dropLast_append_getLast (hne z)).symm
    obtain ⟨m, h2, h3⟩ := h.walk_prefix h1
    refine ⟨(h.walk z.1).getLast (hne z), rfl, h3.2, ?_⟩
    rw [h3.1, ← h2]
    exact h1
  have hf : Function.Bijective f := by
    constructor
    · intro z z' hzz
      obtain ⟨p, h1, h2, h3⟩ := hlast z
      obtain ⟨q, h4, h5, h6⟩ := hlast z'
      have h7 : p.1 = q.1 := h1.trans ((congrArg Subtype.val hzz).trans h4.symm)
      by_cases h8 : p.2 = q.2
      · exact Subtype.ext (h2.symm.trans ((congrArg Δ.to' (Prod.ext h7 h8)).trans h5))
      · exfalso
        have h9 : q = bar p := Prod.ext h7.symm (by
          change q.2 = !p.2
          revert h8
          cases p.2 <;> cases q.2 <;> simp)
        rw [h9, from_bar, h2] at h6
        rw [h9, to_bar] at h5
        rw [h5] at h3
        have := congrArg List.length h3
        rw [h6] at this
        simp at this
    · rintro ⟨e, he⟩
      have key (p : Δ.E × Bool) (hp : p.1 = e)
          (hw : h.walk (Δ.to' p) = h.walk (Δ.from' p) ++ [p]) : ∃ z, f z = ⟨e, he⟩ := by
        have hz : Δ.to' p ≠ v₀ := fun h0 => by
          rw [h0, h.walk_base] at hw
          simp at hw
        refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
        change ((h.walk (Δ.to' p)).getLast _).1 = e
        simp only [hw, List.getLast_append_singleton, hp]
      rcases h.step_cases (p := (e, true)) he with h1 | h1
      · exact key _ rfl h1
      · exact key (e, false) rfl h1
  have h1 : Nat.card {z // z ≠ v₀} = Nat.card Y := Nat.card_congr (Equiv.ofBijective f hf)
  have := Fintype.ofFinite Δ.V
  have h2 : Fintype.card {z // z ≠ v₀} = Fintype.card Δ.V - 1 := by
    simp [Fintype.card_subtype_compl]
  have h3 : 0 < Fintype.card Δ.V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rw [← h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2]
  omega

/-- The number of edges outside the tree. -/
theorem card_outside [Finite Δ.V] [Finite Δ.E] :
    Nat.card {e // e ∉ Y} + Nat.card Δ.V = Nat.card Δ.E + 1 := by
  classical
  have h1 := h.card_add_one
  have h2 : Nat.card Δ.E = Nat.card Y + Nat.card {e // e ∉ Y} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (· ∈ Y)).symm
  omega

end IsSpanningTree

variable {v₀ : Δ.V} {Y : Set Δ.E} (h : IsSpanningTree Δ v₀ Y)

/-- The tree label `t_z`, a word. -/
noncomputable def treeLabel (z : Δ.V) : List (X × Bool) := Δ.label (h.walk z)

/-- The word `t_u x t_v⁻¹` of an edge `u → v` labelled `x`, as written. -/
noncomputable def edgeWord (e : Δ.E) : List (X × Bool) :=
  treeLabel h (Δ.start e) ++ (Δ.lab e, true) :: invRev (treeLabel h (Δ.stop e))

end Arche.Lessons.GroupProofs.FreeGraphs1.Shared
