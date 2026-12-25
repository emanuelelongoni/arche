import Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.CoreDetermines

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
open Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks

universe u v w

variable {X : Type u} {H : Subgroup (FreeGroup X)}

/-! ### Statement 5: the subgroup determines the graph -/

section Determines

variable {Δ : XGraph.{u, v, w} X} {v₀ : Δ.V}

/-- Every edge lies on a reduced closed walk at the base vertex. -/
def EdgesOnCircuits (Δ : XGraph.{u, v, w} X) (v₀ : Δ.V) : Prop :=
  ∀ e, ∃ s d, Δ.IsWalk v₀ s v₀ ∧ IsReduced s ∧ (e, d) ∈ s

/-- A reduced closed walk at the base of the coset graph is the image of a walk in `Δ`. -/
theorem exists_preimage (hf : Δ.Folded) (hL : Δ.loops v₀ = H)
    (η : BasedHom Δ v₀ (cosetGraph H) (coset H 1)) {W : List ((cosetGraph H).E × Bool)}
    (hW : (cosetGraph H).IsWalk (coset H 1) W (coset H 1)) (hr : IsReduced W) :
    ∃ s, Δ.IsWalk v₀ s v₀ ∧ η.onSteps s = W := by
  classical
  have h1 : mk ((cosetGraph H).label W) ∈ Δ.loops v₀ :=
    hL ▸ (move_base H _).mp (walk_end H hW).symm
  obtain ⟨s, h2, h3⟩ := (XGraph.mem_loops_iff hf).mp h1
  rw [toWord_mk, (XGraph.label_reduced (cosetGraph_folded H) hW hr).reduce_eq] at h3
  have h4 := η.walk h2
  rw [η.base] at h4
  exact ⟨s, h2, XGraph.walk_unique (cosetGraph_folded H) h4 hW (by rw [η.label, h3])⟩

theorem range_onE (hf : Δ.Folded) (hL : Δ.loops v₀ = H) (hE : EdgesOnCircuits Δ v₀)
    (η : BasedHom Δ v₀ (cosetGraph H) (coset H 1)) : Set.range η.onE = coreEdges H := by
  ext e
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨s, d, h1, h2, h3⟩ := hE e
    have h4 := η.walk h1
    rw [η.base] at h4
    exact ⟨_, h4, XGraph.reduced_of_label (Δ := cosetGraph H)
      (by rw [η.label]; exact XGraph.label_reduced hf h1 h2), d, List.mem_map.mpr ⟨_, h3, rfl⟩⟩
  · rintro ⟨W, h1, h2, d, h3⟩
    obtain ⟨s, -, rfl⟩ := exists_preimage hf hL η h1 h2
    obtain ⟨p, -, h4⟩ := List.mem_map.mp h3
    exact ⟨p.1, congrArg Prod.fst h4⟩

theorem range_onV (hc : Δ.Connected) (hf : Δ.Folded) (hL : Δ.loops v₀ = H)
    (hE : EdgesOnCircuits Δ v₀) (η : BasedHom Δ v₀ (cosetGraph H) (coset H 1)) :
    Set.range η.onV = coreVertices H := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    -- `a` is the base vertex or an end of an edge
    obtain ⟨s, hs⟩ := hc a v₀
    cases s with
    | nil =>
      rw [show a = v₀ from hs, η.base]
      exact (coreBase H).2
    | cons p s =>
      have h1 := core_closed H (η.onE p.1) (range_onE hf hL hE η ▸ ⟨p.1, rfl⟩)
      rw [η.start_eq, η.stop_eq] at h1
      rw [← hs.1]
      obtain ⟨e, d⟩ := p
      cases d
      · exact h1.2
      · exact h1.1
  · rintro ⟨s, s', h1, h2, h3⟩
    obtain ⟨t, h4, h5⟩ := exists_preimage hf hL η (XGraph.isWalk_append.mpr ⟨z, h1, h2⟩) h3
    obtain ⟨t₁, t₂, rfl, rfl, -⟩ := List.map_eq_append_iff.mp h5
    obtain ⟨m, h6, -⟩ := XGraph.isWalk_append.mp h4
    have h7 := η.walk h6
    rw [η.base] at h7
    exact ⟨m, end_unique h7 h1⟩

/-- `η` as a map onto the core is an isomorphism. -/
theorem exists_iso_core (hc : Δ.Connected) (hf : Δ.Folded) (hL : Δ.loops v₀ = H)
    (hE : EdgesOnCircuits Δ v₀) (η : BasedHom Δ v₀ (cosetGraph H) (coset H 1))
    (hV : Function.Injective η.onV) (hE' : Function.Injective η.onE) :
    ∃ θ : BasedHom Δ v₀ (core H) (coreBase H), θ.IsIso := by
  have h1 := range_onV hc hf hL hE η
  have h2 := range_onE hf hL hE η
  refine ⟨{
    onV := fun a => ⟨η.onV a, h1 ▸ ⟨a, rfl⟩⟩
    onE := fun e => ⟨η.onE e, h2 ▸ ⟨e, rfl⟩⟩
    start_eq := fun e => Subtype.ext (η.start_eq e)
    stop_eq := fun e => Subtype.ext (η.stop_eq e)
    lab_eq := η.lab_eq
    base := Subtype.ext η.base }, ⟨fun a b h => hV (congrArg Subtype.val h), ?_⟩,
    ⟨fun a b h => hE' (congrArg Subtype.val h), ?_⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := h1.symm ▸ hz
    exact ⟨a, rfl⟩
  · rintro ⟨e, he⟩
    obtain ⟨a, rfl⟩ := h2.symm ▸ he
    exact ⟨a, rfl⟩

/-- The remark after the theorem: an edge that is not a loop and is the only edge at one of its ends
`z ≠ v₀` lies on no reduced closed walk at `v₀`. -/
theorem leaf {z : Δ.V} (hz : z ≠ v₀) {e : Δ.E} (hloop : Δ.start e ≠ Δ.stop e)
    (hend : Δ.start e = z ∨ Δ.stop e = z)
    (honly : ∀ e', Δ.start e' = z ∨ Δ.stop e' = z → e' = e) :
    ¬ ∃ s d, Δ.IsWalk v₀ s v₀ ∧ IsReduced s ∧ (e, d) ∈ s := by
  rintro ⟨s, d, hs, hr, hd⟩
  have hfrom (q : Δ.E × Bool) (hq : Δ.from' q = z) : q.1 = e := honly _ (by
    obtain ⟨e', d'⟩ := q
    cases d'
    · exact Or.inr hq
    · exact Or.inl hq)
  have hne (d' : Bool) : Δ.from' (e, d') ≠ Δ.to' (e, d') := by
    cases d'
    · exact hloop.symm
    · exact hloop
  -- two steps along `e`, the second not the inverse of the first, are equal
  have heq {p q : Δ.E × Bool} (hp : p.1 = e) (hq : q.1 = e) (h : q ≠ bar p) : q = p := by
    refine Prod.ext (hq.trans hp.symm) ?_
    by_contra h1
    refine h (Prod.ext (hq.trans hp.symm) ?_)
    change q.2 = !p.2
    revert h1
    cases p.2 <;> cases q.2 <;> simp
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hd
  obtain ⟨m, h1, h2, h3⟩ := XGraph.isWalk_append.mp hs
  rw [isReduced_append, ← List.singleton_append, isReduced_append] at hr
  have hcases : Δ.to' (e, d) = z ∨ Δ.from' (e, d) = z := by
    cases d
    · exact hend
    · exact hend.symm
  rcases hcases with h4 | h4
  · -- the walk reaches `z` along `e` and must go on
    cases s₂ with
    | nil => exact hz (h4.symm.trans h3)
    | cons q s₂ =>
      have h5 : Δ.from' q = z := h3.1.trans h4
      have h6 := heq (p := (e, d)) rfl (hfrom q h5) (hr.2.1.2.2 _ (by simp) q (by simp))
      rw [h6] at h5
      exact hne d (h5.trans h4.symm)
  · -- the walk leaves `z` along `e` and must have come there
    rcases List.eq_nil_or_concat s₁ with rfl | ⟨s₁', q, rfl⟩
    · exact hz (h4.symm.trans (h2.trans (show v₀ = m from h1).symm))
    · rw [List.concat_eq_append] at h1 hr
      obtain ⟨m', -, h5, h6⟩ := XGraph.isWalk_append.mp h1
      have h7 : Δ.to' q = z := (show Δ.to' q = m from h6).trans (h2.symm.trans h4)
      have h8 : q.1 = e := hfrom (bar q) ((from_bar q).trans h7)
      have h9 := heq h8 (q := (e, d)) rfl (hr.2.2 q (by simp) _ (by simp))
      rw [← h9] at h7
      exact hne d (h4.trans h7.symm)

end Determines

end Arche.Lessons.GroupProofs.FreeGraphs1.CoreDetermines
