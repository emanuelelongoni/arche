import Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds
import Arche.Lessons.GroupProofs.FreeUniversal2.Intersection
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
open Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds

universe u v w v' w'

variable {X : Type u}

/-! ### Statement 2: circuits lie in the core -/

section Circuits

variable {Δ : XGraph.{u, v, w} X}

/-- `z` is a vertex of the closed walk `C` at `c`: the walk splits there. -/
def OnWalk (c : Δ.V) (C : List (Δ.E × Bool)) (z : Δ.V) : Prop :=
  ∃ s t, C = s ++ t ∧ Δ.IsWalk c s z ∧ Δ.IsWalk z t c

/-- Both ends of a step of `C` are vertices of `C`. -/
theorem onWalk_of_mem {c : Δ.V} {C : List (Δ.E × Bool)} (hC : Δ.IsWalk c C c)
    {p : Δ.E × Bool} (hp : p ∈ C) : OnWalk c C (Δ.from' p) ∧ OnWalk c C (Δ.to' p) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
  obtain ⟨m, h1, h2, h3⟩ := XGraph.isWalk_append.mp hC
  exact ⟨⟨s, p :: t, rfl, h2 ▸ h1, rfl, h3⟩,
    ⟨s ++ [p], t, by simp, XGraph.isWalk_append.mpr ⟨m, h1, h2, rfl⟩, h3⟩⟩

/-- Circuits lie in the core: `q` is a shortest walk from the base to a vertex of `C`, and the
closed walk is `q`, then `C` started at the end of `q`, then the inverse of `q`. -/
theorem circuit (hc : Δ.Connected) (v₀ : Δ.V) {c : Δ.V} {C : List (Δ.E × Bool)}
    (hC : Δ.IsWalk c C c) (hne : C ≠ []) (hr : IsCyclicallyReduced C) :
    ∃ W, Δ.IsWalk v₀ W v₀ ∧ IsReduced W ∧ ∀ p ∈ C, p ∈ W := by
  classical
  have hex : ∃ n q z, Δ.IsWalk v₀ q z ∧ OnWalk c C z ∧ q.length = n := by
    obtain ⟨q, hq⟩ := hc v₀ c
    exact ⟨_, q, c, hq, ⟨[], C, rfl, rfl, hC⟩, rfl⟩
  obtain ⟨q, z, hq, ⟨s, t, rfl, hs, ht⟩, hn⟩ := Nat.find_spec hex
  have hmin (q' z') (h1 : Δ.IsWalk v₀ q' z') (h2 : OnWalk c (s ++ t) z') :
      q.length ≤ q'.length := hn ▸ Nat.find_min' hex ⟨q', z', h1, h2, rfl⟩
  -- a shortest walk is reduced
  have hqr : IsReduced q := by
    rw [isReduced_iff_not_step]
    intro q' hq'
    have h1 := hmin q' z (walk_step hq hq') ⟨s, t, rfl, hs, ht⟩
    have h2 := hq'.length
    omega
  have hCr : IsReduced (t ++ s) := (cyclic_rotate hr).isReduced
  have hmem {p : Δ.E × Bool} (hp : p ∈ t ++ s) : p ∈ s ++ t := by
    rw [List.mem_append] at hp ⊢
    exact hp.symm
  -- the last step `σ` of `q` does not start at a vertex of `C`
  have hlast (σ) (hσ : σ ∈ q.getLast?) : ¬ OnWalk c (s ++ t) (Δ.from' σ) := by
    intro h1
    obtain ⟨q', rfl⟩ := List.getLast?_eq_some_iff.mp hσ
    obtain ⟨m, h2, h3, -⟩ := XGraph.isWalk_append.mp hq
    have h4 := hmin q' _ (h3 ▸ h2) h1
    simp at h4
  refine ⟨q ++ ((t ++ s) ++ invRev q), XGraph.isWalk_append.mpr ⟨z, hq, XGraph.isWalk_append.mpr
    ⟨z, XGraph.isWalk_append.mpr ⟨c, ht, hs⟩, XGraph.isWalk_invRev hq⟩⟩, ?_, fun p hp => ?_⟩
  · rw [isReduced_append, isReduced_append]
    refine ⟨hqr, ⟨hCr, isReduced_invRev hqr, ?_⟩, ?_⟩
    · -- the last step `a` of the turned circuit, followed by the inverse of `σ`
      intro a ha b hb hab
      have h1 : a ∈ q.getLast? := by
        rcases List.eq_nil_or_concat q with h0 | ⟨q', σ, h0⟩
        · rw [h0] at hb
          simp at hb
        · rw [List.concat_eq_append] at h0
          rw [h0, invRev_concat] at hb
          have h2 : bar σ = b := by simpa using hb
          have h3 : σ = a := by rw [← bar_bar σ, h2, hab, bar_bar]
          rw [h0, h3]
          simp
      exact hlast a h1 (onWalk_of_mem hC (hmem (List.mem_of_mem_getLast? ha))).1
    · -- `σ` followed by the first step `b` of the turned circuit
      intro σ hσ b hb hbσ
      have hts : t ++ s ≠ [] := by
        intro h0
        rw [List.append_eq_nil_iff] at h0
        exact hne (by rw [h0.1, h0.2]; rfl)
      rw [List.head?_append_of_ne_nil _ hts] at hb
      have h1 := (onWalk_of_mem hC (hmem (List.mem_of_mem_head? hb))).2
      rw [hbσ, to_bar] at h1
      exact hlast σ hσ h1
  · rw [List.mem_append, List.mem_append]
    exact Or.inr (Or.inl (by rw [List.mem_append] at hp ⊢; exact hp.symm))

end Circuits

variable (H : Subgroup (FreeGroup X))

/-- Every edge and every vertex of a cyclically reduced closed walk in the coset graph lies in the
core. -/
theorem circuit_in_core {c : Cosets H} {C : List ((cosetGraph H).E × Bool)}
    (hC : (cosetGraph H).IsWalk c C c) (hne : C ≠ []) (hr : IsCyclicallyReduced C) :
    (∀ p ∈ C, p.1 ∈ coreEdges H) ∧ ∀ z, OnWalk c C z → z ∈ coreVertices H := by
  obtain ⟨W, h1, h2, h3⟩ := circuit (cosetGraph_connected H) (coset H 1) hC hne hr
  have hE : ∀ p ∈ C, p.1 ∈ coreEdges H := fun p hp => ⟨W, h1, h2, p.2, h3 p hp⟩
  refine ⟨hE, ?_⟩
  rintro z ⟨s, t, rfl, hs, ht⟩
  -- `z` is an end of a step of `C`
  have hends (p) (hp : p ∈ s ++ t) : (cosetGraph H).from' p ∈ coreVertices H := by
    obtain ⟨e, d⟩ := p
    cases d
    · exact (core_closed H _ (hE _ hp)).2
    · exact (core_closed H _ (hE _ hp)).1
  cases t with
  | cons p t => exact ht.1 ▸ hends p (by simp)
  | nil =>
    obtain rfl : z = c := ht
    cases s with
    | nil => exact (hne rfl).elim
    | cons p s => exact hs.1 ▸ hends p (by simp)

/-! ### Statement 3: finitely generated subgroups -/

/-- The edges on the closed walks at the base vertex that read the reduced words `h i`. -/
def genEdges {ι : Type*} (h : ι → FreeGroup X) [DecidableEq X] : Set (cosetGraph H).E :=
  {e | ∃ i s, (cosetGraph H).IsWalk (coset H 1) s (coset H 1) ∧
    (cosetGraph H).label s = (h i).toWord ∧ ∃ d, (e, d) ∈ s}

/-- The vertices on these walks, with the base vertex. -/
def genVertices {ι : Type*} (h : ι → FreeGroup X) [DecidableEq X] : Set (cosetGraph H).V :=
  {coset H 1} ∪ {z | ∃ i s s', (cosetGraph H).IsWalk (coset H 1) s z ∧
    (cosetGraph H).IsWalk z s' (coset H 1) ∧ (cosetGraph H).label (s ++ s') = (h i).toWord}

variable {H}

theorem exists_closed_walk [DecidableEq X] {a : FreeGroup X} (ha : a ∈ H) :
    ∃ s, (cosetGraph H).IsWalk (coset H 1) s (coset H 1) ∧ (cosetGraph H).label s = a.toWord := by
  obtain ⟨s, h1, h2⟩ := exists_walk H a.toWord (coset H 1)
  rw [mk_toWord, (move_base H a).mpr ha] at h1
  exact ⟨s, h1, h2⟩

section Generators

variable [DecidableEq X] {ι : Type*} {h : ι → FreeGroup X}
  (hH : Subgroup.closure (Set.range h) = H)
include hH

/-- A reduced closed walk at the base runs along the walks that read the generators: read its
label as a product of generators and their inverses, and delete backtracks. -/
theorem closed_walk_inside {W : List ((cosetGraph H).E × Bool)}
    (hW : (cosetGraph H).IsWalk (coset H 1) W (coset H 1)) (hr : IsReduced W) :
    ∀ p ∈ W, p.1 ∈ genEdges H h := by
  have hread : ∀ a ∈ Subgroup.closure (Set.range h),
      ∃ s, (cosetGraph H).IsWalk (coset H 1) s (coset H 1) ∧
        (∀ p ∈ s, p.1 ∈ genEdges H h) ∧ mk ((cosetGraph H).label s) = a := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨s, h1, h2⟩ := exists_closed_walk (H := H) (a := h i)
        (hH ▸ Subgroup.subset_closure ⟨i, rfl⟩)
      exact ⟨s, h1, fun p hp => ⟨i, s, h1, h2, p.2, hp⟩, by rw [h2, mk_toWord]⟩
    | one => exact ⟨[], rfl, by simp, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨s, h1, h2, rfl⟩ := ha
      obtain ⟨t, h3, h4, rfl⟩ := hb
      exact ⟨s ++ t, XGraph.isWalk_append.mpr ⟨_, h1, h3⟩,
        fun p hp => (List.mem_append.mp hp).elim (h2 p) (h4 p), by
          rw [XGraph.label_append, mul_mk]⟩
    | inv a _ ha =>
      obtain ⟨s, h1, h2, rfl⟩ := ha
      refine ⟨invRev s, XGraph.isWalk_invRev h1, fun p hp => ?_, by rw [label_invRev, inv_mk]⟩
      rw [invRev, List.mem_reverse, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact h2 q hq
  obtain ⟨t, h1, h2, h3⟩ := hread (mk ((cosetGraph H).label W))
    (hH ▸ (move_base H _).mp (walk_end H hW).symm)
  obtain ⟨t', h4, h5, h6, h7⟩ := exists_reduced h1
  have hf := cosetGraph_folded H
  -- the reduced walk that is left has the same reduced label as `W`
  have h8 : t' = W := XGraph.walk_unique hf h4 hW
    (eq_of_mk (XGraph.label_reduced hf h4 h5) (XGraph.label_reduced hf hW hr) (by
      rw [← h3, XGraph.mk_label, XGraph.mk_label, h6]))
  exact fun p hp => h2 p (h7 p (h8 ▸ hp))

/-- The core consists of the edges on the walks that read the generators. -/
theorem coreEdges_eq : coreEdges H = genEdges H h := by
  ext e
  constructor
  · rintro ⟨s, h1, h2, d, h3⟩
    exact closed_walk_inside hH h1 h2 _ h3
  · rintro ⟨i, s, h1, h2, h3⟩
    exact ⟨s, h1, XGraph.reduced_of_label (Δ := cosetGraph H)
      (by rw [h2]; exact isReduced_toWord), h3⟩

omit hH in
/-- The two ends of an edge on a generator walk are vertices of generator walks. -/
theorem gen_ends {e : (cosetGraph H).E} (he : e ∈ genEdges H h) :
    (cosetGraph H).start e ∈ genVertices H h ∧ (cosetGraph H).stop e ∈ genVertices H h := by
  obtain ⟨i, s, h1, h2, d, h3⟩ := he
  obtain ⟨⟨s₁, t₁, h4, h5, h6⟩, ⟨s₂, t₂, h7, h8, h9⟩⟩ := onWalk_of_mem h1 h3
  have h10 : (cosetGraph H).from' (e, d) ∈ genVertices H h := Or.inr ⟨i, s₁, t₁, h5, h6, h4 ▸ h2⟩
  have h11 : (cosetGraph H).to' (e, d) ∈ genVertices H h := Or.inr ⟨i, s₂, t₂, h8, h9, h7 ▸ h2⟩
  cases d
  · exact ⟨h11, h10⟩
  · exact ⟨h10, h11⟩

/-- The core consists of the base vertex and the vertices on the walks that read the
generators. -/
theorem coreVertices_eq : coreVertices H = genVertices H h := by
  ext z
  constructor
  · rintro ⟨s, s', h1, h2, h3⟩
    have hin := closed_walk_inside hH (XGraph.isWalk_append.mpr ⟨z, h1, h2⟩) h3
    cases s' with
    | nil => exact Or.inl h2
    | cons p s' =>
      have h4 := gen_ends (hin p (by simp))
      rw [← h2.1]
      obtain ⟨e, d⟩ := p
      cases d
      · exact h4.2
      · exact h4.1
  · rintro (rfl | ⟨i, s, s', h1, h2, h3⟩)
    · exact (coreBase H).2
    · exact ⟨s, s', h1, h2, XGraph.reduced_of_label (Δ := cosetGraph H)
        (by rw [h3]; exact isReduced_toWord)⟩

/-- The core has at most `ℓ(h₁) + ⋯ + ℓ(h_m)` edges. -/
theorem card_coreEdges_le [Fintype ι] :
    (coreEdges H).Finite ∧ Nat.card (core H).E ≤ ∑ i, (h i).toWord.length := by
  classical
  choose W hW hlab using fun i => exists_closed_walk (H := H) (a := h i)
    (hH ▸ Subgroup.subset_closure ⟨i, rfl⟩)
  let U : Finset (cosetGraph H).E := Finset.univ.biUnion fun i => ((W i).map Prod.fst).toFinset
  have hU : coreEdges H ⊆ U := by
    rw [coreEdges_eq hH]
    rintro e ⟨i, s, h1, h2, d, h3⟩
    have h4 : s = W i := XGraph.walk_unique (cosetGraph_folded H) h1 (hW i) (by rw [h2, hlab])
    simp only [U, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset,
      List.mem_map]
    exact ⟨i, Finset.mem_univ i, _, h4 ▸ h3, rfl⟩
  refine ⟨U.finite_toSet.subset hU, ?_⟩
  calc Nat.card (coreEdges H) ≤ Nat.card (U : Set (cosetGraph H).E) :=
        Nat.card_mono U.finite_toSet hU
    _ = U.card := by simp
    _ ≤ ∑ i, ((W i).map Prod.fst).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ i, (h i).toWord.length := Finset.sum_le_sum fun i _ => by
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_map, ← hlab i, XGraph.label, List.length_map]

end Generators

/-- `H` is finitely generated if and only if its core is finite. -/
theorem fg_iff : H.FG ↔ Finite (core H).V ∧ Finite (core H).E := by
  classical
  constructor
  · intro hH
    obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH
    have h1 : Finite (core H).E := (card_coreEdges_le (h := ((↑) : S → FreeGroup X))
      (by rw [Subtype.range_coe]; exact hS)).1.to_subtype
    exact ⟨finite_vertices (core_connected H) (coreBase H), h1⟩
  · rintro ⟨_, _⟩
    obtain ⟨n, -, ⟨b⟩⟩ := XGraph.exists_basis (core_folded H) (core_connected H) (coreBase H)
    rw [core_loops] at b
    exact (Group.fg_iff_subgroup_fg H).mp
      (Arche.Lessons.GroupProofs.FreeUniversal2.Intersection.fg_of_basis b)

end Arche.Lessons.GroupProofs.FreeGraphs1.CoreWalks
