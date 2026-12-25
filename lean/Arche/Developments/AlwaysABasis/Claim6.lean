import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim6

open Submodule SimpleGraph
open scoped Classical

/-!
Certificate for the claim `m6` of `dev.lin.bases.existence.always-a-basis`, stated in the problem
"Which roads are needed?".

The towns are the elements of any type `V`, finite or not, and the roads are the edges of a simple
graph on `V`. The space of all choices of 0 or 1 for each town is `V → ZMod 2`.
-/

variable {V : Type*}

/-- The vector of the road between `a` and `b`: `e_a + e_b` over the field with two elements. -/
noncomputable def road : Sym2 V → V → ZMod 2 :=
  Sym2.lift ⟨fun a b => Pi.single a 1 + Pi.single b 1, fun _ _ => add_comm _ _⟩

/-- A round trip: a walk in the graph that returns to its beginning, uses at least one edge, and
uses no edge twice. -/
def HasRoundTrip (G : SimpleGraph V) : Prop :=
  ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧ 0 < p.length

/-- The edges in the list `e` whose vector is not a combination of the vectors before it. -/
def kept {n : ℕ} (e : Fin n → Sym2 V) : Set (Sym2 V) :=
  {f | ∃ i, e i = f ∧ road (e i) ∉ span (ZMod 2) ((fun j => road (e j)) '' {j | j < i})}

theorem road_mk (a b : V) : road s(a, b) = Pi.single a 1 + Pi.single b 1 := rfl

/-- The entry of the vector of an edge at a town is 1 if the edge ends there, and 0 if not. -/
theorem road_apply {f : Sym2 V} (hf : ¬ f.IsDiag) (v : V) :
    road f v = if v ∈ f then 1 else 0 := by
  induction f using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hf
    simp only [road_mk, Pi.add_apply, Pi.single_apply, Sym2.mem_iff]
    by_cases h1 : v = a
    · subst h1
      simp [hab]
    · simp [h1]

theorem add_self (x : V → ZMod 2) : x + x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero (x v)

/-- The vectors of the edges of a walk from `a` to `b` have the sum `e_a + e_b`. -/
theorem sum_walk {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (p.edges.map road).sum = Pi.single a 1 + Pi.single b 1 := by
  induction p with
  | nil => simp [add_self]
  | @cons a c b h p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih, road_mk]
    calc _ = Pi.single a 1 + Pi.single b 1 +
          ((Pi.single c 1 : V → ZMod 2) + Pi.single c 1) := by abel
      _ = _ := by rw [add_self, add_zero]

/-- The vectors of the edges of a round trip have the sum 0. -/
theorem sum_trail {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsTrail) :
    ∑ f ∈ p.edges.toFinset, road f = 0 := by
  rw [List.sum_toFinset _ hp.edges_nodup, sum_walk, add_self]

/-- The linear map that adds up the entries at those towns of the finite set `U` that lie
in `M`. -/
noncomputable def total (U : Finset V) (M : Set V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v ∈ U with v ∈ M, LinearMap.proj v

theorem total_road {U : Finset V} (M : Set V) {a b : V} (ha : a ∈ U) (hb : b ∈ U) :
    total U M (road s(a, b)) = (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) := by
  simp [total, road_mk, LinearMap.sum_apply, Finset.sum_add_distrib, ha, hb]

/-- An edge with both ends in `M`, or with none, goes to 0. -/
theorem total_road_eq_zero {U : Finset V} {M : Set V} {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (h : a ∈ M ↔ b ∈ M) : total U M (road s(a, b)) = 0 := by
  rw [total_road M ha hb]
  by_cases hm : b ∈ M
  · simp only [h.2 hm, hm, ite_true]; decide
  · simp [h, hm]

/-- Finitely many edges have only finitely many ends. -/
theorem exists_ends (S : Finset (Sym2 V)) : ∃ U : Finset V, ∀ f ∈ S, ∀ v ∈ f, v ∈ U :=
  ⟨S.biUnion Sym2.toFinset, fun f hf _ hv =>
    Finset.mem_biUnion.2 ⟨f, hf, Sym2.mem_toFinset.2 hv⟩⟩

/-- Part (a). -/
theorem sum_eq_zero_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} (hS : ↑S ⊆ G.edgeSet) :
    ∑ f ∈ S, road f = 0 ↔ ∀ v : V, Even (S.filter (v ∈ ·)).card := by
  rw [funext_iff]
  refine forall_congr' fun v => ?_
  rw [Finset.sum_apply, Finset.sum_congr rfl fun f hf =>
    road_apply (G.not_isDiag_of_mem_edgeSet (hS hf)) v, Finset.sum_boole, Pi.zero_apply,
    ZMod.natCast_eq_zero_iff_even]

/-- Part (b). -/
theorem linearIndepOn_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} (hS : ↑S ⊆ G.edgeSet) :
    LinearIndepOn (ZMod 2) road (S : Set (Sym2 V)) ↔
      ¬ HasRoundTrip (fromEdgeSet (S : Set (Sym2 V))) := by
  rw [linearIndepOn_finset_iff]
  constructor
  · rintro h ⟨a, p, hp, hl⟩
    have hsub : p.edges.toFinset ⊆ S := by
      intro f hf
      have := p.edges_subset_edgeSet (List.mem_toFinset.1 hf)
      rw [edgeSet_fromEdgeSet] at this
      exact this.1
    have hne : p.edges ≠ [] := by
      intro h0
      rw [← Walk.length_edges, h0] at hl
      exact absurd hl (by simp)
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
    have hf' : f ∈ p.edges.toFinset := List.mem_toFinset.2 hf
    have := h (fun f => if f ∈ p.edges.toFinset then 1 else 0) (by
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, sum_trail hp]) f (hsub hf')
    rw [ite_eq_left hf'] at this
    exact one_ne_zero this
  · intro h g hg f hf
    have hac : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic := by
      intro a p hp
      exact h ⟨a, p, hp.isTrail, by have := hp.three_le_length; omega⟩
    obtain ⟨U, hU⟩ := exists_ends S
    induction f using Sym2.ind with
    | _ a b =>
      have hadj : (fromEdgeSet (S : Set (Sym2 V))).Adj a b :=
        (fromEdgeSet_adj _).2 ⟨hf, (hS hf : G.Adj a b).ne⟩
      have hbr := isAcyclic_iff_forall_adj_isBridge.1 hac hadj
      rw [isBridge_iff] at hbr
      set H := (fromEdgeSet (S : Set (Sym2 V))).deleteEdges {s(a, b)} with hH
      have key := congrArg (total U {v | H.Reachable a v}) hg
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem s(a, b) hf] at key
      · rw [map_smul, total_road _ (hU _ hf a (by simp)) (hU _ hf b (by simp)),
          ite_eq_left (show a ∈ {v | H.Reachable a v} from Reachable.refl a),
          ite_eq_right (show b ∉ {v | H.Reachable a v} from hbr), add_zero, smul_eq_mul,
          mul_one] at key
        exact key
      · intro f' hf' hne
        induction f' using Sym2.ind with
        | _ c d =>
          have hcd : H.Adj c d := by
            rw [hH, deleteEdges_adj]
            exact ⟨(fromEdgeSet_adj _).2 ⟨hf', (hS hf' : G.Adj c d).ne⟩, hne⟩
          rw [map_smul, total_road_eq_zero (hU _ hf' c (by simp)) (hU _ hf' d (by simp)), smul_zero]
          exact ⟨fun h => h.trans hcd.reachable, fun h => h.trans hcd.symm.reachable⟩

/-- Every vector of the list is a combination of the vectors that are kept. -/
theorem road_mem_span_kept {n : ℕ} (e : Fin n → Sym2 V) (i : Fin n) :
    road (e i) ∈ span (ZMod 2) (road '' kept e) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_cases h : road (e i) ∈ span (ZMod 2) ((fun j => road (e j)) '' {j | j < i})
    · refine span_le.2 ?_ h
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj
    · exact subset_span ⟨e i, ⟨i, rfl, h⟩, rfl⟩

/-- No round trip is possible on the kept edges. -/
theorem not_hasRoundTrip_kept {n : ℕ} (e : Fin n → Sym2 V) :
    ¬ HasRoundTrip (fromEdgeSet (kept e)) := by
  rintro ⟨a, p, hp, hl⟩
  have hk : ∀ f ∈ p.edges.toFinset, f ∈ kept e := by
    intro f hf
    have := p.edges_subset_edgeSet (List.mem_toFinset.1 hf)
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  have hne : p.edges.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    intro h0
    rw [← Walk.length_edges, h0] at hl
    exact absurd hl (by simp)
  have : Nonempty (Fin n) := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨(hk f hf).choose⟩
  choose! idx h1 h2 using hk
  obtain ⟨f, hf, hmax⟩ := p.edges.toFinset.exists_max_image idx hne
  refine h2 f hf ?_
  have hsum := sum_trail hp
  rw [← Finset.add_sum_erase _ _ hf] at hsum
  rw [h1 f hf, eq_neg_of_add_eq_zero_left hsum]
  refine neg_mem (sum_mem fun f' hf' => subset_span ⟨idx f', ?_, ?_⟩)
  · refine lt_of_le_of_ne (hmax f' (Finset.mem_of_mem_erase hf')) fun h => ?_
    apply Finset.ne_of_mem_erase hf'
    rw [← h1 f' (Finset.mem_of_mem_erase hf'), h, h1 f hf]
  · exact congrArg road (h1 f' (Finset.mem_of_mem_erase hf'))

/-- On the kept edges one can still get from each town to each other. -/
theorem connected_kept {G : SimpleGraph V} {n : ℕ} {e : Fin n → Sym2 V}
    (he : Set.range e = G.edgeSet) (hG : G.Connected) : (fromEdgeSet (kept e)).Connected := by
  have := hG.nonempty
  refine ⟨fun a b => ?_⟩
  set H := fromEdgeSet (kept e)
  obtain ⟨U, hU⟩ := exists_ends (Finset.univ.image e)
  have hU' : ∀ i, ∀ v ∈ e i, v ∈ U := fun i => hU _ (Finset.mem_image_of_mem e (Finset.mem_univ i))
  have hle : span (ZMod 2) (road '' kept e) ≤ LinearMap.ker (total U {v | H.Reachable a v}) := by
    rw [span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, rfl, -⟩ := id hf
    have hGe : e i ∈ G.edgeSet := he ▸ Set.mem_range_self i
    have hUi := hU' i
    generalize e i = f at hf hGe hUi
    induction f using Sym2.ind with
    | _ c d =>
      have hcd : H.Adj c d := (fromEdgeSet_adj _).2 ⟨hf, (hGe : G.Adj c d).ne⟩
      exact total_road_eq_zero (hUi c (by simp)) (hUi d (by simp))
        ⟨fun h => h.trans hcd.reachable, fun h => h.trans hcd.symm.reachable⟩
  have step : ∀ c d, G.Adj c d → H.Reachable a c → H.Reachable a d := by
    intro c d hcd hc
    obtain ⟨i, hi⟩ : s(c, d) ∈ Set.range e := he ▸ hcd
    have h0 : total U {v | H.Reachable a v} (road (e i)) = 0 := hle (road_mem_span_kept e i)
    have hUi := hU' i
    rw [hi] at h0 hUi
    rw [total_road _ (hUi c (by simp)) (hUi d (by simp)),
      ite_eq_left (show c ∈ {v | H.Reachable a v} from hc)] at h0
    by_contra hd
    rw [ite_eq_right (show d ∉ {v | H.Reachable a v} from hd)] at h0
    exact absurd h0 (by decide)
  obtain ⟨p⟩ := hG.preconnected a b
  have walk : ∀ {c d : V}, G.Walk c d → H.Reachable a c → H.Reachable a d := by
    intro c d q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hc => ih (step _ _ h hc)
  exact walk p (Reachable.refl a)

/-- The claim `m6`. -/
theorem certificate (G : SimpleGraph V) :
    -- (a) finitely many edges have the sum 0 iff an even number of them ends at every town
    (∀ S : Finset (Sym2 V), ↑S ⊆ G.edgeSet →
      (∑ f ∈ S, road f = 0 ↔ ∀ v : V, Even (S.filter (v ∈ ·)).card)) ∧
    -- (b) their vectors are independent iff there is no round trip on them
    (∀ S : Finset (Sym2 V), ↑S ⊆ G.edgeSet →
      (LinearIndepOn (ZMod 2) road (S : Set (Sym2 V)) ↔
        ¬ HasRoundTrip (fromEdgeSet (S : Set (Sym2 V))))) ∧
    -- (c) let `e` be a list of all edges of a connected graph, in any order
    (∀ (n : ℕ) (e : Fin n → Sym2 V), Set.range e = G.edgeSet → G.Connected →
      -- the kept edges are the edges of a graph on the same towns, contained in `G`,
      (fromEdgeSet (kept e)).edgeSet = kept e ∧ fromEdgeSet (kept e) ≤ G ∧
      -- which is connected and has no round trip
      (fromEdgeSet (kept e)).Connected ∧ ¬ HasRoundTrip (fromEdgeSet (kept e))) := by
  refine ⟨fun S => sum_eq_zero_iff, fun S => linearIndepOn_iff, fun n e he hG => ?_⟩
  have hsub : kept e ⊆ G.edgeSet := by
    rintro _ ⟨i, rfl, -⟩
    exact he ▸ Set.mem_range_self i
  have hedge : (fromEdgeSet (kept e)).edgeSet = kept e := by
    rw [edgeSet_fromEdgeSet]
    ext f
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (hsub h)⟩⟩
  exact ⟨hedge, edgeSet_subset_edgeSet.1 (hedge.subset.trans hsub), connected_kept he hG,
    not_hasRoundTrip_kept e⟩

end Arche.Developments.AlwaysABasis.Claim6
