import Arche.Lessons.Next.N7Colours.Regions

/-!
# Can every line go both ways?

The `m` edges of a finite graph have `2 ^ m` orientations. All of them are free of directed cycles
exactly if the graph has no cycle, and a cycle with `k` edges spoils at least `2 ^ (m - k + 1)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N7Colours.Free

open Finset SimpleGraph Relation
open Arche.Lessons.Colourings.Reciprocity (DAG arc)
open Regions (Orients Acyclic edges edges_mk edges_all edges_injective arc_orients arc_injective arc_surjective)
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

/-- A directed cycle of `R`: a cycle of the graph that is run through in the directions of `R`. -/
def HasDirectedCycle (G : SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ d ∈ c.darts, R d.fst d.snd

/-! ## Closed directed ways -/

/-- A walk along the directions, with at least one edge, is a directed way. -/
lemma way_of_walk {R : V → V → Prop} {u v : V} (p : G.Walk u v) (h : ∀ d ∈ p.darts, R d.fst d.snd) :
    ReflTransGen R u v := by
  induction p with
  | nil => exact .refl
  | cons a p ih =>
    rw [Walk.darts_cons, List.forall_mem_cons] at h
    exact (ih h.2).head h.1

lemma cyclic_of_directed {R : V → V → Prop} (h : HasDirectedCycle G R) : ¬ DAG R := by
  obtain ⟨u, c, hc, hR⟩ := h
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons a p =>
    rw [Walk.darts_cons, List.forall_mem_cons] at hR
    exact fun ac => ac u (.head' hR.1 (way_of_walk p hR.2))

/-- A directed way is a walk in the graph. -/
lemma walk_of_way {R : V → V → Prop} (o : Orients G R) {u v : V} (h : ReflTransGen R u v) :
    ∃ p : G.Walk u v, ∀ d ∈ p.darts, R d.fst d.snd := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, by simp⟩
  | head r _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨.cons ((o.1 _ _).mpr (.inl r)) p, ?_⟩
    rw [Walk.darts_cons, List.forall_mem_cons]
    exact ⟨r, hp⟩

/-- There is a closed directed way with `n + 1` edges: an edge `u → v` and `n` edges from `v` to `u`. -/
def Closed (G : SimpleGraph V) (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk v u), R u v ∧ (∀ d ∈ p.darts, R d.fst d.snd) ∧ p.length = n

/-- Step 2. A closed directed way with the least number of edges is a cycle of the graph. -/
lemma directed_of_cyclic {R : V → V → Prop} (o : Orients G R) (h : ¬ DAG R) :
    HasDirectedCycle G R := by
  have some : ∃ n, Closed G R n := by
    simp only [DAG, not_forall, not_not] at h
    obtain ⟨u, w⟩ := h
    obtain ⟨v, r, w⟩ := TransGen.head'_iff.mp w
    obtain ⟨p, hp⟩ := walk_of_way o w
    exact ⟨_, u, v, p, r, hp, rfl⟩
  obtain ⟨u, v, p, r, hp, len⟩ := Nat.find_spec some
  -- no vertex occurs twice, because otherwise a part of the way would be shorter
  have path : p.IsPath := by
    have least := Nat.find_min' some
      ⟨u, v, p.bypass, r, fun d hd => hp d (p.darts_bypass_subset_darts hd), rfl⟩
    rw [← len] at least
    exact Walk.bypass_eq_self_iff_isPath.mp ((Walk.length_le_bypass_length_iff p).mp least)
  -- an edge has only one direction, so the way does not come back by its first edge
  have back : s(u, v) ∉ p.edges := by
    intro m
    obtain ⟨d, hd, e⟩ := List.mem_map.mp m
    have rd := hp d hd
    rcases (Sym2.eq_iff.mp (show s(d.fst, d.snd) = s(u, v) from e)) with ⟨_, e2⟩ | ⟨e1, e2⟩
    · have : v ∈ p.support.tail := by
        rw [← Walk.map_snd_darts]
        exact List.mem_map.mpr ⟨d, hd, e2⟩
      have nd := path.support_nodup
      rw [← Walk.cons_map_snd_darts, Walk.map_snd_darts, List.nodup_cons] at nd
      exact nd.1 this
    · rw [e1, e2] at rd
      exact o.2 _ _ r rd
  refine ⟨u, .cons ((o.1 _ _).mpr (.inl r)) p, (Walk.cons_isCycle_iff p _).mpr ⟨path, back⟩, ?_⟩
  rw [Walk.darts_cons, List.forall_mem_cons]
  exact ⟨r, hp⟩

/-! ## Counting -/

section Count
variable [Fintype V]

/-- The edges, directed one after another, have `2 ^ m` orientations. -/
def orientations (G : SimpleGraph V) :
    (Fin (Fintype.card G.edgeSet) → Bool) ≃ {R : V → V → Prop // Orients G R} :=
  Equiv.ofBijective (fun d => ⟨arc (edges G) d, arc_orients G d⟩)
    ⟨fun _ _ h => arc_injective G (congrArg Subtype.val h), fun ⟨R, h⟩ =>
      (arc_surjective G R h).imp fun _ e => Subtype.ext e⟩

instance : Finite {R : V → V → Prop // Orients G R} := Subtype.finite

lemma card_orientations : Nat.card {R : V → V → Prop // Orients G R} = 2 ^ Fintype.card G.edgeSet := by
  rw [← Nat.card_congr (orientations G)]
  simp

/-- The numbers of the edges that are not on the cycle. -/
abbrev Other {u : V} (c : G.Walk u u) := {i // s((edges G i).1, (edges G i).2) ∉ c.edges}

/-- There are `m - k` other edges. -/
lemma card_other {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    Fintype.card (Other c) + c.length = Fintype.card G.edgeSet := by
  have on : #{i | s((edges G i).1, (edges G i).2) ∈ c.edges} = c.length := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hc.edges_nodup]
    refine card_bij (fun i _ => s((edges G i).1, (edges G i).2)) (by simp) ?_ ?_
    · intro i _ j _ e
      rw [edges_mk, edges_mk] at e
      exact (Fintype.equivFin G.edgeSet).symm.injective (Subtype.ext e)
    · intro e he
      have he := List.mem_toFinset.mp he
      let i := Fintype.equivFin G.edgeSet ⟨e, c.edges_subset_edgeSet he⟩
      have hi : s((edges G i).1, (edges G i).2) = e := by rw [edges_mk]; simp [i]
      exact ⟨i, by simpa [hi] using he, hi⟩
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card G.edgeSet))))
    (fun i => s((edges G i).1, (edges G i).2) ∈ c.edges)
  rw [Fintype.card_subtype, ← on]
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- The edge is written in the sense in which the cycle runs. -/
def Along {u : V} (c : G.Walk u u) (e : V × V) : Prop := ∃ d ∈ c.darts, (d.fst, d.snd) = e

omit [Fintype V] in
/-- A cycle does not use an edge in both directions. -/
lemma along_swap {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e : V × V} (h : Along c e) :
    ¬ Along c e.swap := by
  rintro ⟨d', hd', e'⟩
  obtain ⟨d, hd, rfl⟩ := h
  have same : d'.edge = d.edge := by
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e'
    exact Sym2.eq_iff.mpr (.inr e')
  have := List.inj_on_of_nodup_map hc.edges_nodup hd' hd same
  subst this
  exact d'.adj.ne (Prod.ext_iff.mp e').1

/-- Step 1. The edges of the cycle are directed round it, in the one sense (`true`) or in the other
(`false`), and the other edges at will. -/
def choice {u : V} (c : G.Walk u u) (b : Bool × (Other c → Bool))
    (i : Fin (Fintype.card G.edgeSet)) : Bool :=
  if h : s((edges G i).1, (edges G i).2) ∈ c.edges then
    if Along c (edges G i) then b.1 else !b.1 else b.2 ⟨i, h⟩

lemma choice_injective {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    Function.Injective (choice c) := by
  intro b b' e
  refine Prod.ext ?_ (funext fun i => ?_)
  · -- the two ways round are different, because the cycle has an edge
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos (l := c.darts)
      (by rw [Walk.length_darts]; have := hc.three_le_length; omega)
    obtain ⟨i, hi⟩ := edges_all G d.adj
    have on : s((edges G i).1, (edges G i).2) ∈ c.edges := by
      refine List.mem_map.mpr ⟨d, hd, ?_⟩
      rcases hi with hi | hi <;> rw [hi]
      · rfl
      · exact Sym2.eq_swap
    have := congrFun e i
    simp only [choice, dite_eq_left on] at this
    split_ifs at this
    · exact this
    · exact Bool.not_inj this
  · have := congrFun e i.1
    simpa only [choice, dite_eq_right i.2] using this

/-- Step 1. With each choice one goes round the cycle. -/
lemma choice_round {u : V} {c : G.Walk u u} (hc : c.IsCycle) (b : Bool × (Other c → Bool)) :
    HasDirectedCycle G (arc (edges G) (choice c b)) := by
  have key : ∀ d ∈ c.darts, if b.1 then arc (edges G) (choice c b) d.fst d.snd
      else arc (edges G) (choice c b) d.snd d.fst := by
    intro d hd
    have al : Along c (d.fst, d.snd) := ⟨d, hd, rfl⟩
    have on : s(d.fst, d.snd) ∈ c.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    obtain ⟨i, hi | hi⟩ := edges_all G d.adj
    · have val : choice c b i = b.1 := by
        rw [choice, dite_eq_left (by rw [hi]; exact on), ite_eq_left (by rw [hi]; exact al)]
      cases hb : b.1
      · exact ⟨i, by simp [val, hb, hi, Prod.swap]⟩
      · exact ⟨i, by simp [val, hb, hi]⟩
    · have val : choice c b i = !b.1 := by
        rw [choice, dite_eq_left (by rw [hi, Sym2.eq_swap]; exact on),
          ite_eq_right (by rw [hi]; exact along_swap hc al)]
      cases hb : b.1
      · exact ⟨i, by simp [val, hb, hi]⟩
      · exact ⟨i, by simp [val, hb, hi]⟩
  cases hb : b.1
  · refine ⟨u, c.reverse, hc.reverse, fun d hd => ?_⟩
    have := key d.symm (Walk.mem_darts_reverse.mp hd)
    simpa [hb] using this
  · exact ⟨u, c, hc, fun d hd => by simpa [hb] using key d hd⟩

/-- Part (b), with the number `2 * 2 ^ (m - k)` of the proof. -/
lemma lost {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    2 * 2 ^ (Fintype.card G.edgeSet - c.length) ≤
      Nat.card {R : V → V → Prop // Orients G R ∧ HasDirectedCycle G R} := by
  have : Finite {R : V → V → Prop // Orients G R ∧ HasDirectedCycle G R} := Subtype.finite
  have le := Nat.card_le_card_of_injective
    (fun b : Bool × (Other c → Bool) =>
      (⟨arc (edges G) (choice c b), arc_orients G _, choice_round hc b⟩ :
        {R : V → V → Prop // Orients G R ∧ HasDirectedCycle G R}))
    fun b b' e => choice_injective hc (arc_injective G (congrArg Subtype.val e))
  have num := card_other hc
  rw [← num, Nat.add_sub_cancel]
  simpa using le

/-- `x.comb.colours.free-lines.solution`. For a finite graph with `m` edges:
the graph has `2 ^ m` orientations; (a) the number of orientations without a directed cycle is `2 ^ m`
if and only if the graph has no cycle; (b) if the graph contains a cycle with `k` edges, at least
`2 ^ (m - k + 1)` orientations have a directed cycle. In (a) the orientations in `Acyclic G` are those
without a closed directed way, in (b) a directed cycle is a cycle of the graph directed round. The last
part says that an orientation has the one if and only if it has the other. -/
theorem freeLines (G : SimpleGraph V) :
    Nat.card {R : V → V → Prop // Orients G R} = 2 ^ Fintype.card G.edgeSet ∧
    (Nat.card (Acyclic G) = 2 ^ Fintype.card G.edgeSet ↔
      ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle) ∧
    (∀ (u : V) (c : G.Walk u u), c.IsCycle →
      2 ^ (Fintype.card G.edgeSet - c.length + 1) ≤
        Nat.card {R : V → V → Prop // Orients G R ∧ HasDirectedCycle G R}) ∧
    ∀ R : V → V → Prop, Orients G R → ((∃ x, TransGen R x x) ↔ HasDirectedCycle G R) := by
  have ways (R : V → V → Prop) (o : Orients G R) :
      (∃ x, TransGen R x x) ↔ HasDirectedCycle G R := by
    have : (∃ x, TransGen R x x) ↔ ¬ DAG R := by simp [DAG]
    rw [this]
    exact ⟨directed_of_cyclic o, cyclic_of_directed⟩
  refine ⟨card_orientations, ⟨?_, ?_⟩, fun u c hc => ?_, ways⟩
  · -- Step 1: the claim is false for each graph with a cycle
    rintro all ⟨u, c, hc⟩
    have free (R : V → V → Prop) : Orients G R ∧ ¬ HasDirectedCycle G R ↔ Orients G R ∧ DAG R :=
      and_congr_right fun o => by rw [← ways R o]; simp [DAG]
    have split := Nat.card_congr
      (Equiv.sumCompl fun R : {R : V → V → Prop // Orients G R} => HasDirectedCycle G R.1)
    rw [Nat.card_sum, card_orientations,
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (Orients G) (HasDirectedCycle G)),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (Orients G)
        fun R => ¬ HasDirectedCycle G R), Nat.card_congr (Equiv.subtypeEquivRight free), all] at split
    have some := lost hc
    have : 0 < 2 ^ (Fintype.card G.edgeSet - c.length) := by positivity
    omega
  · -- Step 2: without a cycle every orientation is free of directed cycles
    intro none
    rw [← card_orientations]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun R =>
      ⟨And.left, fun o => ⟨o, by
        by_contra loop
        obtain ⟨u, c, hc, _⟩ := directed_of_cyclic o loop
        exact none ⟨u, c, hc⟩⟩⟩)
  · rw [pow_succ, mul_comm]
    exact lost hc

end Count

end

end Arche.Lessons.Next.N7Colours.Free
