import Mathlib
import Arche.Lessons.RandomGraphs.Pairs
import Arche.Lessons.Graphs.Prufer

/-! Auxiliary for `Connected`, and of use for the giant component: the expected number of components
with `k` vertices, bounded by the trees on `k` vertices without an edge to the outside. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Components
open Arche.Lessons.RandomGraphs.Pairs
open Arche.Lessons.RandomGraphs.Shared

/-- Cayley's formula, as cited. -/
lemma cayley {W : Type} [Fintype W] {k : ℕ} (hk : 2 ≤ k) (h : Fintype.card W = k) :
    Nat.card {T : SimpleGraph W // T.IsTree} = k ^ (k - 2) := by
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Arche.Lessons.Graphs.Prufer.cayley h

variable {V : Type} [Fintype V]

/-- The pairs with one element in `K` and one outside. -/
def crossing (K : Finset V) : Finset (Sym2 V) := touching K \ inside K

lemma mem_crossing {K : Finset V} {u v : V} (hu : u ∈ K) :
    s(u, v) ∈ crossing K ↔ v ∉ K := by
  rw [crossing, Finset.mem_sdiff, mem_touching, mem_inside]
  constructor
  · rintro ⟨h, h'⟩ hv; exact h' ⟨hu, hv, h.1⟩
  · exact fun hv => ⟨⟨fun e => hv (e ▸ hu), .inl hu⟩, fun h => hv h.2.1⟩

lemma card_crossing (K : Finset V) : #(crossing K) = #K * (Fintype.card V - #K) := by
  have sub : inside K ⊆ touching K := by
    intro e
    induction e with
    | _ u v => rw [mem_touching, mem_inside]; exact fun h => ⟨h.2.2, .inl h.1⟩
  rw [crossing, card_sdiff_of_subset sub, card_touching, card_inside, Nat.add_sub_cancel]

/-- The pairs in `K` that a graph on `K` joins. -/
def spread (K : Finset V) (T : SimpleGraph K) : Finset (Sym2 V) :=
  T.edgeFinset.map (Function.Embedding.subtype _).sym2Map

omit [Fintype V] in
lemma mem_spread {K : Finset V} {T : SimpleGraph K} {e : Sym2 V} (h : e ∈ spread K T) :
    ∃ u v : K, T.Adj u v ∧ s(u.1, v.1) = e := by
  obtain ⟨x, hx, rfl⟩ := mem_map.mp h
  induction x with
  | _ u v => exact ⟨u, v, by simpa using hx, rfl⟩

/-- `K` is the set of vertices of a component. -/
def IsPart (G : SimpleGraph V) (K : Finset V) : Prop :=
  (G.induce (K : Set V)).Connected ∧ ∀ e ∈ crossing K, e ∉ G.edgeSet

/-- A given set of `k` vertices is a component with a probability of at most
`k ^ (k - 2) p ^ (k - 1) (1 - p) ^ (k (n - k))`. -/
lemma prob_isPart {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {K : Finset V} (hK : 2 ≤ #K) :
    prob p (fun G => IsPart G K) ≤
      (#K : ℝ) ^ (#K - 2) * p ^ (#K - 1) * (1 - p) ^ (#K * (Fintype.card V - #K)) := by
  -- the component contains a tree
  have tree : ∀ G : SimpleGraph V, IsPart G K →
      ∃ T ∈ (univ : Finset {T : SimpleGraph K // T.IsTree}),
        (∀ e ∈ spread K T.1, e ∈ G.edgeSet) ∧ ∀ e ∈ crossing K, e ∉ G.edgeSet := by
    rintro G ⟨c, h⟩
    obtain ⟨T, le, hT⟩ := c.exists_isTree_le
    refine ⟨⟨T, hT⟩, mem_univ _, fun e he => ?_, h⟩
    obtain ⟨u, v, a, rfl⟩ := mem_spread he
    exact le a
  -- a given tree
  have one : ∀ T : {T : SimpleGraph K // T.IsTree},
      prob p (fun G : SimpleGraph V => (∀ e ∈ spread K T.1, e ∈ G.edgeSet) ∧
        ∀ e ∈ crossing K, e ∉ G.edgeSet) =
      p ^ (#K - 1) * (1 - p) ^ (#K * (Fintype.card V - #K)) := by
    intro T
    have c : #(spread K T.1) = #K - 1 := by
      have := T.2.card_edgeFinset
      rw [Fintype.card_coe] at this
      rw [spread, card_map]
      convert Nat.eq_sub_of_add_eq this
    rw [cylinder, c, card_crossing]
    · intro e he
      obtain ⟨u, v, a, rfl⟩ := mem_spread he
      exact fun h => a.ne (Subtype.ext h)
    · exact fun e he => not_isDiag_of_mem_touching e (Finset.mem_sdiff.mp he).1
    · rw [Finset.disjoint_left]
      intro e he
      obtain ⟨u, v, a, rfl⟩ := mem_spread he
      rw [mem_crossing u.2, not_not]
      exact v.2
  refine (prob_mono h0 h1 tree).trans ((prob_exists_le h0 h1 _ _).trans (le_of_eq ?_))
  rw [sum_congr rfl fun T _ => one T, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    cayley hK (Fintype.card_coe K), nsmul_eq_mul, Nat.cast_pow, mul_assoc]

/-- There is a component with `k` vertices for some `k` with `2 ≤ k ≤ n / 2`. -/
def HasSmall (G : SimpleGraph V) : Prop :=
  ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard ∧ 2 * C.supp.ncard ≤ Fintype.card V

/-- The bound of Step 1 for the expected number of components with `k` vertices. -/
def bound (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  n.choose k * (k : ℝ) ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k * (n - k))

lemma prob_hasSmall {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    prob p (fun G : SimpleGraph V => HasSmall G) ≤
      ∑ k ∈ Icc 2 (Fintype.card V / 2), bound (Fintype.card V) p k := by
  have small : ∀ G : SimpleGraph V, HasSmall G → ∃ k ∈ Icc 2 (Fintype.card V / 2),
      ∃ K ∈ (univ : Finset V).powersetCard k, IsPart G K := by
    rintro G ⟨C, a, b⟩
    refine ⟨C.supp.ncard, mem_Icc.mpr ⟨a, by omega⟩, C.supp.toFinset,
      mem_powersetCard.mpr ⟨subset_univ _, (Set.ncard_eq_toFinset_card' _).symm⟩, ?_, ?_⟩
    · rw [Set.coe_toFinset]
      exact C.connected_toSimpleGraph
    · intro e
      induction e with
      | _ u v =>
        intro he adj
        have hn := (Finset.mem_sdiff.mp he).2
        rcases (mem_touching.mp (Finset.mem_sdiff.mp he).1).2 with hu | hv
        · rw [Set.mem_toFinset] at hu
          exact (mem_crossing (by simpa using hu)).mp he
            (by simpa using C.mem_supp_of_adj_mem_supp hu adj)
        · rw [Set.mem_toFinset] at hv
          rw [Sym2.eq_swap] at he
          exact (mem_crossing (by simpa using hv)).mp he
            (by simpa using C.mem_supp_of_adj_mem_supp hv adj.symm)
  refine (prob_mono h0 h1 small).trans ((prob_exists_le h0 h1 _ _).trans (sum_le_sum fun k hk => ?_))
  refine (prob_exists_le h0 h1 _ _).trans ?_
  have : ∀ K ∈ (univ : Finset V).powersetCard k, prob p (fun G => IsPart G K) ≤
      (k : ℝ) ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k * (Fintype.card V - k)) := by
    intro K hK
    have c := (mem_powersetCard.mp hK).2
    have := prob_isPart h0 h1 (K := K) (by rw [c]; exact (mem_Icc.mp hk).1)
    rwa [c] at this
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, bound]
  ring

/-- If the graph is not connected and has no isolated vertex, some component has at least two and
at most `n / 2` vertices. -/
lemma split [Nonempty V] {G : SimpleGraph V} (h : ¬ G.Connected) (iso : ∀ v, ∃ w, G.Adj v w) :
    HasSmall G := by
  have two : ∀ C : G.ConnectedComponent, 2 ≤ C.supp.ncard := by
    intro C
    obtain ⟨u, hu⟩ := C.nonempty_supp
    obtain ⟨w, a⟩ := iso u
    exact (Set.one_lt_ncard).mpr ⟨u, hu, w, C.mem_supp_of_adj_mem_supp hu a, a.ne⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬ G.Reachable u v := by
    by_contra! g
    exact h ⟨g⟩
  let A := G.connectedComponentMk u
  let B := G.connectedComponentMk v
  have dis : Disjoint A.supp B.supp := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact huv (ConnectedComponent.exact (hx.symm.trans hy))
  have sum : A.supp.ncard + B.supp.ncard ≤ Fintype.card V := by
    rw [← Set.ncard_union_eq dis, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  rcases le_total A.supp.ncard B.supp.ncard with l | l
  · exact ⟨A, two A, by omega⟩
  · exact ⟨B, two B, by omega⟩

end Arche.Lessons.RandomGraphs.Components
