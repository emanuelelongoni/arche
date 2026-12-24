import Arche.Lessons.Rigidity.Shared

/-! Counts of edges inside sets, and step 1 of geo.rigidity.henneberg.proof. -/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Counts
open Shared

universe u
variable {V : Type u}

/-! Counting edges inside sets. -/

/-- The edges with both ends in `W`. -/
def within (G : SimpleGraph V) (W : Finset V) : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W}

/-- A further vertex adds the edges to its neighbours. -/
lemma inside_insert [Finite V] [DecidableEq V] (G : SimpleGraph V) {z : V} {W : Finset V} (hz : z ∉ W) :
    inside G (insert z W) = inside G W + (W.filter (G.Adj z)).card := by
  have := Fintype.ofFinite V
  have h1 := two_mul_inside G (insert z W)
  have h2 := two_mul_inside G W
  have h3 : (∑ x ∈ W, if G.Adj x z then 1 else 0) = (W.filter (G.Adj z)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm]
  have h4 : (∑ x ∈ W, if G.Adj z x then 1 else 0) = (W.filter (G.Adj z)).card := by
    rw [Finset.card_filter]
  rw [Finset.sum_insert hz, Finset.sum_insert hz,
    Finset.sum_congr rfl fun x _ => Finset.sum_insert hz, Finset.sum_add_distrib, ← h2, h3, h4,
    ite_eq_right (G.loopless.irrefl z)] at h1
  omega

/-- The count does not change under an embedding that keeps adjacency. -/
lemma inside_map [Finite V] {V' : Type u} [Finite V'] (G : SimpleGraph V) (H : SimpleGraph V')
    (f : V ↪ V') (h : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) (W : Finset V) :
    inside H (W.map f) = inside G W := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  have h1 := two_mul_inside H (W.map f)
  have h2 := two_mul_inside G W
  simp only [Finset.sum_map, h] at h1
  rw [← h2] at h1
  omega

/-- Removal of one edge. -/
lemma inside_delete [Finite V] (G : SimpleGraph V) {a b : V} (h : G.Adj a b) (W : Finset V) :
    inside (G.deleteEdges {s(a, b)}) W + (if a ∈ W ∧ b ∈ W then 1 else 0) = inside G W := by
  have e : {e ∈ (G.deleteEdges {s(a, b)}).edgeSet | ∀ v ∈ e, v ∈ W} =
      {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W} \ {s(a, b)} := by
    ext e; simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  rw [inside, inside, e]
  split_ifs with hab
  · exact Set.ncard_sdiff_singleton_add_one ⟨h, by simpa using hab⟩ (Set.toFinite _)
  · rw [add_zero, Set.sdiff_singleton_eq_self]
    rintro ⟨-, h'⟩
    exact hab (by simpa using h')

/-- With one vertex there is no edge. -/
lemma inside_small [Finite V] (G : SimpleGraph V) {W : Finset V} (h : W.card ≤ 1) :
    within G W = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    rintro ⟨h1, h2⟩
    exact G.ne_of_adj h1 (Finset.card_le_one.1 h x (h2 x (by simp)) y (h2 y (by simp)))

/-- The Laman counts with sums in place of differences. -/
lemma isLaman_iff [Finite V] (G : SimpleGraph V) : IsLaman G ↔ 2 ≤ Nat.card V ∧
    G.edgeSet.ncard + 3 = 2 * Nat.card V ∧
      ∀ W : Finset V, 2 ≤ W.card → inside G W + 3 ≤ 2 * W.card := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun W hW => by have := h3 W hW; omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun W hW => by have := h3 W hW; omega⟩

lemma _root_.Arche.Lessons.Rigidity.Shared.IsLaman.finite {G : SimpleGraph V} (h : IsLaman G) : Finite V :=
  Nat.finite_of_card_ne_zero (by have := h.two_le; omega)

/-- Laman graphs are preserved by isomorphisms. -/
lemma _root_.Arche.Lessons.Rigidity.Shared.IsLaman.iso {V' : Type u} {G : SimpleGraph V} {H : SimpleGraph V'} (h : IsLaman G)
    (e : G ≃g H) : IsLaman H := by
  have := h.finite
  have := Finite.of_equiv V e.toEquiv
  have hc : Nat.card V' = Nat.card V := (Nat.card_congr e.toEquiv).symm
  have key : ∀ W : Finset V', inside H W = inside G (W.map e.symm.toEquiv.toEmbedding) :=
    fun W => (inside_map H G _ (fun x y => e.symm.map_adj_iff) W).symm
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  refine ⟨hc ▸ h.two_le, ?_, fun W hW => ?_⟩
  · rw [← inside_univ, key, hc, ← h.edges, ← inside_univ]
    congr 1; simp
  · rw [key]
    simpa using h.count (W.map e.symm.toEquiv.toEmbedding) (by simpa using hW)

/-! Step 1: the moves keep the counts. -/

section moves
variable [Finite V] (G : SimpleGraph V) (N : Set V)

/-- A set of the new graph without the new vertex contains no new edge. -/
lemma inside_some (W : Finset V) :
    inside (addVertex G N) (W.map Function.Embedding.some) = inside G W :=
  inside_map G _ _ (fun _ _ => Iff.rfl) W

/-- With the new vertex the new edges into `W` are added. -/
lemma inside_none [DecidablePred (· ∈ N)] (W : Finset V) :
    inside (addVertex G N) (insert none (W.map Function.Embedding.some)) =
      inside G W + (W.filter (· ∈ N)).card := by
  rw [inside_insert _ (by simp), inside_some, Finset.filter_map, Finset.card_map]
  congr 2
  ext x
  simp only [Finset.mem_filter]
  rfl

lemma edges_addVertex [Fintype V] (N : Finset V) :
    (addVertex G N).edgeSet.ncard = G.edgeSet.ncard + N.card := by
  have h := inside_none G N Finset.univ
  have hu : insert none (Finset.univ.map Function.Embedding.some) = (Finset.univ : Finset (Option V)) := by
    ext (_ | x) <;> simp
  rw [hu, inside_univ, inside_univ] at h
  rw [h]; congr 2; ext; simp

omit [Finite V] in
/-- Each finite set of the new vertices is of one of the two kinds. -/
lemma option_cases (W : Finset (Option V)) : ∃ W' : Finset V,
    W = W'.map Function.Embedding.some ∨ W = insert none (W'.map Function.Embedding.some) := by
  refine ⟨W.eraseNone, ?_⟩
  by_cases h : none ∈ W
  · right; ext (_ | x) <;> simp [h]
  · left; ext (_ | x) <;> simp [h]

end moves

/-- Step 1, first move. -/
lemma laman_first {G : SimpleGraph V} (h : IsLaman G) {a b : V} (hab : a ≠ b) :
    IsLaman (firstMove G a b) := by
  have := h.finite
  have := Fintype.ofFinite V
  obtain ⟨h1, h2, h3⟩ := (isLaman_iff G).1 h
  have hN : firstMove G a b = addVertex G (({a, b} : Finset V) : Set V) := by simp [firstMove]
  rw [isLaman_iff, hN, edges_addVertex, Finset.card_pair hab, Finite.card_option]
  refine ⟨by omega, by omega, fun W hW => ?_⟩
  obtain ⟨W', rfl | rfl⟩ := option_cases W
  · rw [inside_some]
    simpa using h3 W' (by simpa using hW)
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hW ⊢
    rw [inside_none]
    have hle : (W'.filter (· ∈ (({a, b} : Finset V) : Set V))).card ≤ 2 := by
      rw [← Finset.card_pair hab]
      exact Finset.card_le_card fun x hx => by simpa using (Finset.mem_filter.1 hx).2
    have hle' := Finset.card_filter_le W' (· ∈ (({a, b} : Finset V) : Set V))
    by_cases hs : W'.card ≤ 1
    · -- at most one edge
      have : inside G W' = 0 := by
        have := inside_small G hs
        rw [inside]; change (within G W').ncard = 0; rw [this, Set.ncard_empty]
      omega
    · have := h3 W' (by omega)
      omega

/-- Step 1, second move. -/
lemma laman_second {G : SimpleGraph V} (h : IsLaman G) {a b c : V} (hab : G.Adj a b) (hca : c ≠ a)
    (hcb : c ≠ b) : IsLaman (secondMove G a b c) := by
  have := h.finite
  have := Fintype.ofFinite V
  obtain ⟨h1, h2, h3⟩ := (isLaman_iff G).1 h
  have hN : secondMove G a b c =
      addVertex (G.deleteEdges {s(a, b)}) (({a, b, c} : Finset V) : Set V) := by simp [secondMove]
  have hcard : ({a, b, c} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hca.symm, hcb.symm, rfl⟩
  have hdel := inside_delete G hab
  have htot := hdel Finset.univ
  simp only [Finset.mem_univ, and_self, ite_true, inside_univ] at htot
  rw [isLaman_iff, hN, edges_addVertex, hcard, Finite.card_option]
  refine ⟨by omega, by omega, fun W hW => ?_⟩
  obtain ⟨W', rfl | rfl⟩ := option_cases W
  · rw [inside_some, Finset.card_map] at *
    have := h3 W' hW
    have := hdel W'
    omega
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hW ⊢
    rw [inside_none]
    set F := W'.filter (· ∈ (({a, b, c} : Finset V) : Set V)) with hF
    have hsub : F ⊆ {a, b, c} := fun x hx => by simpa using (Finset.mem_filter.1 hx).2
    have hle' : F.card ≤ W'.card := Finset.card_filter_le _ _
    have hd := hdel W'
    by_cases hs : W'.card ≤ 1
    · have : inside G W' = 0 := by
        have := inside_small G hs
        rw [inside]; change (within G W').ncard = 0; rw [this, Set.ncard_empty]
      omega
    · have := h3 W' (by omega)
      by_cases h2 : F.card ≤ 2
      · omega
      · -- three new edges: then `a, b ∈ W'`, and the edge `ab` was removed
        have hE : F = {a, b, c} := Finset.eq_of_subset_of_card_le hsub (by omega)
        have ha : a ∈ W' := (Finset.mem_filter.1 (hE ▸ (by simp) : a ∈ F)).1
        have hb : b ∈ W' := (Finset.mem_filter.1 (hE ▸ (by simp) : b ∈ F)).1
        rw [ite_eq_left ⟨ha, hb⟩] at hd
        rw [hE, hcard]
        omega

/-- The graph with two vertices and one edge is a Laman graph. -/
lemma laman_edge (h : Nat.card V = 2) : IsLaman (⊤ : SimpleGraph V) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  have hF : Fintype.card V = 2 := by rw [← h, Nat.card_eq_fintype_card]
  have hE : (⊤ : SimpleGraph V).edgeSet.ncard = 1 := by
    have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
    rw [hF] at this
    rw [Set.ncard_eq_toFinset_card']
    exact this
  rw [isLaman_iff, h, hE]
  refine ⟨le_rfl, rfl, fun W hW => ?_⟩
  have hu : W = Finset.univ := (Finset.card_eq_iff_eq_univ W).1
    (le_antisymm (Finset.card_le_univ W) (hF ▸ hW))
  rw [hu, inside_univ, hE, Finset.card_univ, hF]

end Arche.Lessons.Rigidity.Counts
