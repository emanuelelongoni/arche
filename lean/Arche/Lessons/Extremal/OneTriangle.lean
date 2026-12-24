import Arche.Lessons.Extremal.Removal
import Arche.Lessons.Extremal.Shared
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Graphs in which every edge lies in exactly one triangle

The triangles have no common edges. Their number is a third of the number of the edges, and it is
also a lower bound for the number of the edges that must be removed to destroy all of them.
-/

open Finset

namespace Arche.Lessons.Extremal.OneTriangle

universe u

/-- Every edge lies in exactly one triangle. -/
def InOneTriangle {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → ∃! t : Finset V, G.IsNClique 3 t ∧ x ∈ t ∧ y ∈ t

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- There are `m / 3` triangles. -/
lemma three_mul_triangles (h : InOneTriangle G) : #(G.cliqueFinset 3) * 3 = #G.edgeFinset := by
  have := card_mul_eq_card_mul (s := G.edgeFinset) (t := G.cliqueFinset 3)
    (fun e t => ∀ v ∈ e, v ∈ t) (m := 1) (n := 3) ?_ ?_
  · omega
  · intro e he
    induction e with
    | mk x y =>
      obtain ⟨t, ⟨ht, hx, hy⟩, hu⟩ := h x y (by simpa using he)
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext t'
      simp only [mem_bipartiteAbove, SimpleGraph.mem_cliqueFinset_iff, mem_singleton,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun hh => hu t' ⟨hh.1, hh.2⟩, fun hh => hh ▸ ⟨ht, hx, hy⟩⟩
  · intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    rw [card_eq_three]
    refine ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, ?_⟩
    · simp [hbc.ne, hab.ne.symm]
    · simp [hab.ne, hac.ne]
    · simp [hab.ne, hac.ne]
    · ext e
      induction e with
      | mk x y =>
        simp only [mem_bipartiteBelow, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_insert, mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hxy, hx, hy⟩
          have := hxy.ne
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-- There are at most `n² / 6` triangles. -/
lemma triangles_le (h : InOneTriangle G) :
    (#(G.cliqueFinset 3) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 6 := by
  have h1 : (#(G.cliqueFinset 3) : ℝ) * 3 = #G.edgeFinset := by
    exact_mod_cast three_mul_triangles G h
  have h2 : (2 * #G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have : 2 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
      rw [← G.sum_degrees_eq_twice_card_edges, sq]
      calc _ ≤ ∑ _v : V, Fintype.card V := sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
        _ = _ := by simp
    exact_mod_cast this
  linarith

/-- Certifies `x.comb.extremal.one-triangle.solution`: for each `ε > 0` every graph with
sufficiently many vertices in which every edge lies in exactly one triangle has at most `ε n²`
edges. -/
theorem few_edges (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x y, G.Adj x y → ∃! t : Finset V, G.IsNClique 3 t ∧ x ∈ t ∧ y ∈ t) →
        (#G.edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, hrem⟩ := Removal.removal.{u} (ε / 3) (by positivity)
  refine ⟨⌈1 / (6 * δ)⌉₊, fun V _ _ G _ hn h => ?_⟩
  have hn' : 1 / (6 * δ) ≤ Fintype.card V := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : 1 ≤ 6 * δ * Fintype.card V := by rwa [div_le_iff₀' (by positivity)] at hn'
  obtain ⟨S, _, hS, hfree⟩ := hrem V G (by
    calc _ ≤ (Fintype.card V : ℝ) ^ 2 / 6 := triangles_le G h
      _ ≤ 6 * δ * Fintype.card V * ((Fintype.card V : ℝ) ^ 2 / 6) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring)
  -- each triangle loses an edge, and these edges are different
  have hTS := Shared.card_le_of_edge_disjoint S hfree (G.cliqueFinset 3) id
    (fun t ht => SimpleGraph.mem_cliqueFinset_iff.mp ht) (by
      intro t ht t' ht' a b hab ha hb ha' hb'
      have hc := SimpleGraph.mem_cliqueFinset_iff.mp ht
      have hc' := SimpleGraph.mem_cliqueFinset_iff.mp ht'
      exact (h a b (hc.isClique ha hb hab)).unique ⟨hc, ha, hb⟩ ⟨hc', ha', hb'⟩)
  have hTS' : (#(G.cliqueFinset 3) : ℝ) ≤ #S := by exact_mod_cast hTS
  have h3 : (#(G.cliqueFinset 3) : ℝ) * 3 = #G.edgeFinset := by
    exact_mod_cast three_mul_triangles G h
  linarith

end Arche.Lessons.Extremal.OneTriangle
