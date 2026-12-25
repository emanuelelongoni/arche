import Arche.Lessons.First.W9Graphs.FourPoints
import Arche.Lessons.First.W9Graphs.Pentagon

set_option autoImplicit false

open Finset SimpleGraph
open Arche.Lessons.First.W9Graphs

namespace Arche.Developments.SameGraph.Claim1

/-!
Certificate for the claim `m1` of `dev.comb.graphs.maps.same-graph`, stated in the section "How many
pentagons are there?" and in the test in the problem "All graphs with four points".

`G ≃g H` is the type of the isomorphisms from `G` to `H`, so `G ≃g G` is that of the symmetries of `G`.
The vertices `1, ..., n` of the text are the elements `0, ..., n - 1` of `Fin n`.
-/

/-- The copies of `G`: the graphs on the vertices `1, ..., n` that are isomorphic to `G`. -/
abbrev Copies (n : ℕ) {V : Type*} (G : SimpleGraph V) : Type :=
  {H : SimpleGraph (Fin n) // Nonempty (H ≃g G)}

/-- The graph that one gets if the vertex `s i` of `G` receives the name `i`. -/
abbrev named {n : ℕ} {V : Type*} (G : SimpleGraph V) (s : Fin n ≃ V) : SimpleGraph (Fin n) :=
  G.comap s

/-- To write the names on `G` is the same as to choose a copy and an isomorphism from it to `G`. -/
def names {n : ℕ} {V : Type*} (G : SimpleGraph V) :
    (Fin n ≃ V) ≃ Σ H : Copies n G, (H.1 ≃g G) where
  toFun s := ⟨⟨named G s, ⟨⟨s, Iff.rfl⟩⟩⟩, ⟨s, Iff.rfl⟩⟩
  invFun t := t.2.toEquiv
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨H, hH⟩, ⟨s, hs⟩⟩
    obtain rfl : named G s = H := by
      ext x y
      exact hs
    rfl

/-- From each copy there are as many isomorphisms to `G` as `G` has symmetries. -/
def fibre {n : ℕ} {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin n)} (e : H ≃g G) :
    (H ≃g G) ≃ (G ≃g G) where
  toFun f := e.symm.trans f
  invFun f := e.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

/-- The number of copies times the number of symmetries is `n!`. -/
theorem copies_mul_symmetries {n : ℕ} {V : Type*} [Finite V] (hV : Nat.card V = n)
    (G : SimpleGraph V) : Nat.card (Copies n G) * Nat.card (G ≃g G) = n.factorial := by
  classical
  have := Fintype.ofFinite V
  let s : Fin n ≃ V := (Finite.equivFinOfCardEq hV).symm
  have e : (Σ H : Copies n G, (H.1 ≃g G)) ≃ Copies n G × (G ≃g G) :=
    (Equiv.sigmaCongrRight fun H => fibre H.2.some).trans (Equiv.sigmaEquivProd _ _)
  rw [← Nat.card_prod, ← Nat.card_congr e, ← Nat.card_congr (names G),
    Nat.card_eq_fintype_card, Fintype.card_equiv s, Fintype.card_fin]

/-- Two ways to write the names give the same graph exactly if they differ by a symmetry. -/
theorem same_graph {n : ℕ} {V : Type*} (G : SimpleGraph V) (s t : Fin n ≃ V) :
    named G s = named G t ↔ ∃ e : G ≃g G, ∀ i, t i = e (s i) := by
  constructor
  · intro h
    refine ⟨⟨s.symm.trans t, fun {x y} => ?_⟩, fun i => by simp⟩
    have := congrArg (fun H : SimpleGraph (Fin n) => H.Adj (s.symm x) (s.symm y)) h
    simpa [named] using this.symm
  · rintro ⟨e, he⟩
    ext x y
    simp only [named, comap_adj, he, e.map_adj_iff]

/-- The symmetries as permutations of the vertices. -/
def symmetries {V : Type*} (G : SimpleGraph V) :
    (G ≃g G) ≃ {σ : Equiv.Perm V // ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y} where
  toFun e := ⟨e.toEquiv, fun _ _ => e.map_adj_iff⟩
  invFun σ := ⟨σ.1, σ.2 _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The numbers of symmetries of the eleven graphs with four vertices. -/
theorem symmetries_four (i : Fin 11) : Nat.card (FourPoints.graph i ≃g FourPoints.graph i) =
    (![24, 4, 2, 8, 6, 2, 6, 8, 2, 4, 24] : _ → ℕ) i := by
  rw [Nat.card_congr (symmetries _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert i
  decide +kernel

/-- The numbers of copies of the eleven graphs with four vertices. -/
theorem copies_four (i : Fin 11) : Nat.card (Copies 4 (FourPoints.graph i)) =
    (![1, 6, 12, 3, 4, 12, 4, 3, 12, 6, 1] : _ → ℕ) i := by
  have h := copies_mul_symmetries (n := 4) (by simp) (FourPoints.graph i)
  rw [symmetries_four, show Nat.factorial 4 = 24 from rfl] at h
  revert h
  generalize Nat.card (Copies 4 (FourPoints.graph i)) = c
  fin_cases i <;> simp <;> omega

/-- The claim `m1`. -/
theorem certificate :
    -- for every graph with `n` vertices: copies times symmetries is `n!`
    (∀ (n : ℕ) (V : Type*) [Finite V], Nat.card V = n → ∀ G : SimpleGraph V,
      Nat.card (Copies n G) * Nat.card (G ≃g G) = n.factorial) ∧
    -- two ways to write the names give the same edges exactly if they differ by a symmetry
    (∀ (n : ℕ) (V : Type*) (G : SimpleGraph V) (s t : Fin n ≃ V),
      named G s = named G t ↔ ∃ e : G ≃g G, ∀ i, t i = e (s i)) ∧
    -- twelve pentagons on five vertices, and ten symmetries
    Nat.card (Copies 5 (cycleGraph 5)) = 12 ∧
    Nat.card (cycleGraph 5 ≃g cycleGraph 5) = 10 ∧
    -- the eleven graphs with four vertices, given by their edges: every graph with four vertices is
    -- isomorphic to exactly one of them
    (∀ G : SimpleGraph (Fin 4), ∃! i, Nonempty (G ≃g FourPoints.graph i)) ∧
    -- the numbers of their edges
    (∀ i, #(FourPoints.graph i).edgeFinset =
      (![0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 6] : Fin 11 → ℕ) i) ∧
    -- the numbers of their copies: among those with three edges the claw has 4, the path 12 and the
    -- triangle with a separate vertex 4
    (∀ i, Nat.card (Copies 4 (FourPoints.graph i)) =
      (![1, 6, 12, 3, 4, 12, 4, 3, 12, 6, 1] : Fin 11 → ℕ) i) ∧
    -- the sum is the number of all graphs on these vertices
    ∑ i, Nat.card (Copies 4 (FourPoints.graph i)) = 64 ∧
    Nat.card (SimpleGraph (Fin 4)) = 64 := by
  have twelve : Nat.card (Copies 5 (cycleGraph 5)) = 12 := Pentagon.pentagon.2.2.2.1
  have sum : ∑ i, Nat.card (Copies 4 (FourPoints.graph i)) = 64 := by
    simp only [copies_four]
    decide
  have one (G : SimpleGraph (Fin 4)) : ∃! i, Nonempty (G ≃g FourPoints.graph i) :=
    FourPoints.four_points.1 (Fin 4) (by simp) G
  refine ⟨fun n V _ hV G => copies_mul_symmetries hV G, fun n V G s t => same_graph G s t, twelve,
    ?_, one, FourPoints.edge_numbers, copies_four, sum, ?_⟩
  · have h := copies_mul_symmetries (n := 5) (by simp) (cycleGraph 5)
    rw [twelve, show Nat.factorial 5 = 120 from rfl] at h
    omega
  · -- `2 ^ 6`, counted by the sets of pairs
    have six : Fintype.card (Pentagon.Pair (Fin 4)) = 6 := by
      rw [Fintype.card_subtype]; decide
    rw [Nat.card_congr (Pentagon.graphEquiv (Fin 4)), Nat.card_eq_fintype_card, Fintype.card_set, six]
    norm_num

end Arche.Developments.SameGraph.Claim1
