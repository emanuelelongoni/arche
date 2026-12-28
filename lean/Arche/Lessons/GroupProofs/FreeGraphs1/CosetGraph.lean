import Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
import Arche.Lessons.GroupProofs.FreeGraphs1.Shared
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Pointwise

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared

universe u

variable {X : Type u} (H : Subgroup (FreeGroup X))

/-- One edge labelled `x` starts at the coset `c`, by definition; the edges labelled `x` that end
at `c` start at `c x⁻¹`, and there is one. -/
theorem cosetGraph_complete : Complete (cosetGraph H) := by
  intro (c : Cosets H) x
  refine ⟨⟨(c, x), rfl, rfl⟩, ⟨(move H (of x)⁻¹ c, x), rfl, ?_⟩⟩
  change move H (of x) (move H (of x)⁻¹ c) = c
  rw [move_move, inv_mul_cancel, move_one]

/-- Every vertex `Hg` is joined to the base vertex by the walk that reads `g`. -/
theorem cosetGraph_connected : (cosetGraph H).Connected := by
  have h (c : Cosets H) : ∃ s, (cosetGraph H).IsWalk (coset H 1) s c := by
    induction c using Quotient.inductionOn with
    | _ g =>
      obtain ⟨l, rfl⟩ := Quot.exists_rep g
      obtain ⟨s, hs, -⟩ := exists_walk H l (coset H 1)
      rw [move_coset, one_mul] at hs
      exact ⟨s, hs⟩
  intro a b
  obtain ⟨s, hs⟩ := h a
  obtain ⟨t, ht⟩ := h b
  exact ⟨invRev s ++ t, XGraph.isWalk_append.mpr ⟨_, XGraph.isWalk_invRev hs, ht⟩⟩

/-- `(Hg) · w = Hgw`: the walk from `Hg` that reads `w` exists, and it ends at `Hgw`. -/
theorem read_iff (g : FreeGroup X) (l : List (X × Bool)) (c : Cosets H) :
    (∃ s, (cosetGraph H).IsWalk (coset H g) s c ∧ (cosetGraph H).label s = l) ↔
      c = coset H (g * mk l) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact walk_end H hs
  · rintro rfl
    exact exists_walk H l (coset H g)

/-- A word is read along a closed walk at `Hg` exactly when `Hgw = Hg`, that is, when
`g w g⁻¹ ∈ H`. -/
theorem closed_iff (g : FreeGroup X) (l : List (X × Bool)) :
    (∃ s, (cosetGraph H).IsWalk (coset H g) s (coset H g) ∧ (cosetGraph H).label s = l) ↔
      g * mk l * g⁻¹ ∈ H := by
  rw [read_iff, coset_eq]

/-- `g⁻¹ H g` as a subgroup. -/
theorem mem_conj (g a : FreeGroup X) :
    a ∈ H.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * a * g⁻¹ ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem loops_coset (g : FreeGroup X) :
    (cosetGraph H).loops (coset H g) = H.map (MulAut.conj g⁻¹).toMonoidHom := by
  ext a
  rw [mem_conj]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (closed_iff H g _).mp ⟨s, hs, rfl⟩
  · intro h
    obtain ⟨l, rfl⟩ := Quot.exists_rep a
    obtain ⟨s, h1, h2⟩ := (closed_iff H g l).mpr h
    exact ⟨s, h1, by rw [h2]; rfl⟩

theorem loops_base : (cosetGraph H).loops (coset H 1) = H := by
  ext a
  rw [loops_coset, mem_conj, one_mul, inv_one, mul_one]

/-- The number of vertices is the index. -/
theorem card_vertices : Nat.card (cosetGraph H).V = H.index :=
  Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)

/-- `grp.free.coset-graph.proof-compute-the-edges-at-a-coset`.
For a subgroup `H` of `F(X)`: the coset graph is folded, complete and connected; the walks from `Hg`
that read `w` end at `Hgw`, and there is one; the words read along closed walks at `Hg` are those
with value in `g⁻¹Hg`, so the subgroup of the graph at `Hg` is `g⁻¹Hg`, and at `H` it is `H`; the
vertices are the right cosets, which correspond to the left cosets, and their number is the index
(both `0` when it is infinite); there is one edge for each pair of a vertex and an element of
`X`. -/
theorem coset_graph_properties :
    ((cosetGraph H).Folded ∧ Complete (cosetGraph H) ∧ (cosetGraph H).Connected ∧
      ∀ (g : FreeGroup X) (l : List (X × Bool)) (c : Cosets H),
        (∃ s, (cosetGraph H).IsWalk (coset H g) s c ∧ (cosetGraph H).label s = l) ↔
          c = coset H (g * mk l)) ∧
    ((∀ (g : FreeGroup X) (l : List (X × Bool)),
        (∃ s, (cosetGraph H).IsWalk (coset H g) s (coset H g) ∧ (cosetGraph H).label s = l) ↔
          mk l ∈ H.map (MulAut.conj g⁻¹).toMonoidHom) ∧
      (∀ g : FreeGroup X,
        (cosetGraph H).loops (coset H g) = H.map (MulAut.conj g⁻¹).toMonoidHom) ∧
      (cosetGraph H).loops (coset H 1) = H) ∧
    (Nonempty ((cosetGraph H).V ≃ FreeGroup X ⧸ H) ∧
      Nat.card (cosetGraph H).V = H.index ∧
      Function.Bijective (fun e : (cosetGraph H).E =>
        ((cosetGraph H).start e, (cosetGraph H).lab e)) ∧
      ∀ n k : ℕ, Nat.card X = n → H.index = k →
        Nat.card (cosetGraph H).V = k ∧ Nat.card (cosetGraph H).E = k * n) := by
  refine ⟨⟨cosetGraph_folded H, cosetGraph_complete H, cosetGraph_connected H, read_iff H⟩,
    ⟨fun g l => (closed_iff H g l).trans (mem_conj H g _).symm, loops_coset H, loops_base H⟩,
    ⟨QuotientGroup.quotientRightRelEquivQuotientLeftRel H⟩, card_vertices H,
    Function.bijective_id, ?_⟩
  rintro n k rfl rfl
  refine ⟨card_vertices H, ?_⟩
  rw [← card_vertices H]
  exact Nat.card_prod (Cosets H) X

end Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
