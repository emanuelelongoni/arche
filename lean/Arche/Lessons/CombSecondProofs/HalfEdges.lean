import Arche.Lessons.CombSecondProofs.KonigLinear
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! In a triangle, halves of edges give more than whole edges. -/

namespace Arche.Lessons.CombSecondProofs.HalfEdges
open Finset

section Graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Numbers `x_e ≥ 0` on the edges, with a sum of at most `1` at each vertex. -/
def Shares (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e) ∧ ∀ v, ∑ e ∈ G.edgeFinset with v ∈ e, x e ≤ 1

/-- Edges of which no two have a common end. -/
def Separate (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f
end Graph

/-- comb.second-proofs.false-half-edges.witness, the numbers. Half of each edge of the triangle
gives `1` at each vertex and `3/2` in all, the largest number of separate edges is `1`, and the
three equations for the vertices have only the solution `0`. -/
theorem triangle :
    (∀ v, ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset with v ∈ e, (1 / 2 : ℝ) = 1) ∧
    ∑ _e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, (1 / 2 : ℝ) = 3 / 2 ∧
    IsGreatest {m | ∃ M, Separate (⊤ : SimpleGraph (Fin 3)) M ∧ M.card = m} 1 ∧
    ∀ z₁₂ z₁₃ z₂₃ : ℝ, z₁₂ + z₁₃ = 0 → z₁₂ + z₂₃ = 0 → z₁₃ + z₂₃ = 0 →
      z₁₂ = 0 ∧ z₁₃ = 0 ∧ z₂₃ = 0 := by
  have two : ∀ v : Fin 3,
      ((⊤ : SimpleGraph (Fin 3)).edgeFinset.filter fun e => v ∈ e).card = 2 := by decide
  have three : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  -- Any two edges of the triangle have a common end.
  have meet : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      ∀ f ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, ∃ v, v ∈ e ∧ v ∈ f := by decide
  refine ⟨fun v => ?_, ?_, ⟨⟨{s(0, 1)}, ⟨?_, ?_⟩, card_singleton _⟩, ?_⟩, ?_⟩
  · rw [sum_const, two]; norm_num
  · rw [sum_const, three]; norm_num
  · simp
  · intro e he f hf v _ _
    rw [mem_singleton.mp he, mem_singleton.mp hf]
  · rintro _ ⟨M, ⟨sub, sep⟩, rfl⟩
    refine card_le_one.mpr fun e he f hf => ?_
    obtain ⟨v, i, j⟩ := meet e (sub he) f (sub hf)
    exact sep e he f hf v i j
  · intro a b c h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

/-- comb.second-proofs.false-half-edges.witness. The claim fails: `m` is the largest number of
edges of which no two have a common end. -/
theorem counterexample :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x : Sym2 V → ℝ) (m : ℕ), Shares G x →
      IsGreatest {m | ∃ M, Separate G M ∧ M.card = m} m → ∑ e ∈ G.edgeFinset, x e ≤ m := by
  intro claim
  obtain ⟨point, total, best, -⟩ := triangle
  have := claim (Fin 3) ⊤ (fun _ => 1 / 2) 1 ⟨fun _ _ => by norm_num, fun v => (point v).le⟩ best
  rw [total] at this
  norm_num at this

open scoped Classical in
/-- comb.second-proofs.false-half-edges.witness, the remark. With two sides the claim is true. -/
theorem two_sides {A B : Type} [Fintype A] [Fintype B] (E : A → B → Prop)
    (x : KonigLinear.Ed E → ℝ) (hx : KonigLinear.Shares x) :
    ∃ M, Matchings.Konig.Match E M ∧ ∑ e, x e ≤ M.card := by
  obtain ⟨u, _, m, hu, su, top, -⟩ := KonigLinear.fractional E
  obtain ⟨M, hM, size⟩ := KonigLinear.whole hu su top
  exact ⟨M, hM, size ▸ top x hx⟩

end Arche.Lessons.CombSecondProofs.HalfEdges
