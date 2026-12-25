import Arche.Lessons.Category.ProductExamples

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.product-examples.slice.twelve-places`, stated in the figure of
`I × I`. A `Graph` has a set `V` of points and a set `E` of edges, and the edge `e` goes from `s e` to `t e`.
A map of graphs has a part `onV` on the points and a part `onE` on the edges. `oneEdge` is the graph `I`,
with the points `0`, `1` and one edge `0 → 1`, and `prodGraph` has the pairs of points and the pairs of
edges.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.MultigraphCategory (Graph Hom)
open Arche.Lessons.Category.ProductExamples (prodGraph graphFst graphSnd graph_binary oneEdge)
open Arche.PairCodes (comparison)

/-- An isomorphism of graphs is a bijection on the points and on the edges. -/
theorem bijections {P Q : Graph.{0, 0}} (i : P ≅ Q) :
    Function.Bijective (Hom.onV i.hom) ∧ Function.Bijective (Hom.onE i.hom) := by
  have one : (i.hom ≫ i.inv : P ⟶ P) = 𝟙 P := i.hom_inv_id
  have two : (i.inv ≫ i.hom : Q ⟶ Q) = 𝟙 Q := i.inv_hom_id
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨Hom.onV i.inv, ?_, ?_⟩,
    Function.bijective_iff_has_inverse.mpr ⟨Hom.onE i.inv, ?_, ?_⟩⟩
  · exact congrFun (congrArg Hom.onV one)
  · exact congrFun (congrArg Hom.onV two)
  · exact congrFun (congrArg Hom.onE one)
  · exact congrFun (congrArg Hom.onE two)

/-- Claim `m3`. `I` has one edge, from `0` to `1`, and so none that stays in one place. The graph of pairs is
a product of `I` with itself. Every product of `I` with itself has four points, one for each pair of points
of `I`, and exactly one edge. This edge goes from the point with the entries `0, 0` to the point with the
entries `1, 1`, and so the two other points are on no edge. -/
theorem certificate :
    (∀ e : oneEdge.E, oneEdge.s e = (0 : Fin 2) ∧ oneEdge.t e = (1 : Fin 2)) ∧
    Product (C := Graph.{0, 0}) (P := prodGraph oneEdge oneEdge) (graphFst oneEdge oneEdge)
      (graphSnd oneEdge oneEdge) ∧
    ∀ {P : Graph.{0, 0}} (p q : P ⟶ oneEdge), Product p q →
      Function.Bijective (fun x : P.V => ((Hom.onV p x, Hom.onV q x) : Fin 2 × Fin 2)) ∧
      Nat.card P.V = 4 ∧ Nat.card P.E = 1 ∧
      ∀ e : P.E, (Hom.onV p (P.s e) = (0 : Fin 2) ∧ Hom.onV q (P.s e) = (0 : Fin 2)) ∧
        Hom.onV p (P.t e) = (1 : Fin 2) ∧ Hom.onV q (P.t e) = (1 : Fin 2) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, graph_binary _ _, fun {P} p q h => ?_⟩
  obtain ⟨i, ⟨one, two⟩, _⟩ := comparison h (graph_binary oneEdge oneEdge)
  obtain ⟨points, edges⟩ := bijections i
  have entries : (fun x : P.V => ((Hom.onV p x, Hom.onV q x) : Fin 2 × Fin 2)) = Hom.onV i.hom := by
    rw [← one, ← two]
    rfl
  refine ⟨entries ▸ points, ?_, ?_, fun e => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · refine (Nat.card_congr (Equiv.ofBijective _ points)).trans ?_
    change Nat.card (Fin 2 × Fin 2) = 4
    simp
  · refine (Nat.card_congr (Equiv.ofBijective _ edges)).trans ?_
    change Nat.card (Unit × Unit) = 1
    simp
  · exact (congrFun (Hom.source p) e).symm
  · exact (congrFun (Hom.source q) e).symm
  · exact (congrFun (Hom.target p) e).symm
  · exact (congrFun (Hom.target q) e).symm

end Arche.Developments.TwelvePlaces.Claim3
