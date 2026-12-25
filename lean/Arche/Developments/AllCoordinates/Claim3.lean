import Arche.Lessons.First.W4Topology.Products

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.top.built.product-map.all-coordinates`, stated in the section
"Known by its coordinates".
-/

namespace Arche.Developments.AllCoordinates.Claim3

open Topology
open Arche.Lessons.First.W4Topology.Bases (IsBase)
open Arche.Lessons.First.W4Topology.Products

universe u v w

/-- Certifies the claim. The topology `Pi.topologicalSpace` is the product topology of the text: it
has the boxes with finitely many restricted coordinates as a base. For it a map from any space `W` is
continuous if and only if all its coordinates are. A topology `τ` on the product with this property
is the product topology; it is enough that `τ` has it for the spaces `W` in the universe of the
product. -/
theorem certificate (ι : Type u) (X : ι → Type v) [t : ∀ i, TopologicalSpace (X i)] :
    IsBase Pi.topologicalSpace (boxes t) ∧
    (∀ (W : Type w) [TopologicalSpace W] (f : W → ∀ i, X i),
      Continuous f ↔ ∀ i, Continuous ((fun x : ∀ i, X i => x i) ∘ f)) ∧
    ∀ τ : TopologicalSpace (∀ i, X i),
      (∀ (W : Type max u v) [TW : TopologicalSpace W] (f : W → ∀ i, X i),
        Continuous[TW, τ] f ↔ ∀ i, Continuous[TW, t i] ((fun x : ∀ i, X i => x i) ∘ f)) →
      τ = Pi.topologicalSpace :=
  ⟨isBase_boxes, fun _ _ f => continuous_iff f, fun _ h => unique h⟩

end Arche.Developments.AllCoordinates.Claim3
