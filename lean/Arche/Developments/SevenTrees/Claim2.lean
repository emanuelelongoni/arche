import Arche.Lessons.First.G1Motions.Isometry

set_option autoImplicit false

namespace Arche.Developments.SevenTrees.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.motions.isometry.seven-trees`, stated in the exercise
"The error is zero" and in the sentences after it.

Euclidean spaces are given as in the certificate of `geo.motions.isometry`, in any dimension. The
point `O + v` is `v +ᵥ O`, and `HasLinearPart f L` says that `f(P + v) = f(P) + L(v)` for all points
`P` and all vectors `v`.
-/

open Arche.Lessons.First.G1Motions.Isometry
open scoped RealInnerProductSpace

/-- The claim `m2`. -/
theorem certificate {V W X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace Y] [NormedAddTorsor W Y] :
    -- let `f : X → Y` keep all distances
    (∀ f : X → Y, (∀ P Q : X, dist (f P) (f Q) = dist P Q) →
      -- let `O` be a point, and `g(v) = f(O + v) - f(O)`
      (∀ (O : X) (g : V → W), (∀ v, g v = f (v +ᵥ O) -ᵥ f O) →
        (∀ v, ‖g v‖ = ‖v‖) ∧ (∀ v w, ‖g v - g w‖ = ‖v - w‖) ∧ (∀ v w, ⟪g v, g w⟫ = ⟪v, w⟫) ∧
        -- the errors are 0
        (∀ v w, g (v + w) - g v - g w = 0) ∧ (∀ (c : ℝ) (v : V), g (c • v) - c • g v = 0) ∧
        -- so `g` is linear, it is the linear part of `f`, and it keeps inner products
        ∃ L : V →ₗ[ℝ] W, (∀ v, L v = g v) ∧ (∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) ∧
          ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫) ∧
      -- `f` is injective
      Function.Injective f) ∧
    -- if the two spaces are equal and of finite dimension, `f` is bijective
    (FiniteDimensional ℝ V → ∀ f : X → X, (∀ P Q : X, dist (f P) (f Q) = dist P Q) →
      Function.Bijective f) := by
  refine ⟨fun f hf => ⟨fun O g hg => ?_, KeepsDistances.injective hf⟩,
    (isometry_by_inner_products (V := V) (W := V) (X := X) (Y := X)).2⟩
  obtain rfl : g = shiftMap f O := funext hg
  refine ⟨norm_shiftMap hf O, norm_shiftMap_sub hf O, inner_shiftMap hf O, fun v w => ?_,
    fun c v => ?_, ?_⟩
  · rw [shiftMap_add hf, add_sub_cancel_left, sub_self]
  · rw [shiftMap_smul hf, sub_self]
  · obtain ⟨L, hL, hi⟩ := exists_linearPart (V := V) (W := W) hf
    exact ⟨L, fun v => by rw [shiftMap, hL O v, vadd_vsub], hL, hi⟩

end Arche.Developments.SevenTrees.Claim2
