import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.tensors.universal.place-for-pairs`, stated in the section
"Forget how it was built".

The tensor product is Mathlib's `U ⊗[K] V`. Mathlib's `IsBilinearMap K f` says that `f u v` is
additive and homogeneous in `u` and in `v`.
-/

open scoped TensorProduct
open Module

universe w

/-- The pair `(X, s)` has the universal property for bilinear maps on `U × V`: `s` is bilinear, and
every bilinear map `f` into a space `W` is `σ ∘ s` for exactly one linear map `σ : X → W`. The
spaces `W` range over one universe `w`. -/
def Universal (K : Type*) {U V X : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X] (s : U → V → X) : Prop :=
  IsBilinearMap K s ∧
    ∀ (W : Type w) [AddCommGroup W] [Module K W] (f : U → V → W), IsBilinearMap K f →
      ∃! σ : X →ₗ[K] W, ∀ u v, σ (s u v) = f u v

section
variable {K U V X ι κ : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

/-- The map `s(u, v) = ∑ xᵢ yⱼ bᵢⱼ`, where `xᵢ` and `yⱼ` are the coordinates of `u` and `v`. The sum
is over the finitely many coordinates that are not `0`. -/
noncomputable def coordinateMap (p : Basis ι K U) (q : Basis κ K V) (b : Basis (ι × κ) K X)
    (u : U) (v : V) : X :=
  ∑ i ∈ (p.repr u).support, ∑ j ∈ (q.repr v).support, (p.repr u i * q.repr v j) • b (i, j)

/-- The coordinate map is the product `u ⊗ v`, followed by the isomorphism that sends the products
of basis vectors to the vectors `b i j`. -/
theorem coordinateMap_eq (p : Basis ι K U) (q : Basis κ K V) (b : Basis (ι × κ) K X)
    (u : U) (v : V) :
    coordinateMap p q b u v = (p.tensorProduct q).equiv b (Equiv.refl _) (u ⊗ₜ[K] v) := by
  have hu : u = ∑ i ∈ (p.repr u).support, p.repr u i • p i := (p.linearCombination_repr u).symm
  have hv : v = ∑ j ∈ (q.repr v).support, q.repr v j • q j := (q.linearCombination_repr v).symm
  conv_rhs => rw [hu, hv]
  rw [TensorProduct.sum_tmul, map_sum, coordinateMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (p.tensorProduct q).equiv b (Equiv.refl _) (p i ⊗ₜ[K] q j) = b (i, j) := by
    rw [← Basis.tensorProduct_apply p q i j, Basis.equiv_apply]
    rfl
  rw [TensorProduct.smul_tmul_smul, LinearEquiv.map_smul, h]

/-- The coordinate map has the universal property. -/
theorem universal_coordinateMap (p : Basis ι K U) (q : Basis κ K V) (b : Basis (ι × κ) K X) :
    Universal.{w} K (coordinateMap p q b) := by
  refine ⟨⟨fun u u' v => ?_, fun c u v => ?_, fun u v v' => ?_, fun c u v => ?_⟩, ?_⟩
  · simp only [coordinateMap_eq, TensorProduct.add_tmul, map_add]
  · rw [coordinateMap_eq, coordinateMap_eq, ← map_smul, TensorProduct.smul_tmul']
  · simp only [coordinateMap_eq, TensorProduct.tmul_add, map_add]
  · rw [coordinateMap_eq, coordinateMap_eq, ← map_smul, TensorProduct.tmul_smul]
  · intro W _ _ f hf
    refine ⟨(TensorProduct.lift hf.toLinearMap).comp
      ((p.tensorProduct q).equiv b (Equiv.refl _)).symm.toLinearMap, fun u v => ?_, ?_⟩
    · rw [coordinateMap_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
      rfl
    · intro τ hτ
      rw [LinearEquiv.eq_comp_toLinearMap_symm]
      refine TensorProduct.ext' fun u v => ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← coordinateMap_eq, hτ,
        TensorProduct.lift.tmul]
      rfl
end

/-- The claim `m4`. -/
theorem certificate {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] :
    -- `s` is bilinear, takes the basis vectors to the basis vectors and has the universal property
    (∀ (ι κ X : Type*) [AddCommGroup X] [Module K X]
      (p : Basis ι K U) (q : Basis κ K V) (b : Basis (ι × κ) K X),
      IsBilinearMap K (coordinateMap p q b) ∧
      (∀ i j, coordinateMap p q b (p i) (q j) = b (i, j)) ∧
      Universal.{w} K (coordinateMap p q b)) ∧
    -- the products of basis vectors are a basis of the tensor product
    (∀ (ι κ : Type*) (p : Basis ι K U) (q : Basis κ K V),
      ∃ B : Basis (ι × κ) K (U ⊗[K] V), ∀ i j, B (i, j) = p i ⊗ₜ[K] q j) ∧
    -- the dimension
    (FiniteDimensional K U → FiniteDimensional K V →
      FiniteDimensional K (U ⊗[K] V) ∧ finrank K (U ⊗[K] V) = finrank K U * finrank K V) ∧
    -- the tensor product of two spaces that are not `0` is not `0`
    ((∃ u : U, u ≠ 0) → (∃ v : V, v ≠ 0) → ∃ z : U ⊗[K] V, z ≠ 0) := by
  refine ⟨fun ι κ X _ _ p q b => ?_, fun ι κ p q => ?_, fun _ _ => ?_, ?_⟩
  · refine ⟨(universal_coordinateMap.{w} p q b).1, fun i j => ?_, universal_coordinateMap p q b⟩
    rw [coordinateMap_eq, ← Basis.tensorProduct_apply, Basis.equiv_apply]
    rfl
  · exact ⟨p.tensorProduct q, fun i j => Basis.tensorProduct_apply p q i j⟩
  · exact ⟨.of_basis ((finBasis K U).tensorProduct (finBasis K V)), finrank_tensorProduct⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    have : Nontrivial U := ⟨u, 0, hu⟩
    have : Nontrivial V := ⟨v, 0, hv⟩
    let p := Basis.ofVectorSpace K U
    let q := Basis.ofVectorSpace K V
    obtain ⟨i⟩ := p.index_nonempty
    obtain ⟨j⟩ := q.index_nonempty
    exact ⟨_, (p.tensorProduct q).ne_zero (i, j)⟩

end Arche.Developments.PlaceForPairs.Claim4
