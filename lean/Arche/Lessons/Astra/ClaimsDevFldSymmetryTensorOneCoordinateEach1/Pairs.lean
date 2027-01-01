import Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.SquarePairs
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Cyclic
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Radical
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Biquadratic

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Pairs
open Polynomial IntermediateField SquarePairs
open IntermediateField.AdjoinSimple (gen)

theorem certificate :
    (∀ (K : Type*) [Field K] [Algebra ℚ K]
        [IsSplittingField ℚ K (X ^ 4 - C 2 : ℚ[X])],
      let A := block (fun x y : K => y = x)
      let B := block (fun x y : K => y = -x)
      let D := block (fun x y : K => y ^ 2 = -(x ^ 2))
      oneOrbit A ∧ oneOrbit B ∧ oneOrbit D ∧
      A.ncard = 4 ∧ B.ncard = 4 ∧ D.ncard = 8 ∧
      ∀ x y : K, x ^ 4 = 2 → y ^ 4 = 2 → (x,y) ∈ A ∨ (x,y) ∈ B ∨ (x,y) ∈ D) ∧
    (∀ (E : Type*) [Field E] [CharZero E] (a : E), a ^ 4 = 2 →
      ∃ τ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, τ (gen ℚ a) = -(gen ℚ a) ∧ τ ≠ AlgEquiv.refl ∧
        ∀ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ = AlgEquiv.refl ∨ σ = τ) ∧
    (∀ (E : Type*) [Field E] [CharZero E] (a : E), a ^ 3 = 2 →
      ∀ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ = AlgEquiv.refl) ∧
    (∀ (E : Type*) [Field E] [Algebra ℚ E] (a : E), a^2 = 2 → IsGalois ℚ ℚ⟮a⟯) ∧
    (∀ (E : Type*) [Field E] [Algebra ℚ E] (a : E), a^3 - 3*a + 1 = 0 →
      IsGalois ℚ ℚ⟮a⟯) ∧
    (∀ (E : Type*) [Field E] [Algebra ℚ E] (a : E), a^4 - 10*a^2 + 1 = 0 →
      IsGalois ℚ ℚ⟮a⟯) ∧
    ∀ (K : Type*) [Field K] [Algebra ℚ K] [IsSplittingField ℚ K Biquadratic.P],
      (∃ a b : K, a^2 = 2 ∧ b^2 = 3 ∧ ∀ t : K,
        Biquadratic.Root t ↔ t = a+b ∨ t = -a-b ∨ t = -a+b ∨ t = a-b) ∧
      (∀ s t : K, Biquadratic.Root s → Biquadratic.Root t →
        ∃! i : Fin 4, (s,t) ∈ Biquadratic.block i) ∧
      ∀ i : Fin 4, (Biquadratic.block (K := K) i).ncard = 4 ∧
        ∀ s t : K, (s,t) ∈ Biquadratic.block i → ∀ u v : K,
          (u,v) ∈ Biquadratic.block i ↔ ∃ σ : K ≃ₐ[ℚ] K, σ s = u ∧ σ t = v :=
  ⟨fun K _ _ _ => orbits K, fun _ _ _ => Radical.fourth, fun _ _ _ => Radical.cube,
    fun _ _ _ _ => Cyclic.quadratic, fun _ _ _ _ => Cyclic.cubic,
    fun _ _ _ => Biquadratic.galois,
    fun K _ _ _ => ⟨Biquadratic.signs (K := K), Biquadratic.orbits (K := K)⟩⟩

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Pairs
