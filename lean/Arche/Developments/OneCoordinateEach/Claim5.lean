import Arche.Lessons.First.W7Symmetry.Tensor
import Arche.Lessons.First.W7Symmetry.Torsor

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
section "Pairs of points".

The set `S` of the embeddings of `L` into `Ω` over `K` is `L →ₐ[K] Ω`, the group is `L ≃ₐ[K] L`, and
`x ∘ g` is `x.comp g.toAlgHom`.
-/

open Polynomial TensorProduct
open Arche.Lessons.First.W7Symmetry

/-- The image of one embedding lies in the image of every other: `y l` is a root of the minimal
polynomial of `l`, and all its roots lie in the image of `x`. -/
theorem image_le {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Normal K L] (x y : L →ₐ[K] Ω) : y.fieldRange ≤ x.fieldRange := by
  rintro _ ⟨l, rfl⟩
  have h0 : (minpoly K l).map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  let _ : Algebra L Ω := x.toRingHom.toAlgebra
  have e : x.toRingHom.comp (algebraMap K L) = algebraMap K Ω := RingHom.ext x.commutes
  exact (Normal.splits (F := K) inferInstance l).mem_range_of_isRoot h0 (by
    rw [IsRoot, eval_map, eval₂_map]
    change eval₂ (x.toRingHom.comp (algebraMap K L)) (y l) (minpoly K l) = 0
    rw [e, ← aeval_def]
    exact (aeval_algHom_apply y l _).trans (by rw [minpoly.aeval, map_zero]))

/-- The claim `m5`. -/
theorem certificate (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [FiniteDimensional K L] [IsGalois K L] :
    -- `(x, g) ↦ (x, x ∘ g)` is a bijection from `S × G` to `S × S`
    Function.Bijective (fun p : (L →ₐ[K] Ω) × (L ≃ₐ[K] L) => (p.1, p.1.comp p.2.toAlgHom)) ∧
    -- `Φ` is the map with `Φ(a ⊗ b) = (a g(b))_g`
    (∃! Φ : L ⊗[K] L →ₐ[K] ((L ≃ₐ[K] L) → L), ∀ a b g, Φ (a ⊗ₜ b) g = a * g b) ∧
    -- the pair `(x, x ∘ g)` gives exactly one homomorphism `φ`
    (∀ (x : L →ₐ[K] Ω) (g : L ≃ₐ[K] L), ∃! φ : L ⊗[K] L →ₐ[K] Ω,
      ∀ a b, φ (a ⊗ₜ b) = x a * (x.comp g.toAlgHom) b) ∧
    -- and `φ(z)` is `x` of the coordinate of `Φ(z)` at `g`
    ∀ (Φ : L ⊗[K] L →ₐ[K] ((L ≃ₐ[K] L) → L)), (∀ a b g, Φ (a ⊗ₜ b) g = a * g b) →
      ∀ (x : L →ₐ[K] Ω) (g : L ≃ₐ[K] L) (φ : L ⊗[K] L →ₐ[K] Ω),
        (∀ a b, φ (a ⊗ₜ b) = x a * (x.comp g.toAlgHom) b) → ∀ z, φ z = x (Φ z g) := by
  let at_g (Φ : L ⊗[K] L →ₐ[K] ((L ≃ₐ[K] L) → L)) (x : L →ₐ[K] Ω) (g : L ≃ₐ[K] L) :
      L ⊗[K] L →ₐ[K] Ω := (x.comp (Pi.evalAlgHom K (fun _ : L ≃ₐ[K] L => L) g)).comp Φ
  have value (Φ : L ⊗[K] L →ₐ[K] ((L ≃ₐ[K] L) → L)) (hΦ : ∀ a b g, Φ (a ⊗ₜ b) g = a * g b)
      (x : L →ₐ[K] Ω) (g : L ≃ₐ[K] L) (a b : L) :
      at_g Φ x g (a ⊗ₜ b) = x a * (x.comp g.toAlgHom) b :=
    (congrArg x (hΦ a b g)).trans (map_mul x a (g b))
  have hΦ₀ : ∀ a b g, (Tensor.Φ K L).restrictScalars K (a ⊗ₜ b) g = a * g b := Tensor.Φ_tmul K L
  refine ⟨⟨?_, ?_⟩, ⟨(Tensor.Φ K L).restrictScalars K, hΦ₀, fun Ψ hΨ => ?_⟩, fun x g =>
    ⟨at_g _ x g, value _ hΦ₀ x g, fun ψ hψ => ?_⟩, fun Φ hΦ x g φ hφ z => ?_⟩
  · rintro ⟨x, g⟩ ⟨x', g'⟩ h
    obtain rfl : x = x' := congrArg Prod.fst h
    refine Prod.ext rfl (AlgEquiv.ext fun l => x.toRingHom.injective ?_)
    exact DFunLike.congr_fun (congrArg Prod.snd h) l
  · rintro ⟨x, y⟩
    obtain ⟨g, hg⟩ := Torsor.compare (le_antisymm (image_le x y) (image_le y x))
    exact ⟨(x, g), Prod.ext rfl (AlgHom.ext hg)⟩
  · exact Algebra.TensorProduct.ext' fun a b => funext fun g => (hΨ a b g).trans (hΦ₀ a b g).symm
  · exact Algebra.TensorProduct.ext' fun a b => (hψ a b).trans (value _ hΦ₀ x g a b).symm
  · have h : φ = at_g Φ x g :=
      Algebra.TensorProduct.ext' fun a b => (hφ a b).trans (value Φ hΦ x g a b).symm
    exact DFunLike.congr_fun h z

end Arche.Developments.OneCoordinateEach.Claim5
