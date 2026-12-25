import Mathlib.RingTheory.TensorProduct.Maps

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
section "Numbers that have not met".

A homomorphism of rings that fixes `K` is an element of `E ⊗[K] L →ₐ[K] Ω`, and an embedding of `E`
over `K` is an element of `E →ₐ[K] Ω`: a homomorphism between fields is injective.
-/

open TensorProduct

/-- The claim `m2`. -/
theorem certificate (K E L Ω : Type*) [Field K] [Field E] [Field L] [Field Ω]
    [Algebra K E] [Algebra K L] [Algebra K Ω] :
    -- `φ` gives the two embeddings `x ↦ φ(x ⊗ 1)` and `y ↦ φ(1 ⊗ y)`
    (∀ φ : E ⊗[K] L →ₐ[K] Ω, ∃! p : (E →ₐ[K] Ω) × (L →ₐ[K] Ω),
      (∀ x, p.1 x = φ (x ⊗ₜ 1)) ∧ ∀ y, p.2 y = φ (1 ⊗ₜ y)) ∧
    -- each pair comes from exactly one `φ`
    (∀ (α : E →ₐ[K] Ω) (β : L →ₐ[K] Ω), ∃! φ : E ⊗[K] L →ₐ[K] Ω,
      (∀ x, α x = φ (x ⊗ₜ 1)) ∧ ∀ y, β y = φ (1 ⊗ₜ y)) ∧
    -- and this is the one with `φ(x ⊗ y) = α(x) β(y)`
    (∀ (α : E →ₐ[K] Ω) (β : L →ₐ[K] Ω) (φ : E ⊗[K] L →ₐ[K] Ω),
      ((∀ x, α x = φ (x ⊗ₜ 1)) ∧ ∀ y, β y = φ (1 ⊗ₜ y)) ↔ ∀ x y, φ (x ⊗ₜ y) = α x * β y) ∧
    -- embeddings are injective
    (∀ α : E →ₐ[K] Ω, Function.Injective α) ∧ ∀ β : L →ₐ[K] Ω, Function.Injective β := by
  have form (α : E →ₐ[K] Ω) (β : L →ₐ[K] Ω) (φ : E ⊗[K] L →ₐ[K] Ω) :
      ((∀ x, α x = φ (x ⊗ₜ 1)) ∧ ∀ y, β y = φ (1 ⊗ₜ y)) ↔ ∀ x y, φ (x ⊗ₜ y) = α x * β y := by
    constructor
    · rintro ⟨h1, h2⟩ x y
      rw [h1, h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    · intro h
      exact ⟨fun x => by rw [h, map_one, mul_one], fun y => by rw [h, map_one, one_mul]⟩
  refine ⟨fun φ => ?_, fun α β => ?_, form, fun α => α.toRingHom.injective,
    fun β => β.toRingHom.injective⟩
  · exact ⟨(φ.comp Algebra.TensorProduct.includeLeft, φ.comp Algebra.TensorProduct.includeRight),
      ⟨fun _ => rfl, fun _ => rfl⟩, fun p hp =>
        Prod.ext (AlgHom.ext hp.1) (AlgHom.ext hp.2)⟩
  · simp only [form]
    refine ⟨Algebra.TensorProduct.lift α β fun _ _ => Commute.all _ _, fun x y => ?_,
      fun ψ hψ => Algebra.TensorProduct.ext' fun x y => ?_⟩
    · exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
    · rw [hψ, Algebra.TensorProduct.lift_tmul]

end Arche.Developments.OneCoordinateEach.Claim2
