import Mathlib
import Arche.Lessons.NoncommutativeRings.CentralTensor
namespace Arche.Lessons.NoncommutativeRings.SkolemNoether

open TensorProduct
noncomputable section

variable {K A B C : Type*} [Field K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C] [FiniteDimensional K A]

lemma decompose [IsSimpleRing C] [IsArtinianRing C] (S : Ideal C) [IsSimpleModule C S]
    (ρ : C →ₐ[K] Module.End K A) :
    ∃ n : ℕ, ∃ e : A ≃ₗ[K] (Fin n → S), ∀ c x, e (ρ c x) = c • e x := by
  let _ : Module C A := Module.compHom A ρ.toRingHom
  have : IsScalarTower K C A := by
    constructor
    intro k c x
    change ρ (k • c) x = k • ρ c x
    rw [map_smul]; rfl
  have := Module.Finite.of_restrictScalars_finite K C A
  obtain ⟨n,⟨e⟩⟩ := ((IsSimpleRing.isIsotypic C C).isIsotypicOfType A S).linearEquiv_fun
  exact ⟨n,e.restrictScalars K,fun c x => e.map_smul c x⟩

lemma sameDimension [IsSimpleRing C] [FiniteDimensional K C]
    (ρ σ : C →ₐ[K] Module.End K A) :
    ∃ e : A ≃ₗ[K] A, ∀ c x, e (ρ c x) = σ c (e x) := by
  have := IsArtinianRing.of_finite K C
  obtain ⟨_,_,S,hS,_⟩ := (IsSimpleRing.isIsotypic C C).linearEquiv_fun
  obtain ⟨n,e,he⟩ := decompose S ρ
  obtain ⟨m,d,hd⟩ := decompose S σ
  have h := e.finrank_eq.symm.trans d.finrank_eq
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := IsSimpleModule.nontrivial C S
  have hnm : n = m := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := S)) h
  subst m
  refine ⟨e.trans d.symm,fun c x => d.injective ?_⟩
  simp [hd,he]

variable [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B]
def act (f : B →ₐ[K] A) : A ⊗[K] Bᵐᵒᵖ →ₐ[K] Module.End K A :=
  (AlgHom.mulLeftRight K A).comp (Algebra.TensorProduct.map (AlgHom.id K A) (AlgHom.op f))

lemma intertwine (f g : B →ₐ[K] A) :
    ∃ e : A ≃ₗ[K] A, ∀ a x b, e (a*x*f b) = a*e x*g b := by
  have := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  have : IsSimpleRing (A ⊗[K] Bᵐᵒᵖ) := CentralTensor.simple
  obtain ⟨e,he⟩ := sameDimension (act f) (act g)
  refine ⟨e,fun a x b => ?_⟩
  specialize he (a ⊗ₜ[K] MulOpposite.op b) x
  simp only [act,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply] at he
  exact he

/-- ring.noncomm.skolem-noether.proof -/
theorem conjugate (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b, g b = ↑u * f b * ↑u⁻¹ := by
  obtain ⟨e,he⟩ := intertwine f g
  let w := e 1
  have hw (a : A) : e a = a*w := by simpa [w] using he a 1 1
  obtain ⟨a,ha⟩ := e.surjective 1
  rw [hw] at ha
  have hwa : w*a = 1 := by
    apply e.injective
    rw [hw,hw,mul_assoc,ha,mul_one,one_mul]
  let u : Aˣ := ⟨a,w,ha,hwa⟩
  refine ⟨u,fun b => ?_⟩
  have hb : f b * w = w * g b := by
    rw [← hw]
    simpa [w] using he 1 1 b
  change g b = a * f b * w
  rw [mul_assoc,hb,← mul_assoc,ha,one_mul]

/-- ring.noncomm.skolem-noether.proof, automorphisms. -/
theorem inner (g : A ≃ₐ[K] A) : ∃ u : Aˣ, ∀ b, g b = ↑u * b * ↑u⁻¹ :=
  conjugate (AlgHom.id K A) g.toAlgHom
end
end Arche.Lessons.NoncommutativeRings.SkolemNoether
