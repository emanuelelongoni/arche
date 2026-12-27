import Arche.Lessons.Products.SemidirectIsomorphismCriterion

namespace Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Converse
open Arche.Lessons.Products.SemidirectIsomorphismCriterion
open Arche.Lessons.Products.SemidirectProducts

variable {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N)
local notation "N₁" => (SemidirectProduct.inl : N →* (N ⋊[φ] H))
local notation "N₂" => (SemidirectProduct.inl : N →* (N ⋊[ψ] H))
local notation "H₁" => (SemidirectProduct.inr : H →* (N ⋊[φ] H))
local notation "H₂" => (SemidirectProduct.inr : H →* (N ⋊[ψ] H))

theorem corrected (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H))
    (base : (N₁).range.map θ.toMonoidHom = (N₂).range)
    (g : N ⋊[ψ] H)
    (moves : ((H₁).range.map θ.toMonoidHom).map (MulAut.conj g).toMonoidHom = (H₂).range) :
    ∃ (α : MulAut N) (β : MulAut H), (∀ h n, α (φ h n) = ψ (β h) (α n)) ∧
      ∀ n h, g * θ ⟨n,h⟩ * g⁻¹ = ⟨α n, β h⟩ := by
  let u := θ.trans (MulAut.conj g)
  have preserves (K : Subgroup (N ⋊[φ] H)) :
      K.map u.toMonoidHom = (K.map θ.toMonoidHom).map (MulAut.conj g).toMonoidHom :=
    (Subgroup.map_map K (MulAut.conj g).toMonoidHom θ.toMonoidHom).symm
  have hn : (N₁).range.map u.toMonoidHom = (N₂).range := by
    let : (N₂).range.Normal := semidirectBaseNormal ψ
    rw [preserves, base]
    exact Subgroup.Normal.map_conj_eq (N₂).range g
  have hh : (H₁).range.map u.toMonoidHom = (H₂).range :=
    (preserves _).trans moves
  exact ⟨criterionRecoverBase φ ψ u hn, criterionRecoverComplement φ ψ u hh,
    criterionRecoverCompatibility φ ψ u hn hh, criterionRecoverCoordinates φ ψ u hn hh⟩

open Arche.Lessons.Products.InternalSemidirectProducts

def conjugateComplements : Prop :=
  ∀ K : Subgroup (N ⋊[ψ] H), (N₂).range ⊓ K = ⊥ →
    internalFactorises (N₂).range K →
    ∃ g : N ⋊[ψ] H, K.map (MulAut.conj g).toMonoidHom = (H₂).range

theorem finiteParts [Finite N] [Finite H] (cop : (Nat.card N).Coprime (Nat.card H)) :
    (∀ x : N ⋊[φ] H, x ∈ (N₁).range ↔ x ^ Nat.card N = 1) ∧
    (∀ y : N ⋊[ψ] H, y ∈ (N₂).range ↔ y ^ Nat.card N = 1) ∧
    (∀ θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), (N₁).range.map θ.toMonoidHom = (N₂).range) ∧
    (conjugateComplements ψ →
      (Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) ↔ equivalentActions φ ψ)) ∧
    (∀ p k : ℕ, p.Prime → Nat.card H = p^k → conjugateComplements ψ) := by
  refine ⟨criterionBaseExactlyPowerSolutions φ cop, criterionBaseExactlyPowerSolutions ψ cop,
    criterionCoprimeBasePreserved φ ψ cop, criterionConverseWithConjugateComplements φ ψ cop, ?_⟩
  intro p k hp hH
  let : Fact p.Prime := ⟨hp⟩
  exact criterionPrimePowerComplementsConjugate ψ p k hH cop

theorem certificate : (type_of% (@corrected)) ∧ (type_of% (@finiteParts)) :=
  ⟨@corrected, @finiteParts⟩

end Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Converse
