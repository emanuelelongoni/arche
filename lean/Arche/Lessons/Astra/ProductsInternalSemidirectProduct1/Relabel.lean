import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Relabel

variable {N H P K : Type*} [Group N] [Group H] [Group P] [Group K]

/-- Carry the action through the inverse labels, then compare the twisted products. -/
theorem certificate (φ : H →* MulAut N) (α : N ≃* P) (β : H ≃* K) :
    ∃ ψ : K →* MulAut P,
      (∀ h y, ψ (β h) y = α (φ h (α.symm y))) ∧
      ∃ θ : N ⋊[φ] H ≃* P ⋊[ψ] K, ∀ n h, θ ⟨n,h⟩ = ⟨α n, β h⟩ := by
  let ψ : K →* MulAut P :=
    { toFun := fun k => (α.symm.trans (φ (β.symm k))).trans α
      map_one' := by ext y; simp
      map_mul' := by intro k l; ext y; simp }
  have action (h : H) (y : P) : ψ (β h) y = α (φ h (α.symm y)) := by
    change α (φ (β.symm (β h)) (α.symm y)) = _
    rw [β.symm_apply_apply]
  refine ⟨ψ, action, {
    toFun := fun x => ⟨α x.left, β x.right⟩
    invFun := fun y => ⟨α.symm y.left, β.symm y.right⟩
    left_inv := by intro x; ext <;> simp
    right_inv := by intro y; ext <;> simp
    map_mul' := by intro x y; ext <;> simp [action] }, fun _ _ => rfl⟩

end Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Relabel
