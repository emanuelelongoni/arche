import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Lists
noncomputable section

open Function

variable {X : Type*} {n k : ℕ}

def blind (F : (Fin n → X) → Fin k → X) :=
  ∀ (f : X → X) (x : Fin n → X), F (f ∘ x) = f ∘ F x

/-- Only the n distinct labels are needed, with no spare label. -/
theorem one_list (hn : 1 ≤ n) (labels : Fin n ↪ X) (F : (Fin n → X) → Fin k → X) :
    (blind F → ∃! r : Fin k → Fin n, ∀ x : Fin n → X, F x = x ∘ r) ∧
    (∀ r : Fin k → Fin n, blind (fun x : Fin n → X => x ∘ r)) := by
  refine ⟨fun h => ?_, fun _ _ _ => rfl⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p := invFun labels
  have hp : LeftInverse p labels := leftInverse_invFun labels.injective
  refine ⟨p ∘ F labels, fun x => ?_, fun r hr => ?_⟩
  · have e := h (x ∘ p) labels
    rw [show (x ∘ p) ∘ labels = x from funext fun i => congrArg x (hp i)] at e
    exact e
  · rw [hr]
    exact funext fun i => (hp (r i)).symm

theorem undo [Nontrivial X] (r : Fin n → Fin n) :
    Injective (fun x : Fin n → X => x ∘ r) ↔ Bijective r := by
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro i
    by_contra miss
    obtain ⟨a,b,ne⟩ := exists_pair_ne X
    have e : (fun j => if j = i then a else b) = (fun _ : Fin n => b) := by
      apply h
      funext j
      exact ite_eq_right (fun eq => miss ⟨j,eq⟩)
    exact ne (by simpa using congrFun e i)
  · intro hr x y e
    funext i
    obtain ⟨j,rfl⟩ := hr.2 i
    exact congrFun e j


@[instance_reducible] def transport (σ : Equiv.Perm X) (L : LinearOrder X) : LinearOrder X :=
  let _ := L
  LinearOrder.lift' σ.symm σ.symm.injective

theorem not_same [Nontrivial X] :
    ¬ ∃ F : LinearOrder X ≃ Equiv.Perm X,
      ∀ σ L, F (transport σ L) = σ * F L * σ⁻¹ := by
  classical
  rintro ⟨F,h⟩
  obtain ⟨L,hL⟩ := F.surjective 1
  obtain ⟨a,b,ne⟩ := exists_pair_ne X
  have fix : transport (Equiv.swap a b) L = L := by
    apply F.injective
    rw [h,hL,mul_one,mul_inv_cancel]
  have rev := congrArg (fun o : LinearOrder X => o.le a b) fix
  change L.le ((Equiv.swap a b).symm a) ((Equiv.swap a b).symm b) = L.le a b at rev
  simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at rev
  let _ := L
  exact ne (le_antisymm (by rcases le_total a b with h'|h'; exact h'; exact rev ▸ h')
    (by rcases le_total a b with h'|h'; exact rev.symm ▸ h'; exact h'))

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Lists
