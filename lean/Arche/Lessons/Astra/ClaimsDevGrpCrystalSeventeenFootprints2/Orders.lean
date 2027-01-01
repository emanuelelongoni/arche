import Arche.Lessons.Crystals.FewSymmetries

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Orders

open Arche.Lessons.Crystals
open Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Reflections.Crystal (allowed)

def hasCentre (Γ : Subgroup Motion) (n : ℕ) : Prop :=
  ∃ γ ∈ Γ, (∃ z, γ z = z) ∧ lin γ = rotation (ζ n)

def onlyRotations (Γ : Subgroup Motion) : Prop := ∀ A ∈ pointGroup Γ, dt A = 1

/-- Among the proper plane groups, p6 is characterised by a rotation point group of order six. -/
theorem twoOrdersTogether (Γ : Subgroup Motion) (crystal : IsCrystallographic Γ)
    (rotations : onlyRotations Γ) (third : hasCentre Γ 3) (half : hasCentre Γ 2) :
    Nat.card (pointGroup Γ) = 6 ∧
    (∃ Δ : Subgroup Motion, IsCrystallographic Δ ∧ onlyRotations Δ ∧
      Nat.card (pointGroup Δ) = 6 ∧ Nonempty (Γ ≃* Δ)) ∧
    (∀ Δ : Subgroup Motion, IsCrystallographic Δ → onlyRotations Δ →
      (Nonempty (Γ ≃* Δ) ↔ Nat.card (pointGroup Δ) = 6)) := by
  have membership {n : ℕ} (h : hasCentre Γ n) : rotation (ζ n) ∈ pointGroup Γ := by
    obtain ⟨γ, hg, _, eq⟩ := h
    exact ⟨γ, hg, eq⟩
  have thirds := (pointGroup Γ).orderOf_dvd_natCard (membership third)
  have halves := (pointGroup Γ).orderOf_dvd_natCard (membership half)
  rw [ζ_order (by decide : 3 ≠ 0)] at thirds
  rw [ζ_order (by decide : 2 ≠ 0)] at halves
  obtain ⟨_, permitted, _⟩ := fewSymmetries.1.1 Γ crystal rotations
  have order : Nat.card (pointGroup Γ) = 6 := by
    unfold allowed at permitted
    omega
  have classification (Δ : Subgroup Motion) (hΔ : IsCrystallographic Δ) (rΔ : onlyRotations Δ) :
      Nonempty (Γ ≃* Δ) ↔ Nat.card (pointGroup Δ) = 6 := by
    rw [fewSymmetries.1.2.2 Γ Δ crystal hΔ rotations rΔ, order, eq_comm]
  obtain ⟨Δ, hΔ, rΔ, nΔ⟩ := fewSymmetries.1.2.1 6 (by simp [allowed])
  exact ⟨order, ⟨Δ, hΔ, rΔ, nΔ, (classification Δ hΔ rΔ).2 nΔ⟩, classification⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Orders
