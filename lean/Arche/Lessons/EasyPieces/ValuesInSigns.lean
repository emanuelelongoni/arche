import Mathlib

/-! Certificate of `x.grp.permutations.sign.04.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
namespace Arche.Lessons.EasyPieces.ValuesInSigns

theorem main (n : ℕ) (ε : Equiv.Perm (Fin n) → ℤˣ)
    (hε : ∀ σ τ : Equiv.Perm (Fin n), ε (σ * τ) = ε σ * ε τ) :
    (∀ u v : ℤˣ, u * v = v * u) ∧
    (∀ u : ℤˣ, u * u = 1) ∧
    (∀ u : ℤˣ, u = 1 ∨ u = -1) ∧
    (ε 1 = 1) ∧
    (∀ σ : Equiv.Perm (Fin n), ε σ⁻¹ = ε σ) ∧
    (∀ σ τ : Equiv.Perm (Fin n), ε (τ * σ * τ⁻¹) = ε σ) ∧
    (∀ σ τ : Equiv.Perm (Fin n), ε (σ * τ) = ε (τ * σ)) := by
  have ha : ε 1 = 1 := by
    have h := hε 1 1
    simp only [one_mul] at h
    rw [h, Int.units_mul_self]
  have hb : ∀ σ : Equiv.Perm (Fin n), ε σ⁻¹ = ε σ := by
    intro σ
    have hmul : ε σ * ε σ⁻¹ = 1 := by
      rw [← hε σ σ⁻¹, mul_inv_cancel, ha]
    calc
      ε σ⁻¹ = (ε σ)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
      _ = ε σ := Int.units_inv_eq_self (ε σ)
  have hc : ∀ σ τ : Equiv.Perm (Fin n), ε (τ * σ * τ⁻¹) = ε σ := by
    intro σ τ
    calc
      ε (τ * σ * τ⁻¹) = ε (τ * σ) * ε τ⁻¹ := by rw [hε]
      _ = (ε τ * ε σ) * ε τ⁻¹ := by rw [hε]
      _ = (ε τ * ε σ) * ε τ := by rw [hb τ]
      _ = ε τ * (ε σ * ε τ) := by rw [mul_assoc]
      _ = ε τ * (ε τ * ε σ) := by rw [mul_comm (ε σ) (ε τ)]
      _ = (ε τ * ε τ) * ε σ := by rw [← mul_assoc]
      _ = 1 * ε σ := by rw [Int.units_mul_self]
      _ = ε σ := by rw [one_mul]
  have hd : ∀ σ τ : Equiv.Perm (Fin n), ε (σ * τ) = ε (τ * σ) := by
    intro σ τ
    rw [hε, hε, mul_comm (ε σ) (ε τ)]
  exact ⟨fun u v => mul_comm u v, fun u => Int.units_mul_self u,
    fun u => Int.units_eq_one_or u, ha, hb, hc, hd⟩

end Arche.Lessons.EasyPieces.ValuesInSigns