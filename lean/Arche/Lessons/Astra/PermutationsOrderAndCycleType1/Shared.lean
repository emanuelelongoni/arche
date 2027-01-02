import Mathlib

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared
open Equiv

abbrev Slot {n : ℕ} (m : Fin n → ℕ) := Σ i : Fin n, Fin (m i) × ZMod (i.val+1)

def rot {n : ℕ} (m : Fin n → ℕ) : Perm (Slot m) where
  toFun x := ⟨x.1,x.2.1,x.2.2+1⟩
  invFun x := ⟨x.1,x.2.1,x.2.2-1⟩
  left_inv x := by simp
  right_inv x := by simp

def HasType {n : ℕ} (m : Fin n → ℕ) (σ : Perm (Fin n)) : Prop :=
  ∃ e : Slot m ≃ Fin n, ∀ x, e (rot m x) = σ (e x)

noncomputable abbrev number {n : ℕ} (m : Fin n → ℕ) := Nat.card {σ : Perm (Fin n) // HasType m σ}

end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared
