import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus2.Tilings

def black : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,2),(2,0)]
def white : Fin 4 → Fin 3 × Fin 3 := ![(0,1),(1,2),(2,1),(1,0)]

theorem board : Function.Injective black ∧ Function.Injective white ∧
    (∀ i j, black i ≠ white j) ∧
    (∀ x : Fin 3 × Fin 3, x ≠ (1,1) ↔ (∃ i, black i = x) ∨ ∃ j, white j = x) := by
  unfold Function.Injective
  decide +kernel

def Adj (x y : Fin 3 × Fin 3) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

instance (x y : Fin 3 × Fin 3) : Decidable (Adj x y) := by unfold Adj; infer_instance

/-- Each permutation covers every black and every white square once. -/
def Matching (σ : Equiv.Perm (Fin 4)) : Prop := ∀ j, Adj (black j) (white (σ j))

instance (σ : Equiv.Perm (Fin 4)) : Decidable (Matching σ) := by unfold Matching; infer_instance

set_option maxHeartbeats 800000 in
theorem two : Fintype.card {σ : Equiv.Perm (Fin 4) // Matching σ} = 2 := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus2.Tilings
