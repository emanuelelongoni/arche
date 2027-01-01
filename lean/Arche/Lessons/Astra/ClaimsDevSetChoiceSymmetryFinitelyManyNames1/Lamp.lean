import Arche.Lessons.Next.N8Choice.Switches

open Arche.Lessons.Next.N8Choice.Switches

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Lamp

noncomputable section

open Classical

def infiniteLamp (r : Quotient (close ℕ) → (ℕ → Bool)) (x : ℕ → Bool) : Bool :=
  decide (Odd (diff x (r (Quotient.mk (close ℕ) x))).ncard)

theorem lamp :
    (∃ r : Quotient (close ℕ) → (ℕ → Bool), ∀ k, Quotient.mk (close ℕ) (r k) = k) ∧
    (∀ r : Quotient (close ℕ) → (ℕ → Bool),
      (∀ k, Quotient.mk (close ℕ) (r k) = k) → Perfect (infiniteLamp r)) ∧
    (∀ n : ℕ, Perfect (oddLamp n)) := by
  refine ⟨⟨Quotient.out, Quotient.out_eq⟩, ?_, ?_⟩
  · intro r hr x i
    have q : Quotient.mk (close ℕ) (move i x) = Quotient.mk (close ℕ) x :=
      Quotient.sound (close_move i x)
    have hfin : (diff x (r (Quotient.mk (close ℕ) x))).Finite :=
      Quotient.exact (hr (Quotient.mk (close ℕ) x)).symm
    have parity := parity_move (r (Quotient.mk (close ℕ) x)) x i hfin
    simp only [infiniteLamp, q, ← Nat.not_even_iff_odd, parity, not_not, decide_not, Bool.not_not]
  · intro n x i
    rw [odd_eq, perfect_even n x i, odd_eq, Bool.not_not]

end

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Lamp
