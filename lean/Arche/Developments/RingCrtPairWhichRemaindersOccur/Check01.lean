import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check01

/-- `(r, s)` is the pair of remainders of an integer exactly when `r + s` is even. -/
theorem occurs_iff (r : Fin 6) (s : Fin 10) :
    (∃ x : ℤ, x % 6 = r.val ∧ x % 10 = s.val) ↔ (r.val + s.val) % 2 = 0 := by
  have hr := r.isLt
  have hs := s.isLt
  constructor
  · rintro ⟨x, h6, h10⟩
    omega
  · intro h
    exact ⟨6 * (s.val : ℤ) - 5 * (r.val : ℤ), by omega, by omega⟩

/-- There are `60` pairs `(r, s)`, and exactly `30` of them are the remainders of an integer. -/
theorem certificate :
    Nat.card (Fin 6 × Fin 10) = 60 ∧
    {p : Fin 6 × Fin 10 | ∃ x : ℤ, x % 6 = p.1.val ∧ x % 10 = p.2.val}.ncard = 30 := by
  refine ⟨by simp, ?_⟩
  have h : {p : Fin 6 × Fin 10 | ∃ x : ℤ, x % 6 = p.1.val ∧ x % 10 = p.2.val} =
      ↑(Finset.univ.filter fun p : Fin 6 × Fin 10 => (p.1.val + p.2.val) % 2 = 0) := by
    ext p
    simp [occurs_iff]
  rw [h, Set.ncard_coe_finset]
  decide

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check01
