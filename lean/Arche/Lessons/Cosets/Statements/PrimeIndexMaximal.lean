import Mathlib

namespace Arche.Lessons.Cosets.Statements.PrimeIndexMaximal

variable {G : Type*} [Group G]

/-- Source: grp.cosets.prime-index-maximal. Prime index implies maximality, and a
group of prime order has only the trivial and full subgroups. -/
theorem primeIndexMaximal (p : ℕ) (prime : p.Prime) :
    (∀ H : Subgroup G, H.index = p → H ≠ ⊤ ∧
      ∀ M : Subgroup G, ¬ (H < M ∧ M < ⊤)) ∧
    (Nat.card G = p → ∀ M : Subgroup G, M = ⊥ ∨ M = ⊤) := by
  have above (H M : Subgroup G) (hle : H ≤ M) (idx : H.index = p) :
      M = H ∨ M = ⊤ := by
    have divides : M.index ∣ p := idx ▸ Subgroup.index_dvd_of_le hle
    rcases (Nat.dvd_prime prime).mp divides with one | full
    · exact Or.inr (Subgroup.index_eq_one.mp one)
    · have eq := Subgroup.relIndex_mul_index hle
      rw [idx, full] at eq
      have one : H.relIndex M = 1 :=
        Nat.eq_of_mul_eq_mul_right prime.pos (eq.trans (one_mul p).symm)
      exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp one) hle)
  refine ⟨fun H idx => ⟨?_, ?_⟩, fun order M => ?_⟩
  · intro eq
    exact prime.ne_one (idx.symm.trans (Subgroup.index_eq_one.mpr eq))
  · rintro M ⟨lt, proper⟩
    exact (above H M lt.le idx).elim (fun eq => lt.ne eq.symm) proper.ne
  · exact above ⊥ M bot_le (Subgroup.index_bot.trans order)

end Arche.Lessons.Cosets.Statements.PrimeIndexMaximal
