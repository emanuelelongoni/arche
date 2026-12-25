import Arche.Lessons.CertFour.PermSign.ParityReduces

set_option autoImplicit false

/-! `grp.permutations.sign`, proof B: each transposition changes the number of cycles by one. -/

namespace Arche.Lessons.CertFour.PermSign.SignCycles

open Equiv Equiv.Perm Shared ParityReduces

variable {X : Type*} [DecidableEq X] [Fintype X]

omit [DecidableEq X] in
lemma cycles_le (σ : Perm X) : cycles σ ≤ Fintype.card X := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

/-- One more transposition flips the parity of `n - c`. -/
lemma flip (π : Perm X) {t : Perm X} (h : t.IsSwap) :
    (-1 : ℤˣ) ^ (Fintype.card X - cycles (π * t)) = - (-1) ^ (Fintype.card X - cycles π) := by
  obtain ⟨a, b, ne, rfl⟩ := h
  have h1 := cycles_le π
  have h2 := cycles_le (π * swap a b)
  rcases cycles_mul_swap π ne with e | e
  · rw [show Fintype.card X - cycles π = Fintype.card X - cycles (π * swap a b) + 1 by omega,
      pow_succ]
    simp
  · rw [show Fintype.card X - cycles (π * swap a b) = Fintype.card X - cycles π + 1 by omega,
      pow_succ]
    simp

/-- `(-1)^m = (-1)^(n - c(σ))` for every product `σ` of `m` transpositions. -/
theorem display {l : List (Perm X)} (h : Transpositions l) :
    (-1 : ℤˣ) ^ l.length = (-1) ^ (Fintype.card X - cycles l.prod) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.prod_nil, cycles_one, Nat.sub_self, List.length_nil]
  | append_singleton l t ih =>
    rw [List.prod_append, List.prod_singleton, flip _ (h t (by simp)),
      ← ih fun s hs => h s (by simp [hs]), List.length_append, List.length_singleton, pow_succ]
    simp

lemma parity_of_pow {m k : ℕ} (h : (-1 : ℤˣ) ^ m = (-1) ^ k) : m ≡ k [MOD 2] := by
  rw [Nat.ModEq]
  rcases Nat.even_or_odd m with a | a <;> rcases Nat.even_or_odd k with b | b <;>
    rw [a.neg_one_pow, b.neg_one_pow] at h <;> simp only [Nat.even_iff, Nat.odd_iff] at a b
  · omega
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega

theorem part_two : PartTwo X := fun l l' h h' e =>
  parity_of_pow (by rw [display h, display h', e])

/-- The formula shown at the end of the proof. -/
theorem sgn_eq (σ : Perm X) : sgn σ = (-1) ^ (Fintype.card X - cycles σ) := by
  obtain ⟨l, h, rfl⟩ := exists_factorisation σ
  rw [sgn_prod part_two h, display h]

/-- Source: grp.permutations.sign.proof-count-cycles. The parity theorem. -/
theorem parityByCycles (n : ℕ) : Parity (Fin n) := parity_of_two part_two

end Arche.Lessons.CertFour.PermSign.SignCycles
