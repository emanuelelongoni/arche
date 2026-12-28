import Arche.Lessons.CertFour.PermSign.SignCycles

set_option autoImplicit false

/-! `grp.permutations.sign`, proof C: every transposition is a product of an odd number of adjacent
ones, and each adjacent one changes the number of inversions by one. -/

namespace Arche.Lessons.CertFour.PermSign.SignInversions

open Equiv Equiv.Perm Shared ParityReduces
open SignCycles (parity_of_pow)

variable {n : ℕ}

/-- `ε(π) = (-1)^inv(π)`. -/
def ε (π : Perm (Fin n)) : ℤˣ := (-1) ^ inv π

/-- Step 1: an adjacent transposition flips `ε`. -/
lemma adjacent_flips (π : Perm (Fin n)) {t : Perm (Fin n)} (h : Adjacent t) :
    ε (π * t) = - ε π := by
  rcases inv_step π h with e | e
  · rw [ε, ε, e, pow_succ]; simp
  · rw [ε, ε, ← e, pow_succ]; simp

/-- Step 2: `(a b) = s_a s_{a+1} ⋯ s_{b-1} ⋯ s_{a+1} s_a`, a product of `2(b-a)-1` adjacent
transpositions. -/
lemma adjacent_word (d : ℕ) : ∀ a b : Fin n, b.val = a.val + d + 1 →
    ∃ l : List (Perm (Fin n)), (∀ t ∈ l, Adjacent t) ∧ l.prod = swap a b ∧
      l.length = 2 * (b.val - a.val) - 1 := by
  induction d with
  | zero =>
    intro a b e
    exact ⟨[swap a b], by simpa using ⟨a, b, e, rfl⟩, by simp, by simp; omega⟩
  | succ d ih =>
    intro a b e
    let c : Fin n := ⟨a.val + 1, by omega⟩
    have ac : a ≠ c := fun h => by have := congrArg Fin.val h; simp [c] at this
    have bc : b ≠ c := fun h => by have := congrArg Fin.val h; simp [c] at this; omega
    have ba : b ≠ a := fun h => by rw [h] at e; omega
    obtain ⟨l, h, p, k⟩ := ih c b (by simp only [c]; omega)
    have adj : Adjacent (swap a c) := ⟨a, c, rfl, rfl⟩
    refine ⟨swap a c :: (l ++ [swap a c]), ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | ht | rfl
      exacts [adj, h t ht, adj]
    · rw [List.prod_cons, List.prod_append, List.prod_singleton, p]
      have := swap_apply_apply (swap a c) c b
      rw [swap_apply_right, swap_apply_of_ne_of_ne ba bc, swap_inv] at this
      rw [this, mul_assoc]
    · simp only [List.length_cons, List.length_append, List.length_nil, k, c]
      omega

lemma word_flips (π : Perm (Fin n)) {l : List (Perm (Fin n))} (h : ∀ t ∈ l, Adjacent t) :
    ε (π * l.prod) = (-1) ^ l.length * ε π := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l t ih =>
    rw [List.prod_append, List.prod_singleton, ← mul_assoc, adjacent_flips _ (h t (by simp)),
      ih fun s hs => h s (by simp [hs]), List.length_append, List.length_singleton, pow_succ]
    simp

lemma swap_flips (π : Perm (Fin n)) {t : Perm (Fin n)} (h : t.IsSwap) : ε (π * t) = - ε π := by
  obtain ⟨a, b, ne, rfl⟩ := h
  wlog lt : a < b generalizing a b
  · rw [swap_comm]
    exact this b a ne.symm (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  rw [Fin.lt_def] at lt
  obtain ⟨l, h, p, k⟩ := adjacent_word (b.val - a.val - 1) a b (by omega)
  have odd : Odd l.length := by rw [k, Nat.odd_iff]; omega
  rw [← p, word_flips π h, odd.neg_one_pow, neg_one_mul]

/-- Step 3: `(-1)^m = (-1)^inv(σ)` for every product `σ` of `m` transpositions. -/
theorem display {l : List (Perm (Fin n))} (h : Transpositions l) :
    (-1 : ℤˣ) ^ l.length = (-1) ^ inv l.prod := by
  change _ = ε l.prod
  induction l using List.reverseRecOn with
  | nil => rw [List.prod_nil, ε, inv_one, List.length_nil]
  | append_singleton l t ih =>
    rw [List.prod_append, List.prod_singleton, swap_flips _ (h t (by simp)),
      ← ih fun s hs => h s (by simp [hs]), List.length_append, List.length_singleton, pow_succ]
    simp

theorem part_two : PartTwo (Fin n) := fun l l' h h' e =>
  parity_of_pow (by rw [display h, display h', e])

/-- The formula shown at the end of the proof. -/
theorem sgn_eq (σ : Perm (Fin n)) : sgn σ = (-1) ^ inv σ := by
  obtain ⟨l, h, rfl⟩ := exists_factorisation σ
  rw [sgn_prod part_two h, display h]

/-- Source: grp.permutations.sign.proof-count-inversions. The parity theorem. -/
theorem parityByInversions (n : ℕ) : Parity (Fin n) := parity_of_two part_two

end Arche.Lessons.CertFour.PermSign.SignInversions
