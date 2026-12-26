import Mathlib

namespace Arche.Lessons.Astra.ClaimsReadingAProof1.ListProofs

lemma product_positive (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (pr p (by simp)).pos (ih fun q hq => pr q (by simp [hq]))

theorem missing_prime (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) :
    1 < l.prod + 1 ∧
    (∀ p ∈ l, (l.prod + 1) % p = 1) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ l.prod + 1 → q ∉ l) ∧
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ l.prod + 1 ∧ q ∉ l := by
  have large := Nat.succ_lt_succ (product_positive l pr)
  have rem (p) (hp : p ∈ l) : (l.prod + 1) % p = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (List.dvd_prod hp), zero_add,
      Nat.mod_eq_of_lt (pr p hp).one_lt, Nat.mod_eq_of_lt (pr p hp).one_lt]
  have miss (q) (hd : q ∣ l.prod + 1) : q ∉ l := by
    intro hq
    exact zero_ne_one ((Nat.mod_eq_zero_of_dvd hd).symm.trans (rem q hq))
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd large.ne'
  exact ⟨large, rem, fun q _ => miss q, q, hq, hd, miss q hd⟩

/-- Distinctness can be dropped, since any occurrence suffices for divisibility. -/
theorem minus_one :
    (∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → (∃ p ∈ l, 2 < p) →
      1 < l.prod - 1 ∧ (∀ p ∈ l, ¬ p ∣ l.prod - 1) ∧
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ l.prod - 1 ∧ q ∉ l) ∧
    ([2].prod - 1 = (1 : ℕ) ∧ ∀ p : ℕ, Nat.Prime p → ¬ p ∣ [2].prod - 1) := by
  constructor
  · rintro l pr ⟨p,hp,hbig⟩
    have pos := product_positive l pr
    have le := Nat.le_of_dvd pos (List.dvd_prod hp)
    have large : 1 < l.prod - 1 := by omega
    have miss (r) (hr : r ∈ l) (hd : r ∣ l.prod - 1) : False := by
      have h := Nat.dvd_sub (List.dvd_prod hr) hd
      rw [show l.prod - (l.prod-1) = 1 by omega] at h
      exact (pr r hr).one_lt.not_ge (Nat.le_of_dvd one_pos h)
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd large.ne'
    exact ⟨large,miss,q,hq,hd,fun h => miss q h hd⟩
  · exact ⟨rfl,fun _ hp hd => hp.one_lt.not_ge (Nat.le_of_dvd one_pos hd)⟩

end Arche.Lessons.Astra.ClaimsReadingAProof1.ListProofs
