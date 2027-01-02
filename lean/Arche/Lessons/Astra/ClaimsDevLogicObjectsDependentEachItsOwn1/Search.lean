import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsDependentEachItsOwn1.Search

open Nat

def divisor (n : ℕ) := minFac (n.factorial + 1)

private theorem bound (n : ℕ) : n < divisor n ∧ Nat.Prime (divisor n) := by
  have hp : Nat.Prime (divisor n) :=
    minFac_prime (ne_of_gt (succ_lt_succ (factorial_pos n)))
  refine ⟨lt_of_not_ge (fun h => ?_), hp⟩
  have hd : divisor n ∣ n.factorial := dvd_factorial hp.pos h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).2 (minFac_dvd _))

private theorem terminates (n : ℕ) : ∃ i : ℕ, Nat.Prime (n + 1 + i) := by
  obtain ⟨h,hp⟩ := bound n
  exact ⟨divisor n - (n+1), by rw [Nat.add_sub_of_le h]; exact hp⟩

/-- Test consecutive offsets 0, 1, ... from n+1. The termination proof
does not enter the computation. -/
def search (n : ℕ) := n + 1 + Nat.find (terminates n)

theorem certificate :
    (∀ p : ℕ, 1 < p → (Nat.Prime p ↔ ∀ d : ℕ, 2 ≤ d → d*d ≤ p → ¬d ∣ p)) ∧
    ∀ n : ℕ, n < search n ∧ Nat.Prime (search n) ∧
      (∀ p : ℕ, n < p → Nat.Prime p → search n ≤ p) ∧
      1 < divisor n ∧ divisor n ∣ n.factorial + 1 ∧
      (∀ d : ℕ, 1 < d → d ∣ n.factorial + 1 → divisor n ≤ d) ∧
      search n ≤ divisor n := by
  constructor
  · intro p hp
    rw [Nat.prime_def_le_sqrt, and_iff_right (show 2 ≤ p from hp)]
    simp only [Nat.le_sqrt]
  intro n
  have first (p : ℕ) (h : n < p) (hp : Nat.Prime p) : search n ≤ p := by
    have eq : n + 1 + (p - (n+1)) = p := Nat.add_sub_of_le h
    have hi := Nat.find_min' (terminates n) (m := p - (n+1)) (by rw [eq]; exact hp)
    exact (Nat.add_le_add_left hi (n+1)).trans_eq eq
  obtain ⟨h,hp⟩ := bound n
  exact ⟨Nat.lt_add_right _ (Nat.lt_succ_self n), Nat.find_spec (terminates n),
    first, hp.one_lt, minFac_dvd _, fun _ hd => minFac_le_of_dvd hd, first _ h hp⟩

end Arche.Lessons.Astra.ClaimsDevLogicObjectsDependentEachItsOwn1.Search
