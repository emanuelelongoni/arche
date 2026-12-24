import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check04

lemma squeeze {m n t : ℕ} (a : m ∣ (n - 1).factorial) (b : m ∣ t)
    (least : ∀ q : ℕ, q.Prime → q ∣ t → n ≤ q) : m = 1 := by
  by_contra ne
  have prime := Nat.minFac_prime ne
  have d := Nat.minFac_dvd m
  have small := prime.dvd_factorial.mp (d.trans a)
  have large := least _ prime (d.trans b)
  have := prime.pos
  omega

theorem certificate :
    (∀ p m q : ℕ, p.Prime → m ∣ (p - 1).factorial → q.Prime → q ∣ m →
      q < p ∧ ¬ q > p ∧ q ≠ p) ∧
    (∀ N m q : ℕ, 1 < N → m ∣ N → q.Prime → q ∣ m → N.minFac ≤ q) ∧
    (Nat.minFac 15 = 3 ∧ 5 ∣ (15 : ℕ) ∧ Nat.Prime 5 ∧ 5 ∣ (5 : ℕ) ∧
      ¬ (5 : ℕ) < 3 ∧ (5 : ℕ) ≠ 3) ∧
    (∀ N m : ℕ, 1 < N → m ∣ (N.minFac - 1).factorial → m ∣ N → m = 1) := by
  refine ⟨?_, fun _ _ _ _ d q e => Nat.minFac_le_of_dvd q.two_le (e.trans d),
    by norm_num, fun _ _ _ a b => squeeze a b (fun _ q d => Nat.minFac_le_of_dvd q.two_le d)⟩
  intro p m q hp a hq d
  have := hq.dvd_factorial.mp (d.trans a)
  have := hp.pos
  omega

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check04
