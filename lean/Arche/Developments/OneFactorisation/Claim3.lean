import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.division.exponents.one-factorisation`, stated in the
section "Second reason: subtract".

The primes `p_1, p_2, ..., p_k` are the list `p :: ps`, and `q_1, ..., q_l` the list `q :: qs`.
-/

/-- The claim `m3`. -/
theorem certificate :
    -- there is no list of primes p_2, ..., p_k with 5 p_2 ... p_k = 11 * 13 * 17
    (¬ ∃ ps : List ℕ, (∀ p ∈ ps, p.Prime) ∧ 5 * ps.prod = 11 * 13 * 17) ∧
    -- if an integer P satisfies 5P = 11 * 13 * 17, then 2 * 3 * 13 * 17 = 5 (P - 13 * 17)
    (∀ P : ℤ, 5 * P = 11 * 13 * 17 → 2 * 3 * 13 * 17 = 5 * (P - 13 * 17)) ∧
    -- no integer satisfies the condition; the same step is right for rational P, where one does
    (∀ P : ℚ, 5 * P = 11 * 13 * 17 → 2 * 3 * 13 * 17 = 5 * (P - 13 * 17)) ∧
    -- for primes with p_1 ... p_k = q_1 ... q_l = n and p_1 < q_1, the number
    -- m = (q_1 - p_1) q_2 ... q_l satisfies 1 <= m < n, m = n - p_1 q_2 ... q_l, and p_1 divides m
    (∀ (p q : ℕ) (ps qs : List ℕ) (n : ℕ), (∀ x ∈ p :: ps, x.Prime) → (∀ x ∈ q :: qs, x.Prime) →
      (p :: ps).prod = n → (q :: qs).prod = n → p < q →
      ∀ m : ℤ, m = ((q : ℤ) - p) * qs.prod →
        1 ≤ m ∧ m < n ∧ m = n - p * qs.prod ∧ (p : ℤ) ∣ m) := by
  refine ⟨?_, fun P h => by linarith, fun P h => by linarith, ?_⟩
  · rintro ⟨ps, -, h⟩
    omega
  · rintro p q ps qs n hp hq hpn hqn hlt m rfl
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (hp p (by simp)).pos
    have hQ : (0 : ℤ) < qs.prod := by
      exact_mod_cast List.prod_pos fun x hx => (hq x (by simp [hx])).pos
    have hd : (1 : ℤ) ≤ q - p := by omega
    have h1 : (p : ℤ) * ps.prod = n := by exact_mod_cast (List.prod_cons ..).symm.trans hpn
    have h2 : (q : ℤ) * qs.prod = n := by exact_mod_cast (List.prod_cons ..).symm.trans hqn
    refine ⟨by nlinarith, by nlinarith, by rw [← h2]; ring, ps.prod - qs.prod, ?_⟩
    rw [mul_sub, h1, ← h2]
    ring

end Arche.Developments.OneFactorisation.Claim3
