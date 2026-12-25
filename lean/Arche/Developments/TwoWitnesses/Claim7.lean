import Arche.Lessons.Next.N1Factoring.OddSquares

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
problem "Which primes divide `n ^ 4 + 1`?".
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- An odd prime `p` with an element `x` of `ZMod p` that satisfies `x ^ 4 = -1` leaves the remainder
`1` on division by `8`, because `x` has order `8`. -/
theorem mod_eight {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) {x : ZMod p} (hx : x ^ 4 = -1) :
    p % 8 = 1 := by
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le h2.symm⟩
  have x0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have ho : orderOf x = 2 ^ (2 + 1) := by
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [show 2 ^ 2 = 4 by norm_num, hx]
      exact ZMod.neg_one_ne_one
    · rw [show 2 ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, hx]
      norm_num
  have hd : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one x0)
  rw [ho] at hd
  have := hp.out.two_le
  omega

/-- The claim `m7`. The last part also says that these are the values of `n ^ 4 + 1` for
`n = 1, …, 6`, and that the odd primes among their divisors leave the remainder `1`. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → p ≠ 2 → (∃ n : ℤ, (p : ℤ) ∣ n ^ 4 + 1) → p % 8 = 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 ≠ 1 →
      ∃ g k : (ZMod p)[X], Irreducible g ∧ Irreducible k ∧ g.natDegree = 2 ∧ k.natDegree = 2 ∧
        (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p)) = g * k) ∧
    (82 = 2 * 41 ∧ 626 = 2 * 313 ∧ Nat.Prime 17 ∧ Nat.Prime 257 ∧ Nat.Prime 1297 ∧
      Nat.Prime 41 ∧ Nat.Prime 313) ∧
    ([1, 2, 3, 4, 5, 6].map (fun n => n ^ 4 + 1) = [2, 17, 82, 257, 626, 1297] ∧
      ∀ p ∈ [17, 41, 257, 313, 1297], p % 8 = 1) := by
  refine ⟨?_, ?_, by norm_num, by decide⟩
  · rintro p hp h2 ⟨n, hn⟩
    have : Fact p.Prime := ⟨hp⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hn
    push_cast at h
    exact mod_eight h2 (x := (n : ZMod p)) (by linear_combination h)
  · intro p hp h2 h8
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, k, hg, hk, e⟩ := (OddSquares.everywhere_split.2 p hp).2.1
    -- a root of a factor would be a root of `X ^ 4 + 1`
    have irr {t : (ZMod p)[X]} (ht : t.natDegree = 2)
        (hd : t ∣ (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) : Irreducible t := by
      refine irreducible_of_degree_le_three_of_not_isRoot (by rw [ht]; decide) fun x hx => h8 ?_
      have h := hx.dvd hd
      simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
        eval_add, eval_pow, eval_X, eval_one] at h
      exact mod_eight h2 (x := x) (by linear_combination h)
    exact ⟨g, k, irr hg ⟨k, e⟩, irr hk ⟨g, by rw [e, mul_comm]⟩, hg, hk, e⟩

end Arche.Developments.TwoWitnesses.Claim7
