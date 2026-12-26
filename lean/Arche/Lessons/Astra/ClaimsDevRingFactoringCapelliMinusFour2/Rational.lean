import Arche.Lessons.Next.N1Factoring.Capelli

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Rational

open Polynomial Arche.Lessons.Next.N1Factoring.Quartic Arche.Lessons.Next.N1Factoring.Capelli

theorem factors :
    ¬ Factors (X^5 - 8 : ℚ[X]) ∧ Factors (X^6 - 8 : ℚ[X]) ∧
    Factors (X^9 + 27 : ℚ[X]) ∧ ¬ Factors (X^4 + 9 : ℚ[X]) ∧ Factors (X^8 + 324 : ℚ[X]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := prime_exponent (K := ℚ) (a := 8) (by decide : Nat.Prime 5) (by
      rintro ⟨b,hb⟩
      exact (by decide : ¬ 5 ∣ 3) (dvd_exponent (b := b) (by norm_num; exact hb)))
    exact fun hf => not_irreducible_of_factors hf h
  · simpa [map_ofNat] using factors_of_power (K := ℚ) (by decide : 1 ≤ 6) Nat.prime_three
      (by decide) (a := 8) (b := 2) (by norm_num)
  · simpa [sub_neg_eq_add, map_ofNat] using factors_of_power (K := ℚ) (by decide : 1 ≤ 9) Nat.prime_three
      (by decide) (a := -27) (b := -3) (by norm_num)
  · have h : ¬ Factors (X ^ 4 + C 9 : ℚ[X]) := by
      rw [factors_iff]
      rintro (⟨s,hs⟩ | ⟨b,hb⟩)
      · nlinarith [sq_nonneg s]
      · have he : 2 * b^2 = 3 := by nlinarith [sq_nonneg b]
        have hsq : IsSquare ((6 : ℕ) : ℚ) := ⟨2*b, by push_cast; nlinarith⟩
        rw [Rat.isSquare_natCast_iff] at hsq
        obtain ⟨k, hk⟩ := hsq
        by_cases h : k ≤ 2 <;> nlinarith
    simpa [map_ofNat] using h
  · simpa [sub_neg_eq_add, map_ofNat] using factors_of_four (K := ℚ) (by decide : 1 ≤ 8)
      (by decide) (a := -324) (b := 3) (by norm_num)

theorem exponents (n : ℕ) (hn : 1 ≤ n) : Factors (X^n - 9 : ℚ[X]) ↔ Even n := by
  constructor
  · intro h
    by_contra he
    apply not_irreducible_of_factors h
    suffices Irreducible (X^n - C 9 : ℚ[X]) by simpa [map_ofNat] using this
    apply (capelli_iff _ hn).mpr
    constructor
    · rintro q hq hd ⟨b,hb⟩
      have hv := congrArg (padicValRat 3) (show (3:ℚ)^2 = b^q by norm_num; exact hb)
      have ht : padicValRat 3 (3:ℚ) = 1 := by
        simpa [map_ofNat] using padicValRat.self (p := 3) (by decide)
      rw [padicValRat.pow, padicValRat.pow, ht, mul_one] at hv
      have hq2 : q ∣ 2 := Int.natCast_dvd_natCast.mp ⟨_, hv⟩
      have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      exact he (even_iff_two_dvd.mpr (eq ▸ hd))
    · rintro _ ⟨b,hb⟩
      nlinarith [show 0 ≤ b^4 by positivity]
  · intro he
    simpa [map_ofNat] using factors_of_power hn Nat.prime_two (even_iff_two_dvd.mp he)
      (a := (9:ℚ)) (b := 3) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Rational
