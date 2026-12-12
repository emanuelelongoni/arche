import Mathlib

namespace Arche.Lessons.Cosets.Statements.FermatEuler

/-- Source: grp.cosets.fermat-euler. Euler's theorem and both integer forms of
Fermat's little theorem. -/
theorem fermatEuler :
    (∀ (n : ℕ), 1 ≤ n → ∀ a : ℤ, a.gcd (n : ℤ) = 1 →
      a ^ n.totient ≡ 1 [ZMOD (n : ℤ)]) ∧
    (∀ (p : ℕ), p.Prime → ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
      a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) ∧
    (∀ (p : ℕ), p.Prime → ∀ a : ℤ, a ^ p ≡ a [ZMOD (p : ℤ)]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ a ha
    have hc : IsCoprime a (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
    let u : (ZMod n)ˣ := ZMod.unitOfIsCoprime a hc
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_pow, Int.cast_one, Units.val_pow_eq_pow_val, Units.val_one,
      u, ZMod.coe_unitOfIsCoprime] using
      congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) (ZMod.pow_totient u)
  · intro p hp a ha
    let : Fact p.Prime := ⟨hp⟩
    have hnz : (a : ZMod p) ≠ 0 :=
      fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_pow, Int.cast_one] using ZMod.pow_card_sub_one_eq_one hnz
  · intro p hp a
    exact Int.ModEq.pow_prime_eq_self hp a

end Arche.Lessons.Cosets.Statements.FermatEuler
