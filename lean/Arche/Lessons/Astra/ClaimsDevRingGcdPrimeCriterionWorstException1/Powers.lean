import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Powers

/-- Separate the zero ideal from the powers if none vanishes. The extra
multiplication by a also covers the exponent zero in the trivial ring. -/
theorem everyPrime {R : Type*} [CommRing R] (a : R) :
    (∀ P : Ideal R, P.IsPrime → a ∈ P) ↔ ∃ n : ℕ, 0 < n ∧ a ^ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hd : Disjoint ((⊥ : Ideal R) : Set R) (Submonoid.powers a) := by
      refine Set.disjoint_right.mpr ?_
      rintro _ ⟨n, rfl⟩ hzero
      change a ^ n = 0 at hzero
      exact hn ⟨n + 1, Nat.succ_pos _, by rw [pow_succ, hzero, zero_mul]⟩
    obtain ⟨P, hp, _, hdis⟩ := Ideal.exists_le_prime_disjoint _ _ hd
    exact Set.disjoint_right.mp hdis (Submonoid.mem_powers a) (h P hp)
  · rintro ⟨n, _, hn⟩ P hp
    exact hp.mem_of_pow_mem n (hn.symm ▸ P.zero_mem)

theorem powers :
    (∀ (R : Type*) [CommRing R] (a : R),
      (∀ P : Ideal R, P.IsPrime → a ∈ P) ↔ ∃ n : ℕ, 0 < n ∧ a ^ n = 0) ∧
    (∀ a : ZMod 72, ((∀ P : Ideal (ZMod 72), P.IsPrime → a ∈ P) ↔ 6 ∣ a.val) ∧
      (6 ∣ a.val ↔ (6 : ZMod 72) ∣ a)) := by
  refine ⟨fun _ _ => everyPrime, fun a => ?_⟩
  have toVal : (∀ P : Ideal (ZMod 72), P.IsPrime → a ∈ P) → 6 ∣ a.val := by
    intro h
    obtain ⟨n, _, hn⟩ := (everyPrime a).mp h
    have h72 : 72 ∣ a.val ^ n := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val, hn]
    have h2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 72) h72)
    have h3 := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 72) h72)
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have toRing : 6 ∣ a.val → (6 : ZMod 72) ∣ a := by
    rintro ⟨k, hk⟩
    exact ⟨k, by simpa using congrArg (Nat.cast : ℕ → ZMod 72) hk⟩
  have toPrime : (6 : ZMod 72) ∣ a → ∀ P : Ideal (ZMod 72), P.IsPrime → a ∈ P := by
    rintro ⟨k, rfl⟩
    apply (everyPrime _).mpr
    exact ⟨3, by decide, by rw [mul_pow, show (6 : ZMod 72) ^ 3 = 0 by decide, zero_mul]⟩
  exact ⟨⟨toVal, toPrime ∘ toRing⟩, ⟨toRing, toVal ∘ toPrime⟩⟩

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Powers
