import Arche.Lessons.Next.N1Shape.Integers
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.spec.radical.zero-everywhere`, stated in the section
"Looking for a point". `S` is the ring of the fractions whose denominator in lowest terms is not
divisible by `5`, from the certificate of `ring.spec.eg-integers`.
-/

open Arche.Lessons.Next.N1Shape.Integers

/-- The claim `m1`. -/
theorem certificate :
    -- the ring
    (∀ q : ℚ, q ∈ S ↔ ¬ 5 ∣ q.den) ∧
    -- no power of 5 is 0
    (∀ n : ℕ, (5 : S) ^ n ≠ 0) ∧
    -- the only maximal ideal is the set of the multiples of 5
    ((∀ M : Ideal S, M.IsMaximal ↔ M = Ideal.span {5}) ∧
      ∀ x : S, x ∈ Ideal.span {(5 : S)} ↔ ∃ y, x = 5 * y) ∧
    -- every ideal other than (0) consists of the multiples of a power of 5, and contains this power
    (∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I = Ideal.span {5 ^ n} ∧ (5 : S) ^ n ∈ I) ∧
    -- (0) is the largest of the ideals that contain no power of 5
    IsGreatest {I : Ideal S | ∀ n : ℕ, (5 : S) ^ n ∉ I} ⊥ := by
  have h0 : ∀ n : ℕ, (5 : S) ^ n ≠ 0 := fun n => pow_ne_zero n five_ne_zero
  have key : ∀ M : Ideal S, M.IsMaximal → M = Ideal.span {5} := fun M hM => by
    rcases (prime_iff M).1 hM.isPrime with rfl | h
    · exact hM.eq_of_le prime_five.ne_top bot_le
    · exact h
  have pow : ∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I = Ideal.span {5 ^ n} ∧ (5 : S) ^ n ∈ I :=
    fun I hI => by
      obtain ⟨n, rfl⟩ := (ideals I).resolve_left hI
      exact ⟨n, rfl, Ideal.mem_span_singleton_self _⟩
  refine ⟨fun _ => Iff.rfl, h0, ⟨fun M => ⟨key M, ?_⟩, fun x => Ideal.mem_span_singleton⟩, pow,
    fun n h => h0 n (Ideal.mem_bot.1 h), fun I hI => ?_⟩
  · rintro rfl
    obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal _ prime_five.ne_top
    exact key M hM ▸ hM
  · by_contra hn
    obtain ⟨n, _, h⟩ := pow I fun h => hn h.le
    exact hI n h

end Arche.Developments.ZeroEverywhere.Claim1
