import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Zero

def AllPrimes {n : ℕ} (x : ZMod n) := ∀ J : Ideal (ZMod n), J.IsPrime → x ∈ J

private lemma test {n : ℕ} (x : ZMod n) (h : x^12 * x^12 = x^12) :
    AllPrimes x ↔ x^12 = 0 := by
  rw [AllPrimes, ← nilpotent_iff_mem_prime]
  constructor
  · intro hn
    obtain ⟨k,hk⟩ := hn
    have hh : IsNilpotent (x^12) := ⟨k, by rw [← pow_mul, mul_comm, pow_mul,hk]; simp⟩
    exact (show IsIdempotentElem (x^12) from h).eq_zero_of_isNilpotent hh
  · exact fun h => ⟨12,h⟩

private lemma count (n : ℕ) [NeZero n] (h : ∀ x : ZMod n, x^12 * x^12 = x^12) :
    Nat.card {x : ZMod n // AllPrimes x} =
      (Finset.univ.filter (fun x : ZMod n => x^12 = 0)).card := by
  simp_rw [fun x => test x (h x)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem zero :
    Nat.card {x : ZMod 30 // AllPrimes x} = 1 ∧
    Nat.card {x : ZMod 8 // AllPrimes x} = 4 ∧
    Nat.card {x : ZMod 12 // AllPrimes x} = 2 ∧
    Nat.card {x : ZMod 7 // AllPrimes x} = 1 := by
  rw [count 30 (by decide +kernel), count 8 (by decide +kernel),
    count 12 (by decide +kernel), count 7 (by decide +kernel)]
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Zero
