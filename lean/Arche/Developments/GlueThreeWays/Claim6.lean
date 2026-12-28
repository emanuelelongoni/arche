import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.spec.glue.three-ways`, the problem "From near each point".
-/

/-- Finitely many integers without a common prime divisor have a combination that is `1`. -/
theorem combination (J : Finset ℕ) (d : ℕ → ℤ)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ ∀ q ∈ J, (p : ℤ) ∣ d q) : ∃ c : ℕ → ℤ, ∑ q ∈ J, c q * d q = 1 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (d '' J))).principal
  have hd : ∀ q ∈ J, g ∣ d q := fun q hq => by
    have : d q ∈ Ideal.span (d '' J) := Ideal.subset_span ⟨q, hq, rfl⟩
    rw [hg] at this
    exact Ideal.mem_span_singleton.1 this
  have h1 : g.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    exact h ⟨p, hp, fun q hq => (Int.natCast_dvd.2 hpg).trans (hd q hq)⟩
  have : (1 : ℤ) ∈ Ideal.span (d '' J) := by
    rw [hg]
    exact Ideal.mem_span_singleton.2 (Int.isUnit_iff_natAbs_eq.2 h1).dvd
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℤ).1 this
  refine ⟨fun q => if h : q ∈ J then c ⟨q, h⟩ else 0, ?_⟩
  rw [← Finset.sum_coe_sort J, ← hc]
  exact Finset.sum_congr rfl fun q _ => by
    simp only [q.2, dite_true, Subtype.coe_eta, smul_eq_mul]

/-- The claim `m6`. The finite set `insert 2 (d 2).natAbs.primeFactors` consists of `2` and the prime
divisors of `d 2`. -/
theorem certificate (x : ℚ) (d : ℕ → ℤ)
    (h : ∀ p : ℕ, p.Prime → 1 ≤ d p ∧ ¬ (p : ℤ) ∣ d p ∧ ∃ k : ℤ, d p * x = k) :
    (∃ n : ℤ, x = n) ∧
    (∀ q : ℕ, q ∈ insert 2 (d 2).natAbs.primeFactors ↔ q = 2 ∨ q.Prime ∧ (q : ℤ) ∣ d 2) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ q ∈ insert 2 (d 2).natAbs.primeFactors, (p : ℤ) ∣ d q) ∧
    ∃ c : ℕ → ℤ, x = ∑ q ∈ insert 2 (d 2).natAbs.primeFactors, c q * (d q * x) := by
  have h2 : (d 2).natAbs ≠ 0 := by
    have := (h 2 Nat.prime_two).1
    omega
  have mem : ∀ q : ℕ, q ∈ insert 2 (d 2).natAbs.primeFactors ↔ q = 2 ∨ q.Prime ∧ (q : ℤ) ∣ d 2 :=
    fun q => by rw [Finset.mem_insert, Nat.mem_primeFactors_of_ne_zero h2, Int.natCast_dvd]
  have none : ¬ ∃ p : ℕ, p.Prime ∧ ∀ q ∈ insert 2 (d 2).natAbs.primeFactors, (p : ℤ) ∣ d q := by
    rintro ⟨p, hp, hd⟩
    exact (h p hp).2.1 (hd p ((mem p).2 (.inr ⟨hp, hd 2 ((mem 2).2 (.inl rfl))⟩)))
  obtain ⟨c, hc⟩ := combination _ d none
  have sum : x = ∑ q ∈ insert 2 (d 2).natAbs.primeFactors, c q * (d q * x) := by
    have := congrArg (fun n : ℤ => (n : ℚ) * x) hc
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_one, one_mul, Finset.sum_mul, mul_assoc] at this
    exact this.symm
  refine ⟨?_, mem, none, c, sum⟩
  have whole : ∀ q ∈ insert 2 (d 2).natAbs.primeFactors, ∃ k : ℤ, d q * x = k := fun q hq =>
    (h q (((mem q).1 hq).elim (fun e => e ▸ Nat.prime_two) And.left)).2.2
  choose! k hk using whole
  refine ⟨∑ q ∈ insert 2 (d 2).natAbs.primeFactors, c q * k q, ?_⟩
  push_cast
  exact sum.trans (Finset.sum_congr rfl fun q hq => by rw [hk q hq])

end Arche.Developments.GlueThreeWays.Claim6
