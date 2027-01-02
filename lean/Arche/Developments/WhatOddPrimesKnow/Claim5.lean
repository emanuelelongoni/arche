import Arche.Lessons.Rings.MaximalIdeals
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOddPrimesKnow.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.spec.touching.what-odd-primes-know`, the problem "A new
view of an old theorem". Mathlib's theorem that there are infinitely many primes is not used: it is
proved here as the reading proves it.
-/

/-- An integer that lies in no prime ideal is `1` or `-1`: otherwise its multiples would lie in a
maximal ideal. -/
theorem unit_of_no_zero {k : ℤ} (h : ∀ P : Ideal ℤ, P.IsPrime → k ∉ P) : k = 1 ∨ k = -1 := by
  refine Int.isUnit_iff.1 (Ideal.span_singleton_eq_top.1 ?_)
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Arche.Rings.MaximalIdeals.above _ hne
  exact h M hM.isPrime (hle (Ideal.mem_span_singleton_self k))

/-- The product of a finite set of primes that contains `2` is at least `2`. -/
theorem two_le_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h2 : 2 ∈ s) : 2 ≤ ∏ p ∈ s, p :=
  Nat.le_of_dvd (Finset.prod_pos fun p hp => (hs p hp).pos) (Finset.dvd_prod_of_mem _ h2)

/-- If a finite set of primes contained all primes, `n + 1` would lie in no prime ideal, where `n` is
the product. -/
theorem no_zero {s : Finset ℕ} (hs : ∀ p : ℕ, p ∈ s ↔ p.Prime) (P : Ideal ℤ) (hP : P.IsPrime) :
    ((∏ p ∈ s, p : ℕ) : ℤ) + 1 ∉ P := by
  intro h
  rcases Ideal.isPrime_int_iff.1 hP with rfl | ⟨p, hp, rfl⟩
  · have := Ideal.mem_bot.1 h
    omega
  · have hn : (p : ℤ) ∣ ((∏ p ∈ s, p : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ((hs p).2 hp))
    have h1 := (dvd_add_right hn).1 (Ideal.mem_span_singleton.1 h)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)

/-- There are infinitely many primes. -/
theorem infinite : {p : ℕ | p.Prime}.Infinite := by
  intro fin
  have hs : ∀ p : ℕ, p ∈ fin.toFinset ↔ p.Prime := fun p => fin.mem_toFinset
  have h2 := two_le_prod (fun p hp => (hs p).1 hp) ((hs 2).2 Nat.prime_two)
  rcases unit_of_no_zero (no_zero hs) with h | h <;> omega

/-- The claim `m5`. -/
theorem certificate :
    -- the product `n` of a finite set of primes that contains all primes: `n ≥ 2`, and `n + 1` lies in
    -- no prime ideal
    (∀ s : Finset ℕ, (∀ p : ℕ, p ∈ s ↔ p.Prime) →
      2 ≤ ∏ p ∈ s, p ∧ ∀ P : Ideal ℤ, P.IsPrime → ((∏ p ∈ s, p : ℕ) : ℤ) + 1 ∉ P) ∧
    -- the same without an impossible assumption: for every finite set `s` of primes, `n` is at least 2
    -- if 2 is in `s`, and `n + 1` lies neither in `(0)` nor in `(p)` for `p` in `s`
    (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (2 ∈ s → 2 ≤ ∏ p ∈ s, p) ∧ ((∏ p ∈ s, p : ℕ) : ℤ) + 1 ∉ (⊥ : Ideal ℤ) ∧
        ∀ p ∈ s, ((∏ p ∈ s, p : ℕ) : ℤ) + 1 ∉ Ideal.span {(p : ℤ)}) ∧
    -- an integer that lies in no prime ideal is 1 or -1
    (∀ k : ℤ, (∀ P : Ideal ℤ, P.IsPrime → k ∉ P) → k = 1 ∨ k = -1) ∧
    -- there are infinitely many primes
    {p : ℕ | p.Prime}.Infinite ∧
    -- and this holds exactly if 0 is the only integer that lies in `(p)` for all primes `p`
    ({p : ℕ | p.Prime}.Infinite ↔
      ∀ x : ℤ, (∀ p : ℕ, p.Prime → x ∈ Ideal.span {(p : ℤ)}) ↔ x = 0) := by
  refine ⟨fun s hs => ⟨two_le_prod (fun p hp => (hs p).1 hp) ((hs 2).2 Nat.prime_two), no_zero hs⟩,
    fun s hs => ⟨two_le_prod hs, fun h => ?_, fun p hp h => ?_⟩, fun k => unit_of_no_zero, infinite,
    fun inf x => ⟨fun h => ?_, ?_⟩, fun h fin => ?_⟩
  · have := Ideal.mem_bot.1 h
    omega
  · have hn : (p : ℤ) ∣ ((∏ p ∈ s, p : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hp)
    have h1 := (dvd_add_right hn).1 (Ideal.mem_span_singleton.1 h)
    exact (hs p hp).one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  · by_contra hx
    refine inf ((Nat.divisors x.natAbs).finite_toSet.subset fun p hp => ?_)
    exact Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 (h p hp)),
      Int.natAbs_ne_zero.2 hx⟩
  · rintro rfl p _
    exact Ideal.zero_mem _
  · have h0 := (h ((∏ p ∈ fin.toFinset, p : ℕ) : ℤ)).1 fun p hp => Ideal.mem_span_singleton.2
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 hp)))
    exact Finset.prod_ne_zero_iff.2 (fun p hp => Nat.Prime.ne_zero (fin.mem_toFinset.1 hp))
      (by exact_mod_cast h0)

end Arche.Developments.WhatOddPrimesKnow.Claim5
