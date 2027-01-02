import Arche.Lessons.Next.N1Shape.Integers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatOddPrimesKnow

/-!
Certificates for the drills of
`library/drills/dev.ring.spec.touching.what-odd-primes-know.yaml`.

`PrimeSpectrum R` is the set of all prime ideals of `R`. From the certificate of `ring.spec.touching`
come `common A`, the ideal of all elements that lie in every ideal of `A`, and `Touches P A`, which says
that all these elements lie in `P`. From the certificate of `ring.spec.eg-integers` come the points
`zero = (0)` and `pt p = (p)` of the integers, and the ring `S` of the fractions whose denominator in
lowest terms is not divisible by `5`, with its points `Q₀ = (0)` and `Q₅ = (5)`.
-/

open Arche.Lessons.Next.N1Shape Arche.Lessons.Next.N1Shape.Touching Polynomial

/-! ### What does a set of primes know? -/

/-- Every integer that is divisible by all numbers of `A` is divisible by `q`. -/
def Tells (A : Set ℕ) (q : ℕ) : Prop := ∀ n : ℤ, (∀ p ∈ A, (p : ℤ) ∣ n) → (q : ℤ) ∣ n

/-- Only `0` is divisible by infinitely many different numbers. -/
theorem eq_zero_of_infinite {A : Set ℕ} (hA : A.Infinite) {n : ℤ} (h : ∀ p ∈ A, (p : ℤ) ∣ n) :
    n = 0 := by
  by_contra hn
  exact hA ((Nat.divisors n.natAbs).finite_toSet.subset fun p hp =>
    Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 (h p hp), Int.natAbs_ne_zero.2 hn⟩)

/-- The product of finitely many primes is divisible by exactly these primes. -/
theorem dvd_prod_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {q : ℕ} (hq : q.Prime) :
    (q : ℤ) ∣ ((∏ p ∈ s, p : ℕ) : ℤ) ↔ q ∈ s := by
  rw [Int.natCast_dvd_natCast]
  refine ⟨fun h => ?_, fun h => Finset.dvd_prod_of_mem _ h⟩
  obtain ⟨p, hp, hd⟩ := hq.prime.exists_mem_finset_dvd h
  exact (Nat.prime_dvd_prime_iff_eq hq (hs p hp)).1 hd ▸ hp

/-- A finite set of primes tells nothing about a prime outside it. -/
theorem not_tells {A : Set ℕ} (hf : A.Finite) (hA : ∀ p ∈ A, p.Prime) {q : ℕ} (hq : q.Prime)
    (h : q ∉ A) : ¬ Tells A q := fun ht => by
  have hs : ∀ p ∈ hf.toFinset, p.Prime := fun p hp => hA p (hf.mem_toFinset.1 hp)
  exact h (hf.mem_toFinset.1 ((dvd_prod_iff hs hq).1 (ht _ fun p hp =>
    (dvd_prod_iff hs (hA p hp)).2 (hf.mem_toFinset.2 hp))))

/-- An infinite set tells everything. -/
theorem tells_of_infinite {A : Set ℕ} (hA : A.Infinite) (q : ℕ) : Tells A q := fun _ h =>
  eq_zero_of_infinite hA h ▸ dvd_zero _

/-- The primes greater than a bound are infinitely many. -/
theorem infinite_above (m : ℕ) : {p : ℕ | p.Prime ∧ m < p}.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (m + b + 1)
    have : p ≤ b := hb ⟨hp, by omega⟩
    omega

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/says-something-about-seven`. The primes greater
than `1000`, the set `{5, 7}` and the primes other than `7` force divisibility by `7`; the set
`{2, 3, 5}` and the primes less than `1000` except `7` do not. The rest is the explanation, for every
set of primes and every prime in the place of `7`. -/
theorem says_something_about_seven :
    (¬ Tells {2, 3, 5} 7 ∧
      Tells {p | p.Prime ∧ 1000 < p} 7 ∧
      Tells {5, 7} 7 ∧
      ¬ Tells {p | p.Prime ∧ p < 1000 ∧ p ≠ 7} 7 ∧
      Tells {p | p.Prime ∧ p ≠ 7} 7) ∧
    -- a finite set of primes without `q`: the product is divisible by all of them and not by `q`
    (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ q : ℕ, q.Prime → q ∉ s →
      (∀ p ∈ s, (p : ℤ) ∣ ((∏ p ∈ s, p : ℕ) : ℤ)) ∧ ¬ (q : ℤ) ∣ ((∏ p ∈ s, p : ℕ) : ℤ)) ∧
    -- an infinite set of primes: only `0` is divisible by all of them
    (∀ A : Set ℕ, A.Infinite → ∀ n : ℤ, (∀ p ∈ A, (p : ℤ) ∣ n) ↔ n = 0) ∧
    -- a set that contains `q`
    (∀ (A : Set ℕ) (q : ℕ), q ∈ A → Tells A q) := by
  have mem : ∀ (A : Set ℕ) (q : ℕ), q ∈ A → Tells A q := fun A q hq n h => h q hq
  have fin : {p : ℕ | p.Prime ∧ p < 1000 ∧ p ≠ 7}.Finite :=
    (Finset.range 1000).finite_toSet.subset fun p hp => by
      simpa using (show p < 1000 from hp.2.1)
  have primes : ∀ p ∈ {p : ℕ | p.Prime ∧ p < 1000 ∧ p ≠ 7}, p.Prime := fun p hp => hp.1
  have inf : {p : ℕ | p.Prime ∧ p ≠ 7}.Infinite := by
    refine (infinite_above 7).mono ?_
    rintro p ⟨hp, h7⟩
    exact ⟨hp, by omega⟩
  refine ⟨⟨not_tells (Set.toFinite _) ?_ (by norm_num) (by simp),
    tells_of_infinite (infinite_above 1000) 7, mem _ _ (by simp),
    not_tells fin primes (by norm_num) (fun h => h.2.2 rfl),
    tells_of_infinite inf 7⟩,
    fun s hs q hq h => ⟨fun p hp => (dvd_prod_iff hs (hs p hp)).2 hp,
      fun hd => h ((dvd_prod_iff hs hq).1 hd)⟩,
    fun A hA n => ⟨eq_zero_of_infinite hA, fun h _ _ => h ▸ dvd_zero _⟩, mem⟩
  rintro p (rfl | rfl | rfl) <;> norm_num

/-- `0` is the only integer that lies in every ideal of `A`. -/
def OnlyZero (A : Set (PrimeSpectrum ℤ)) : Prop := ∀ n : ℤ, (∀ P ∈ A, n ∈ P.asIdeal) ↔ n = 0

theorem onlyZero_of_large {A : Set (PrimeSpectrum ℤ)} (h : Integers.zero ∈ A ∨ A.Infinite) :
    OnlyZero A := fun n => by
  rw [← mem_common, Integers.common_large h, Ideal.mem_bot]

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/only-zero`. First the description of the prime
ideals of the integers that the question gives. Then the five options: `0` is the only integer in all
ideals of the set for `{(0), (5)}`, for all `(p)` with an odd prime `p` and for `{(0)}`; it is not for
`{(2), (3)}`, where `6` lies in both, nor for the empty set, where every integer satisfies the
condition. Last, any set that contains `(0)` allows only `0`. -/
theorem only_zero :
    ((∀ P : PrimeSpectrum ℤ, P = Integers.zero ∨ ∃ p, P = Integers.pt p) ∧
      (∀ n : ℤ, n ∈ Integers.zero.asIdeal ↔ n = 0) ∧
      (∀ (p : Nat.Primes) (n : ℤ), n ∈ (Integers.pt p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ n)) ∧
    (¬ OnlyZero {Integers.pt ⟨2, Nat.prime_two⟩, Integers.pt ⟨3, Nat.prime_three⟩} ∧
      OnlyZero {Integers.zero, Integers.pt ⟨5, Nat.prime_five⟩} ∧
      OnlyZero (Integers.pt '' {p | Odd (p : ℕ)}) ∧
      ¬ OnlyZero ∅ ∧
      OnlyZero {Integers.zero}) ∧
    ((6 : ℤ) ∈ (Integers.pt ⟨2, Nat.prime_two⟩).asIdeal ∧
      (6 : ℤ) ∈ (Integers.pt ⟨3, Nat.prime_three⟩).asIdeal) ∧
    (∀ n : ℤ, ∀ P ∈ (∅ : Set (PrimeSpectrum ℤ)), n ∈ P.asIdeal) ∧
    (∀ A : Set (PrimeSpectrum ℤ), Integers.zero ∈ A → OnlyZero A) := by
  have h2 : (6 : ℤ) ∈ (Integers.pt ⟨2, Nat.prime_two⟩).asIdeal := Integers.mem_pt.2 (by norm_num)
  have h3 : (6 : ℤ) ∈ (Integers.pt ⟨3, Nat.prime_three⟩).asIdeal := Integers.mem_pt.2 (by norm_num)
  have odd : {p : Nat.Primes | Odd (p : ℕ)}.Infinite := by
    refine Set.Infinite.of_image (fun p : Nat.Primes => (p : ℕ)) ((infinite_above 2).mono ?_)
    exact fun p hp => ⟨⟨p, hp.1⟩, hp.1.odd_of_ne_two (by have := hp.2; omega), rfl⟩
  refine ⟨⟨Integers.points, fun _ => Ideal.mem_bot, fun _ _ => Integers.mem_pt⟩,
    ⟨fun h => ?_, onlyZero_of_large (.inl (by simp)),
      onlyZero_of_large (.inr (odd.image Integers.pt_injective.injOn)),
      fun h => one_ne_zero ((h 1).1 fun _ hP => hP.elim), onlyZero_of_large (.inl rfl)⟩,
    ⟨h2, h3⟩, fun _ _ hP => hP.elim, fun A hA => onlyZero_of_large (.inl hA)⟩
  have : (6 : ℤ) = 0 := (h 6).1 (by rintro _ (rfl | rfl) <;> assumption)
  norm_num at this

/-! ### Where is "prime" used? -/

/-- Every element that lies in all ideals of the set `A` lies in `P`. Here `A` is any set of ideals and
`P` any ideal. -/
def Forces {R : Type*} [CommRing R] (A : Set (Ideal R)) (P : Ideal R) : Prop :=
  ∀ x, (∀ I ∈ A, x ∈ I) → x ∈ P

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/first-wrong-line`. In every commutative ring and
for all ideals the second line follows from the first, the third from the second, and the fifth from
the third and the fourth. The fourth line does not follow: for `P = (6)`, `A = {(2)}`, `B = {(3)}`,
`f = 2` and `g = 3` in the integers everything before it is true, and `fg` lies in `P`. An ideal other
than the whole ring has the property of the fourth line, for all `f` and `g` outside it, exactly if it
is prime. The claim itself is false for these `P`, `A` and `B`. -/
theorem first_wrong_line :
    (∀ (R : Type*) [CommRing R] (P : Ideal R) (A B : Set (Ideal R)),
      -- line 2
      (¬ Forces A P ∧ ¬ Forces B P →
        ∃ f g, (∀ I ∈ A, f ∈ I) ∧ f ∉ P ∧ (∀ I ∈ B, g ∈ I) ∧ g ∉ P) ∧
      -- line 3
      (∀ f g : R, (∀ I ∈ A, f ∈ I) → (∀ I ∈ B, g ∈ I) → ∀ I ∈ A ∪ B, f * g ∈ I) ∧
      -- line 5
      (∀ f g : R, (∀ I ∈ A ∪ B, f * g ∈ I) → f * g ∉ P → ¬ Forces (A ∪ B) P) ∧
      -- line 4 is the definition of a prime ideal
      (P ≠ ⊤ → ((∀ f g : R, f ∉ P → g ∉ P → f * g ∉ P) ↔ P.IsPrime))) ∧
    -- line 4 fails, and so does the claim
    ((Ideal.span {(6 : ℤ)} ≠ ⊤ ∧
      ¬ Forces {Ideal.span {(2 : ℤ)}} (Ideal.span {(6 : ℤ)}) ∧
      ¬ Forces {Ideal.span {(3 : ℤ)}} (Ideal.span {(6 : ℤ)})) ∧
      ((∀ I ∈ ({Ideal.span {(2 : ℤ)}} : Set (Ideal ℤ)), (2 : ℤ) ∈ I) ∧
        (2 : ℤ) ∉ Ideal.span {(6 : ℤ)} ∧
        (∀ I ∈ ({Ideal.span {(3 : ℤ)}} : Set (Ideal ℤ)), (3 : ℤ) ∈ I) ∧
        (3 : ℤ) ∉ Ideal.span {(6 : ℤ)}) ∧
      (2 * 3 : ℤ) ∈ Ideal.span {(6 : ℤ)} ∧
      Forces ({Ideal.span {(2 : ℤ)}} ∪ {Ideal.span {(3 : ℤ)}}) (Ideal.span {(6 : ℤ)})) := by
  have m2 : (2 : ℤ) ∉ Ideal.span {(6 : ℤ)} := by rw [Ideal.mem_span_singleton]; decide
  have m3 : (3 : ℤ) ∉ Ideal.span {(6 : ℤ)} := by rw [Ideal.mem_span_singleton]; decide
  have a2 : ∀ I ∈ ({Ideal.span {(2 : ℤ)}} : Set (Ideal ℤ)), (2 : ℤ) ∈ I := by
    rintro _ rfl; exact Ideal.mem_span_singleton_self _
  have a3 : ∀ I ∈ ({Ideal.span {(3 : ℤ)}} : Set (Ideal ℤ)), (3 : ℤ) ∈ I := by
    rintro _ rfl; exact Ideal.mem_span_singleton_self _
  refine ⟨fun R _ P A B => ⟨fun ⟨hA, hB⟩ => ?_, fun f g hf hg I hI => ?_, fun f g h hP hF => ?_,
      fun hP => ⟨fun h => ⟨hP, fun {f g} hfg => ?_⟩, fun h f g hf hg hfg => ?_⟩⟩,
    ⟨fun h => m2 (h ▸ Submodule.mem_top), fun h => m2 (h 2 a2), fun h => m3 (h 3 a3)⟩,
    ⟨a2, m2, a3, m3⟩, Ideal.mem_span_singleton.2 (by norm_num), fun x hx => ?_⟩
  · unfold Forces at hA hB
    push Not at hA hB
    obtain ⟨f, hf, hfP⟩ := hA
    obtain ⟨g, hg, hgP⟩ := hB
    exact ⟨f, g, hf, hfP, hg, hgP⟩
  · exact hI.elim (fun hI => I.mul_mem_right g (hf I hI)) fun hI => I.mul_mem_left f (hg I hI)
  · exact hP (hF _ h)
  · by_contra hn
    obtain ⟨hf, hg⟩ := not_or.1 hn
    exact h f g hf hg hfg
  · exact (h.mem_or_mem hfg).elim hf hg
  · have h2 := Ideal.mem_span_singleton.1 (hx _ (.inl rfl))
    have h3 := Ideal.mem_span_singleton.1 (hx _ (.inr rfl))
    exact Ideal.mem_span_singleton.2 (by omega)

/-! ### Points and closed sets -/

/-- The value of an integer polynomial at `a`, taken modulo `p`. -/
noncomputable def value (p : ℕ) (a : ℤ) : ℤ[X] →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp (evalRingHom a)

theorem value_eq_zero {p : ℕ} {a : ℤ} {f : ℤ[X]} : value p a f = 0 ↔ (p : ℤ) ∣ f.eval a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) p

/-- The ideal `(p, X - a)` consists of the polynomials whose value at `a` is divisible by `p`. -/
theorem mem_pair {p : ℕ} {a : ℤ} {f : ℤ[X]} :
    f ∈ Ideal.span {C (p : ℤ), X - C a} ↔ (p : ℤ) ∣ f.eval a := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨g, h, rfl⟩
    simp
  · rintro ⟨k, hk⟩
    obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := f)
    refine ⟨C k, h, ?_⟩
    rw [mul_comm h, ← hh, hk, C_mul]
    ring

/-- For a prime `p` it is a prime ideal, the kernel of a map to a field. -/
theorem pair_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (Ideal.span {C (p : ℤ), X - C a}).IsPrime := by
  have := Fact.mk hp
  have h : Ideal.span {C (p : ℤ), X - C a} = RingHom.ker (value p a) := by
    ext f
    rw [mem_pair, RingHom.mem_ker, value_eq_zero]
  rw [h]
  exact RingHom.ker_isPrime _

theorem pair_prime' {p : ℕ} (hp : p.Prime) : (Ideal.span {C (p : ℤ), (X : ℤ[X])}).IsPrime := by
  simpa using pair_prime hp 0

theorem mem_pair' {p : ℕ} {f : ℤ[X]} :
    f ∈ Ideal.span {C (p : ℤ), (X : ℤ[X])} ↔ (p : ℤ) ∣ f.eval 0 := by
  simpa using mem_pair (p := p) (a := 0) (f := f)

/-- Every polynomial in `(X)` lies in `P`. -/
def TouchesLine (P : Ideal ℤ[X]) : Prop := ∀ f ∈ Ideal.span {(X : ℤ[X])}, f ∈ P

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/touch-the-line`. The six ideals are prime, and
`(p, X)` consists of the sums `pf + Xg`. An ideal contains `(X)` exactly if `X` lies in it. This is so
for `(X)`, `(2, X)` and `(5, X)`, and not for `(0)`, `(2)` and `(3, X - 1)`. Last, the reasons: `X` is
not `0` and not a multiple of `2`, and in `(3, X - 1)` every polynomial has a value at `1` that is
divisible by `3`, while `X` has the value `1`. -/
theorem touch_the_line :
    ((⊥ : Ideal ℤ[X]).IsPrime ∧ (Ideal.span {(X : ℤ[X])}).IsPrime ∧
      (Ideal.span {C (2 : ℤ), X}).IsPrime ∧ (Ideal.span {C (2 : ℤ)}).IsPrime ∧
      (Ideal.span {C (5 : ℤ), X}).IsPrime ∧ (Ideal.span {C (3 : ℤ), X - C 1}).IsPrime) ∧
    ((∀ f : ℤ[X], f ∈ Ideal.span {(X : ℤ[X])} ↔ ∃ g, f = X * g) ∧
      ∀ (p : ℤ) (h : ℤ[X]), h ∈ Ideal.span {C p, X} ↔ ∃ f g, C p * f + X * g = h) ∧
    (∀ P : Ideal ℤ[X], TouchesLine P ↔ X ∈ P) ∧
    (¬ TouchesLine ⊥ ∧
      TouchesLine (Ideal.span {X}) ∧
      TouchesLine (Ideal.span {C (2 : ℤ), X}) ∧
      ¬ TouchesLine (Ideal.span {C (2 : ℤ)}) ∧
      TouchesLine (Ideal.span {C (5 : ℤ), X}) ∧
      ¬ TouchesLine (Ideal.span {C (3 : ℤ), X - C 1})) ∧
    ((X : ℤ[X]) ≠ 0 ∧ ¬ C (2 : ℤ) ∣ (X : ℤ[X]) ∧
      (∀ f ∈ Ideal.span {C (3 : ℤ), X - C 1}, (3 : ℤ) ∣ f.eval 1) ∧
      (X : ℤ[X]).eval 1 = 1 ∧ ¬ (3 : ℤ) ∣ 1) := by
  have key : ∀ P : Ideal ℤ[X], TouchesLine P ↔ X ∈ P := fun P =>
    Ideal.span_singleton_le_iff_mem P
  have n2 : ¬ C (2 : ℤ) ∣ (X : ℤ[X]) := fun h => by
    have := (C_dvd_iff_dvd_coeff _ _).1 h 1
    rw [coeff_X_one] at this
    norm_num at this
  have h3 : ∀ f : ℤ[X], f ∈ Ideal.span {C (3 : ℤ), X - C 1} ↔ (3 : ℤ) ∣ f.eval 1 := fun f =>
    mem_pair (p := 3) (a := 1)
  refine ⟨⟨Ideal.isPrime_bot, (Ideal.span_singleton_prime X_ne_zero).2 prime_X,
      pair_prime' Nat.prime_two, ?_, pair_prime' Nat.prime_five, pair_prime Nat.prime_three 1⟩,
    ⟨fun f => Ideal.mem_span_singleton, fun p h => ?_⟩, key,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, X_ne_zero, n2, fun f => (h3 f).1, eval_X, by norm_num⟩
  · exact (Ideal.span_singleton_prime (C_ne_zero.2 two_ne_zero)).2
      (prime_C_iff.2 Int.prime_two)
  · rw [Ideal.mem_span_pair]
    simp only [mul_comm]
  all_goals rw [key]
  · exact fun h => X_ne_zero (Ideal.mem_bot.1 h)
  · exact Ideal.mem_span_singleton_self _
  · exact Ideal.subset_span (by simp)
  · exact fun h => n2 (Ideal.mem_span_singleton.1 h)
  · exact Ideal.subset_span (by simp)
  · rw [h3, eval_X]
    norm_num

/-- `A` is closed if it contains every prime ideal `P` with the property that each element that lies in
all ideals of `A` lies in `P`. -/
def Closed {R : Type*} [CommRing R] (A : Set (PrimeSpectrum R)) : Prop :=
  ∀ P : PrimeSpectrum R, (∀ x, (∀ Q ∈ A, x ∈ Q.asIdeal) → x ∈ P.asIdeal) → P ∈ A

theorem closed_iff {R : Type*} [CommRing R] (A : Set (PrimeSpectrum R)) : Closed A ↔ IsClosed A := by
  rw [Integers.closed_iff]
  exact ⟨fun h => Set.Subset.antisymm h (subset_c A), fun h => h.subset⟩

/-- If all prime ideals are maximal, every finite set of them is closed. -/
theorem closed_of_maximal {R : Type*} [CommRing R] (h : ∀ P : PrimeSpectrum R, P.asIdeal.IsMaximal)
    {A : Set (PrimeSpectrum R)} (hA : A.Finite) : Closed A := by
  rw [closed_iff, ← A.biUnion_of_singleton]
  exact hA.isClosed_biUnion fun P _ => (Integers.closed_iff _).2 ((fixed_singleton P).2 (h P))

/-- With `n` prime ideals, all of them maximal, there are `2 ^ n` closed sets. -/
theorem count_of_maximal {R : Type*} [CommRing R] [Finite (PrimeSpectrum R)]
    (h : ∀ P : PrimeSpectrum R, P.asIdeal.IsMaximal) :
    {A : Set (PrimeSpectrum R) | Closed A}.ncard = 2 ^ Nat.card (PrimeSpectrum R) := by
  rw [show {A : Set (PrimeSpectrum R) | Closed A} = 𝒫 Set.univ from
    Set.ext fun A => ⟨fun _ => Set.subset_univ A, fun _ => closed_of_maximal h A.toFinite⟩,
    Set.ncard_powerset _ Set.finite_univ, Set.ncard_univ]

/-- The multiples of `p` in `ℤ/60`, for `p = 2, 3, 5`, form a maximal ideal. -/
theorem maximal_sixty {p : ZMod 60} (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    (Ideal.span {p}).IsMaximal := by
  have h1 : ¬ p ∣ 1 := by
    rintro ⟨y, hy⟩
    revert y
    rcases hp with rfl | rfl | rfl <;> decide
  have h2 : ∀ x : ZMod 60, (∃ y, x = p * y) ∨ ∃ a y, a * x + y * p = 1 := by
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  refine Ideal.isMaximal_iff.2 ⟨fun h => h1 (Ideal.mem_span_singleton.1 h), fun J x hJ hx hxJ => ?_⟩
  obtain ⟨a, y, h⟩ := (h2 x).resolve_left fun h => hx (Ideal.mem_span_singleton.2 h)
  exact h ▸ J.add_mem (J.mul_mem_left a hxJ)
    (J.mul_mem_left y (hJ (Ideal.mem_span_singleton_self p)))

/-- The three points of `ℤ/60`: the multiples of `2`, of `3` and of `5`. -/
def sixty (i : Fin 3) : PrimeSpectrum (ZMod 60) :=
  ⟨Ideal.span {![2, 3, 5] i},
    (maximal_sixty (by fin_cases i <;> simp)).isPrime⟩

theorem sixty_surjective : Function.Surjective sixty := fun P => by
  have h0 : (2 * 2 * 3 * 5 : ZMod 60) ∈ P.asIdeal := by
    rw [show (2 * 2 * 3 * 5 : ZMod 60) = 0 by decide]
    exact P.asIdeal.zero_mem
  have fin : ∀ i : Fin 3, ![(2 : ZMod 60), 3, 5] i ∈ P.asIdeal → sixty i = P := fun i hi =>
    PrimeSpectrum.ext ((maximal_sixty (by fin_cases i <;> simp)).eq_of_le P.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hi))
  rcases P.isPrime.mem_or_mem h0 with h | h
  · rcases P.isPrime.mem_or_mem h with h | h
    · exact ⟨0, fin 0 ((P.isPrime.mem_or_mem h).elim id id)⟩
    · exact ⟨1, fin 1 h⟩
  · exact ⟨2, fin 2 h⟩

/-- None of the three contains another. -/
theorem sixty_le {i j : Fin 3} (h : (sixty i).asIdeal ≤ (sixty j).asIdeal) : i = j := by
  have h' : ![(2 : ZMod 60), 3, 5] j ∣ ![(2 : ZMod 60), 3, 5] i :=
    Ideal.mem_span_singleton.1 (h (Ideal.mem_span_singleton_self _))
  have key : ∀ i j : Fin 3, ∀ y : ZMod 60,
      ![(2 : ZMod 60), 3, 5] i = ![(2 : ZMod 60), 3, 5] j * y → i = j := by decide +kernel
  obtain ⟨y, hy⟩ := h'
  exact key i j y hy

/-- The product of the primes in a set `s` lies in the ideals of `s` and in no other of the three. -/
theorem sixty_witness (s : Finset (Fin 3)) (j : Fin 3) :
    ∏ i ∈ s, ![(2 : ZMod 60), 3, 5] i ∈ (sixty j).asIdeal ↔ j ∈ s := by
  rw [(sixty j).isPrime.prod_mem_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact sixty_le ((Ideal.span_singleton_le_iff_mem _).2 h) ▸ hi
  · exact fun h => ⟨j, h, Ideal.mem_span_singleton_self _⟩

theorem card_sixty : Nat.card (PrimeSpectrum (ZMod 60)) = 3 := by
  rw [← Nat.card_congr (Equiv.ofBijective sixty
    ⟨fun _ _ h => sixty_le (h ▸ le_rfl), sixty_surjective⟩), Nat.card_fin]

theorem closed_S (A : Set (PrimeSpectrum Integers.S)) :
    Closed A ↔ A = ∅ ∨ A = {Integers.Q₅} ∨ A = Set.univ := by
  rw [closed_iff]
  constructor
  · intro h
    by_cases h0 : Integers.Q₀ ∈ A
    · refine .inr (.inr (Set.eq_univ_of_univ_subset ?_))
      rw [← (Integers.closed_iff A).1 h]
      exact fun P _ => (common_anti (Set.singleton_subset_iff.2 h0)).trans
        ((touches_singleton _ _).2 bot_le)
    · by_cases h5 : Integers.Q₅ ∈ A
      · refine .inr (.inl (Set.Subset.antisymm (fun P hP => ?_) (Set.singleton_subset_iff.2 h5)))
        exact (Integers.two_points P).resolve_left fun h => h0 (h ▸ hP)
      · refine .inl (Set.eq_empty_of_forall_notMem fun P hP => ?_)
        rcases Integers.two_points P with rfl | rfl
        · exact h0 hP
        · exact h5 hP
  · rintro (rfl | rfl | rfl)
    · exact isClosed_empty
    · exact Integers.closed_Q₅
    · exact isClosed_univ

/-- A field has only one prime ideal, and two closed sets. -/
theorem field (K : Type*) [Field K] : (∀ I : Ideal K, I.IsPrime ↔ I = ⊥) ∧
    {A : Set (PrimeSpectrum K) | Closed A}.ncard = 2 := by
  refine ⟨fun I => ⟨fun h => (Ideal.eq_bot_or_top I).resolve_right h.ne_top,
    fun h => h ▸ Ideal.isPrime_bot⟩, ?_⟩
  rw [count_of_maximal fun P => ?_, Nat.card_unique, pow_one]
  rw [(Ideal.eq_bot_or_top P.asIdeal).resolve_right P.isPrime.ne_top]
  exact Ideal.bot_isMaximal

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/count-closed-sets`. There are `8`, `2` and `3`
closed sets. "Closed" is the property in the question, and it is the same as closed in the usual
topology on the prime ideals. The rest is the explanation: the three prime ideals of `ℤ/60`, none of
which contains another, and the product of the primes in a set as a witness against the others, so that
every set is closed; the one prime ideal of a field, with two closed sets; and in the third ring the
prime ideals `(0)` and `(5)`, where the closed sets are the empty set, `{(5)}` and the whole space. -/
theorem count_closed_sets :
    ({A : Set (PrimeSpectrum (ZMod 60)) | Closed A}.ncard = 8 ∧
      {A : Set (PrimeSpectrum ℚ) | Closed A}.ncard = 2 ∧
      {A : Set (PrimeSpectrum Integers.S) | Closed A}.ncard = 3) ∧
    (∀ (R : Type*) [CommRing R] (A : Set (PrimeSpectrum R)), Closed A ↔ IsClosed A) ∧
    -- the first ring
    ((∀ I : Ideal (ZMod 60), I.IsPrime ↔ I = Ideal.span {2} ∨ I = Ideal.span {3} ∨ I = Ideal.span {5}) ∧
      (∀ i j : Fin 3, (sixty i).asIdeal ≤ (sixty j).asIdeal → i = j) ∧
      (∀ (s : Finset (Fin 3)) (j : Fin 3),
        ∏ i ∈ s, ![(2 : ZMod 60), 3, 5] i ∈ (sixty j).asIdeal ↔ j ∈ s) ∧
      ∀ A : Set (PrimeSpectrum (ZMod 60)), Closed A) ∧
    -- every field
    (∀ (K : Type*) [Field K], (∀ I : Ideal K, I.IsPrime ↔ I = ⊥) ∧
      {A : Set (PrimeSpectrum K) | Closed A}.ncard = 2) ∧
    -- the third ring
    ((∀ q : ℚ, q ∈ Integers.S ↔ ¬ 5 ∣ q.den) ∧
      (∀ I : Ideal Integers.S, I.IsPrime ↔ I = ⊥ ∨ I = Ideal.span {5}) ∧
      ∀ A : Set (PrimeSpectrum Integers.S),
        Closed A ↔ A = ∅ ∨ A = {Integers.Q₅} ∨ A = Set.univ) := by
  have : Finite (PrimeSpectrum (ZMod 60)) := Finite.of_surjective sixty sixty_surjective
  have max60 : ∀ P : PrimeSpectrum (ZMod 60), P.asIdeal.IsMaximal := fun P => by
    obtain ⟨i, rfl⟩ := sixty_surjective P
    exact maximal_sixty (by fin_cases i <;> simp)
  refine ⟨⟨by rw [count_of_maximal max60, card_sixty]; norm_num, (field ℚ).2, ?_⟩,
    fun R _ A => closed_iff A,
    ⟨fun I => ⟨fun h => ?_, ?_⟩, fun _ _ => sixty_le, sixty_witness,
      fun A => closed_of_maximal max60 A.toFinite⟩,
    fun K _ => field K, fun _ => Iff.rfl, Integers.prime_iff, closed_S⟩
  · have hne : (∅ : Set (PrimeSpectrum Integers.S)) ≠ {Integers.Q₅} :=
      (Set.singleton_nonempty _).ne_empty.symm
    have hu : ({Integers.Q₅} : Set (PrimeSpectrum Integers.S)) ≠ Set.univ := fun h =>
      Integers.Q_ne.symm (h.symm ▸ Set.mem_univ Integers.Q₀ : Integers.Q₀ ∈ ({Integers.Q₅} : Set _))
    have he : (∅ : Set (PrimeSpectrum Integers.S)) ≠ Set.univ := fun h =>
      (h.symm ▸ Set.mem_univ Integers.Q₀ : Integers.Q₀ ∈ (∅ : Set _)).elim
    rw [show {A : Set (PrimeSpectrum Integers.S) | Closed A} = {∅, {Integers.Q₅}, Set.univ} from
      Set.ext closed_S]
    exact Set.ncard_eq_three.2 ⟨_, _, _, hne, he, hu, rfl⟩
  · obtain ⟨i, hi⟩ := sixty_surjective ⟨I, h⟩
    have hi : Ideal.span {![(2 : ZMod 60), 3, 5] i} = I := congrArg PrimeSpectrum.asIdeal hi
    rw [← hi]
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact (maximal_sixty (.inl rfl)).isPrime
    · exact (maximal_sixty (.inr (.inl rfl))).isPrime
    · exact (maximal_sixty (.inr (.inr rfl))).isPrime

/-! ### A point or an equation -/

/-- There is no prime ideal in which both elements lie. -/
def NoCommonZero {R : Type*} [CommRing R] (a b : R) : Prop :=
  ¬ ∃ P : PrimeSpectrum R, a ∈ P.asIdeal ∧ b ∈ P.asIdeal

/-- A combination equal to `1` excludes a common zero. -/
theorem noCommonZero_of_eq {R : Type*} [CommRing R] {a b : R} (r s : R) (h : r * a + s * b = 1) :
    NoCommonZero a b := fun ⟨P, ha, hb⟩ => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
  (h ▸ P.asIdeal.add_mem (P.asIdeal.mul_mem_left r ha) (P.asIdeal.mul_mem_left s hb)))

/-- A map to a field that sends both to `0` gives a common zero, its kernel. -/
theorem commonZero_of_map {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) {a b : R}
    (ha : φ a = 0) (hb : φ b = 0) : ¬ NoCommonZero a b := fun h =>
  h ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩, ha, hb⟩

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/no-common-zero`. The first, the fourth and the
fifth pair have no common zero among the prime ideals, and the other two have one. Then the three
combinations equal to `1`, and the two maps to fields that send both elements to `0`: `value p a f` is
`f(a)` modulo `p`. Last, the two general reasons. -/
theorem no_common_zero :
    (NoCommonZero (X : ℤ[X]) (X - 1) ∧
      ¬ NoCommonZero (2 : ℤ[X]) X ∧
      ¬ NoCommonZero (X ^ 2 + 1 : ℤ[X]) (X - 2) ∧
      NoCommonZero (2 * X + 1 : ℤ[X]) 2 ∧
      NoCommonZero (X ^ 2 + 1 : ℤ[X]) X) ∧
    ((X : ℤ[X]) - (X - 1) = 1 ∧ (2 * X + 1 : ℤ[X]) - 2 * X = 1 ∧
      (X ^ 2 + 1 : ℤ[X]) - X * X = 1) ∧
    ((∀ (p : ℕ) (a : ℤ) (f : ℤ[X]), value p a f = ((f.eval a : ℤ) : ZMod p)) ∧
      (value 2 0 2 = 0 ∧ value 2 0 X = 0) ∧
      (value 5 2 (X ^ 2 + 1) = 0 ∧ value 5 2 (X - 2) = 0)) ∧
    ((∀ (R : Type*) [CommRing R] (a b r s : R), r * a + s * b = 1 → NoCommonZero a b) ∧
      ∀ (R K : Type*) [CommRing R] [Field K] (φ : R →+* K), (RingHom.ker φ).IsPrime) := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_five
  have v1 : value 2 0 2 = 0 := value_eq_zero.2 (by simp)
  have v2 : value 2 0 X = 0 := value_eq_zero.2 (by simp)
  have v3 : value 5 2 (X ^ 2 + 1) = 0 := value_eq_zero.2 (by simp)
  have v4 : value 5 2 (X - 2) = 0 := value_eq_zero.2 (by simp)
  exact ⟨⟨noCommonZero_of_eq 1 (-1) (by ring), commonZero_of_map _ v1 v2, commonZero_of_map _ v3 v4,
      noCommonZero_of_eq 1 (-X) (by ring), noCommonZero_of_eq 1 (-X) (by ring)⟩,
    ⟨by ring, by ring, by ring⟩, ⟨fun _ _ _ => rfl, ⟨v1, v2⟩, v3, v4⟩,
    fun R _ a b r s => noCommonZero_of_eq r s, fun R K _ _ φ => RingHom.ker_isPrime φ⟩

/-- For some integer `n` in place of `X` both `f` and `g` are `0` modulo `p`. -/
def ZeroModulo (p : ℕ) (f g : ℤ[X]) : Prop := ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n

/-- `f` and `X - a` are both `0` modulo `p` for some integer exactly if `p` divides `f(a)`. -/
theorem zeroModulo_iff (p : ℕ) (f : ℤ[X]) (a : ℤ) : ZeroModulo p f (X - C a) ↔ (p : ℤ) ∣ f.eval a := by
  constructor
  · rintro ⟨n, hf, hg⟩
    rw [eval_sub, eval_X, eval_C] at hg
    exact (dvd_sub_right hf).1 (hg.trans (sub_dvd_eval_sub n a f))
  · exact fun h => ⟨a, h, by simp⟩

/-- Drill `dev.ring.spec.touching.what-odd-primes-know/where-they-meet`. In each row the two polynomials
have no common complex root, and the primes `p` for which both are `0` modulo `p` for some integer are
exactly `17`, exactly `7` and exactly `2`. Then the explanation: for every polynomial `f` and every
integer `a` these primes are the prime divisors of `f(a)`; the three values; and `f(a)` is a combination
of `f` and `X - a`, because `X - a` divides `f - f(a)`. -/
theorem where_they_meet :
    ((¬ ∃ z : ℂ, aeval z (X ^ 2 + 1 : ℤ[X]) = 0 ∧ aeval z (X - C 4 : ℤ[X]) = 0) ∧
      (¬ ∃ z : ℂ, aeval z (X ^ 2 + X + 1 : ℤ[X]) = 0 ∧ aeval z (X - C 2 : ℤ[X]) = 0) ∧
      ¬ ∃ z : ℂ, aeval z (X ^ 2 - 3 * X + 2 : ℤ[X]) = 0 ∧ aeval z (X - C 3 : ℤ[X]) = 0) ∧
    ((∀ p : ℕ, p.Prime → (ZeroModulo p (X ^ 2 + 1) (X - C 4) ↔ p = 17)) ∧
      (∀ p : ℕ, p.Prime → (ZeroModulo p (X ^ 2 + X + 1) (X - C 2) ↔ p = 7)) ∧
      ∀ p : ℕ, p.Prime → (ZeroModulo p (X ^ 2 - 3 * X + 2) (X - C 3) ↔ p = 2)) ∧
    (Nat.Prime 17 ∧ Nat.Prime 7 ∧ Nat.Prime 2) ∧
    (∀ (p : ℕ) (f : ℤ[X]) (a : ℤ), ZeroModulo p f (X - C a) ↔ (p : ℤ) ∣ f.eval a) ∧
    ((X ^ 2 + 1 : ℤ[X]).eval 4 = 17 ∧ (X ^ 2 + X + 1 : ℤ[X]).eval 2 = 7 ∧
      (X ^ 2 - 3 * X + 2 : ℤ[X]).eval 3 = 2) ∧
    (∀ (f : ℤ[X]) (a : ℤ), X - C a ∣ f - C (f.eval a) ∧
      ∃ h, C (f.eval a) = 1 * f + h * (X - C a)) := by
  have e1 : (X ^ 2 + 1 : ℤ[X]).eval 4 = 17 := by simp
  have e2 : (X ^ 2 + X + 1 : ℤ[X]).eval 2 = 7 := by simp
  have e3 : (X ^ 2 - 3 * X + 2 : ℤ[X]).eval 3 = 2 := by simp
  have row : ∀ (f : ℤ[X]) (a : ℤ) (q : ℕ), q.Prime → f.eval a = q → ∀ p : ℕ, p.Prime →
      (ZeroModulo p f (X - C a) ↔ p = q) := fun f a q hq h p hp => by
    rw [zeroModulo_iff, h, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨row _ 4 17 (by norm_num) e1, row _ 2 7 (by norm_num) e2,
    row _ 3 2 (by norm_num) e3⟩, by norm_num, zeroModulo_iff, ⟨e1, e2, e3⟩, fun f a => ?_⟩
  · rintro ⟨z, h1, h2⟩
    simp only [map_add, map_sub, map_pow, map_one, aeval_X, aeval_C] at h1 h2
    rw [sub_eq_zero.1 h2] at h1
    norm_num at h1
  · rintro ⟨z, h1, h2⟩
    simp only [map_add, map_sub, map_pow, map_one, aeval_X, aeval_C] at h1 h2
    rw [sub_eq_zero.1 h2] at h1
    norm_num at h1
  · rintro ⟨z, h1, h2⟩
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] at h1 h2
    rw [sub_eq_zero.1 h2] at h1
    norm_num at h1
  · have hd : X - C a ∣ f - C (f.eval a) := X_sub_C_dvd_sub_C_eval
    obtain ⟨h, hh⟩ := hd
    exact ⟨⟨h, hh⟩, -h, by linear_combination -hh⟩

end Arche.Drills.Items.WhatOddPrimesKnow
