import Arche.Lessons.Next.N1Circle.Kaplansky
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Tactic

/-!
# Nagata's criterion: inverting prime elements repairs nothing
-/

namespace Arche.Lessons.Next.N1Circle.Nagata

open Kaplansky

section Cancel

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Step 1, the cancelling: primes that do not divide `a` can be cancelled in `p₁ ⋯ pₙ b = a c`. -/
theorem cancel_one_side {a : R} (s : Multiset R) (hs : ∀ p ∈ s, Prime p ∧ ¬ p ∣ a) {b c : R}
    (h : s.prod * b = a * c) : a ∣ b := by
  induction s using Multiset.induction_on generalizing c with
  | empty => exact ⟨c, by simpa using h⟩
  | cons p s ih =>
    obtain ⟨⟨hp, hpa⟩, hs⟩ := Multiset.forall_mem_cons.1 hs
    rw [Multiset.prod_cons] at h
    have hd : p ∣ a * c := ⟨s.prod * b, by rw [← h]; ring⟩
    obtain ⟨c', rfl⟩ := (hp.dvd_or_dvd hd).resolve_left hpa
    exact ih hs (c := c') (mul_left_cancel₀ hp.ne_zero (by linear_combination h))

/-- Step 2, the cancelling: each prime in `p₁ ⋯ pₙ a = b c` divides `b` or `c`. After all are
cancelled, `a = b' c'` with `b = b' r` and `c = c' t`, where `r t = p₁ ⋯ pₙ`. -/
theorem cancel_two_sides {a : R} (s : Multiset R) (hs : ∀ p ∈ s, Prime p) {b c : R}
    (h : s.prod * a = b * c) :
    ∃ b' c' r t : R, a = b' * c' ∧ b = b' * r ∧ c = c' * t ∧ r * t = s.prod := by
  induction s using Multiset.induction_on generalizing b c with
  | empty => exact ⟨b, c, 1, 1, by simpa using h, by simp, by simp, by simp⟩
  | cons p s ih =>
    obtain ⟨hp, hs⟩ := Multiset.forall_mem_cons.1 hs
    rw [Multiset.prod_cons] at h
    have hd : p ∣ b * c := ⟨s.prod * a, by rw [← h]; ring⟩
    rcases hp.dvd_or_dvd hd with ⟨b₁, rfl⟩ | ⟨c₁, rfl⟩
    · obtain ⟨b', c', r, t, h1, rfl, rfl, h4⟩ :=
        ih hs (b := b₁) (c := c) (mul_left_cancel₀ hp.ne_zero (by linear_combination h))
      exact ⟨b', c', p * r, t, h1, by ring, rfl, by rw [Multiset.prod_cons, ← h4]; ring⟩
    · obtain ⟨b', c', r, t, h1, rfl, rfl, h4⟩ :=
        ih hs (b := b) (c := c₁) (mul_left_cancel₀ hp.ne_zero (by linear_combination h))
      exact ⟨b', c', r, p * t, h1, rfl, by ring, by rw [Multiset.prod_cons, ← h4]; ring⟩

end Cancel

section Main

variable {R : Type*} [CommRing R] [IsDomain R] (M : Submonoid R)
  (hM : ∀ m ∈ M, IsPrimeProduct m) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

include M hM

theorem map_injective : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S
    (le_nonZeroDivisors_of_noZeroDivisors fun h0 => (hM 0 h0).ne_zero rfl)

/-- Step 1: if `a` divides `b` in `M⁻¹R`, then `a` divides `b` in `R`. -/
theorem step1 {a : R} (ha : ∀ m ∈ M, ∀ p, Prime p → p ∣ m → ¬ p ∣ a) {b : R}
    (h : algebraMap R S a ∣ algebraMap R S b) : a ∣ b := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨c, ⟨m, hm⟩, rfl⟩ := IsLocalization.exists_mk'_eq M y
  -- `m b = a c`
  have e : m * b = a * c := by
    apply map_injective M hM S
    have := IsLocalization.mk'_spec S c (⟨m, hm⟩ : M)
    rw [map_mul, map_mul, hy, ← this]
    ring
  obtain ⟨v, s, hv, hs, rfl⟩ := hM m hm
  obtain ⟨v', hv'⟩ := hv.exists_left_inv
  refine cancel_one_side s (fun p hp => ⟨hs p hp, ha _ hm p (hs p hp) ?_⟩) (c := v' * c) ?_
  · exact (Multiset.dvd_prod hp).mul_left v
  · linear_combination v' * e - s.prod * b * hv'

/-- Step 2: in `M⁻¹R` the element `a` is irreducible. -/
theorem step2 {a : R} (hirr : Irreducible a)
    (ha : ∀ m ∈ M, ∀ p, Prime p → p ∣ m → ¬ p ∣ a) : Irreducible (algebraMap R S a) := by
  constructor
  · -- a unit would divide `1` in `R`
    intro hu
    have : a ∣ 1 := step1 M hM S ha (by rw [map_one]; exact hu.dvd)
    exact hirr.not_isUnit (isUnit_of_dvd_one this)
  · intro x y hxy
    obtain ⟨b, m, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨c, n, rfl⟩ := IsLocalization.exists_mk'_eq M y
    have hb := IsLocalization.mk'_spec S b m
    have hc := IsLocalization.mk'_spec S c n
    -- `m n a = b c`
    have e : (m * n : R) * a = b * c := by
      apply map_injective M hM S
      rw [map_mul, map_mul, map_mul, hxy, ← hb, ← hc]
      ring
    obtain ⟨v, s, hv, hs, hmn⟩ := hM (m * n) (M.mul_mem m.2 n.2)
    obtain ⟨b', c', r, t, h1, rfl, rfl, h4⟩ :=
      cancel_two_sides s hs (a := v * a) (b := b) (c := c) (by rw [← e, hmn]; ring)
    -- `r` and `t` divide `m n`, so they are units in `M⁻¹R`
    have hmnu : IsUnit (algebraMap R S (m * n : R)) :=
      IsLocalization.map_units S (⟨m * n, M.mul_mem m.2 n.2⟩ : M)
    have hr : IsUnit (algebraMap R S r) :=
      isUnit_of_dvd_unit (map_dvd _ ⟨v * t, by rw [hmn, ← h4]; ring⟩) hmnu
    have ht : IsUnit (algebraMap R S t) :=
      isUnit_of_dvd_unit (map_dvd _ ⟨v * r, by rw [hmn, ← h4]; ring⟩) hmnu
    -- `a` is irreducible in `R`, so `b'` or `c'` is a unit
    have hirr' : Irreducible (v * a) := (associated_unit_mul_left a v hv).symm.irreducible hirr
    rcases hirr'.isUnit_or_isUnit h1 with hu | hu
    · left
      refine isUnit_of_mul_isUnit_left (y := algebraMap R S m) ?_
      rw [hb, map_mul]
      exact (hu.map _).mul hr
    · right
      refine isUnit_of_mul_isUnit_left (y := algebraMap R S n) ?_
      rw [hc, map_mul]
      exact (hu.map _).mul ht

/-- Step 3: the element `a` is prime in `R`. -/
theorem step3 [UniqueFactorizationMonoid S] {a : R} (hirr : Irreducible a)
    (ha : ∀ m ∈ M, ∀ p, Prime p → p ∣ m → ¬ p ∣ a) : Prime a := by
  have hp : Prime (algebraMap R S a) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.1 (step2 M hM S hirr ha)
  refine ⟨hirr.ne_zero, hirr.not_isUnit, fun x y h => ?_⟩
  have h' : algebraMap R S a ∣ algebraMap R S x * algebraMap R S y := by
    rw [← map_mul]; exact map_dvd _ h
  exact (hp.dvd_or_dvd h').imp (step1 M hM S ha) (step1 M hM S ha)

end Main

/-- `ring.factors.nagata.proof`. Let every nonzero nonunit of the domain `R` be a product of
irreducible elements, and let every element of `M` be a unit times a product of prime elements. If
`M⁻¹R` has unique factorisation, then so has `R`. -/
theorem nagata (R : Type*) [CommRing R] [IsDomain R]
    (hf : ∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a)
    (M : Submonoid R)
    (hM : ∀ m ∈ M, ∃ (u : R) (s : Multiset R), IsUnit u ∧ (∀ p ∈ s, Prime p) ∧ m = u * s.prod)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (hS : UniqueFactorizationMonoid S) : UniqueFactorizationMonoid R := by
  refine unique_of_prime hf fun a hirr => ?_
  by_cases h : ∃ m ∈ M, ∃ p, Prime p ∧ p ∣ m ∧ p ∣ a
  · -- `a` is associated to a prime factor of an element of `M`
    obtain ⟨-, -, p, hp, -, hpa⟩ := h
    exact (hp.irreducible.associated_of_dvd hirr hpa).prime hp
  · push Not at h
    exact step3 M hM S hirr h

end Arche.Lessons.Next.N1Circle.Nagata
