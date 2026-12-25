import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Kaplansky's criterion: unique factorisation seen from prime ideals
-/

namespace Arche.Lessons.Next.N1Circle.Kaplansky

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The products `u p₁ ⋯ pₙ` with a unit `u`, `n ≥ 0` and prime elements `pᵢ`. -/
def IsPrimeProduct (x : R) : Prop :=
  ∃ (u : R) (s : Multiset R), IsUnit u ∧ (∀ p ∈ s, Prime p) ∧ x = u * s.prod

/-- The set `S` of Step 2 is multiplicative and contains `1`. -/
def primeProducts (R : Type*) [CommRing R] : Submonoid R where
  carrier := {x | IsPrimeProduct x}
  one_mem' := ⟨1, 0, isUnit_one, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, s, hu, hs, rfl⟩ ⟨v, t, hv, ht, rfl⟩
    refine ⟨u * v, s + t, hu.mul hv, fun p hp => ?_, ?_⟩
    · exact (Multiset.mem_add.1 hp).elim (hs p) (ht p)
    · rw [Multiset.prod_add]; ring

omit [IsDomain R] in
theorem IsPrimeProduct.cons {p x : R} (hp : Prime p) (hx : IsPrimeProduct x) :
    IsPrimeProduct (p * x) := by
  obtain ⟨u, s, hu, hs, rfl⟩ := hx
  refine ⟨u, p ::ₘ s, hu, by simpa using ⟨hp, hs⟩, ?_⟩
  rw [Multiset.prod_cons]; ring

theorem IsPrimeProduct.ne_zero {x : R} (hx : IsPrimeProduct x) : x ≠ 0 := by
  obtain ⟨u, s, hu, hs, rfl⟩ := hx
  exact mul_ne_zero hu.ne_zero (Multiset.prod_ne_zero fun h => (hs 0 h).ne_zero rfl)

/-- A domain with factorisations in which irreducible elements are prime is a unique
factorisation domain (`ring.factors.factor-criteria`, which the prose cites). -/
theorem unique_of_prime
    (hf : ∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a)
    (hp : ∀ q : R, Irreducible q → Prime q) : UniqueFactorizationMonoid R := by
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_
  by_cases hu : IsUnit a
  · exact ⟨0, by simp, by simpa using (associated_one_iff_isUnit.2 hu).symm⟩
  · obtain ⟨s, hs, rfl⟩ := hf a ha hu
    exact ⟨s, fun q hq => hp q (hs q hq), Associated.refl _⟩

omit [IsDomain R] in
/-- Step 1: if factorisation is unique, a prime ideal other than `0` contains a prime element. -/
theorem step1 [UniqueFactorizationMonoid R] (P : Ideal R) (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ p ∈ P, Prime p := by
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨s, hs, hsa⟩ := WfDvdMonoid.exists_factors a ha
  have hsP : s.prod ∈ P := by
    obtain ⟨u, hu⟩ := hsa.symm
    exact hu ▸ P.mul_mem_right _ haP
  obtain ⟨q, hq, hqP⟩ := (hP.multiset_prod_mem_iff_exists_mem s).1 hsP
  exact ⟨q, hqP, UniqueFactorizationMonoid.irreducible_iff_prime.1 (hs q hq)⟩

/-- Step 2: if `ab ∈ S`, then `a ∈ S` and `b ∈ S`. By induction on the number of primes. -/
theorem step2 {a b : R} (h : IsPrimeProduct (a * b)) : IsPrimeProduct a ∧ IsPrimeProduct b := by
  obtain ⟨u, s, hu, hs, h⟩ := h
  induction s using Multiset.induction_on generalizing a b with
  | empty =>
    have hab : IsUnit (a * b) := by rw [h]; simpa using hu
    exact ⟨⟨a, 0, isUnit_of_mul_isUnit_left hab, by simp, by simp⟩,
      ⟨b, 0, isUnit_of_mul_isUnit_right hab, by simp, by simp⟩⟩
  | cons p s ih =>
    have hp : Prime p := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, Prime q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons] at h
    have hd : p ∣ a * b := ⟨u * s.prod, by rw [h]; ring⟩
    rcases hp.dvd_or_dvd hd with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have e : a' * b = u * s.prod := mul_left_cancel₀ hp.ne_zero (by linear_combination h)
      obtain ⟨h1, h2⟩ := ih hs' e
      exact ⟨h1.cons hp, h2⟩
    · have e : a * b' = u * s.prod := mul_left_cancel₀ hp.ne_zero (by linear_combination h)
      obtain ⟨h1, h2⟩ := ih hs' e
      exact ⟨h1, h2.cons hp⟩

/-- Step 3: if every prime ideal other than `0` contains a prime element, every `a ≠ 0` is in
`S`. -/
theorem step3 (H : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃ p ∈ P, Prime p) {a : R} (ha : a ≠ 0) :
    IsPrimeProduct a := by
  by_contra haS
  -- no multiple of `a` lies in `S`
  have hd : Disjoint (Ideal.span {a} : Set R) (primeProducts R) := by
    rw [Set.disjoint_left]
    intro x hx hxS
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    exact haS (step2 hxS).1
  obtain ⟨P, hP, haP, hPS⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  have haP' : a ∈ P := haP (Ideal.mem_span_singleton_self a)
  obtain ⟨p, hpP, hp⟩ := H P hP (by rintro rfl; exact ha haP')
  exact Set.disjoint_left.1 hPS hpP ⟨1, {p}, isUnit_one, by simpa using hp, by simp⟩

omit [IsDomain R] in
/-- A nonunit in `S` is a product of prime elements alone. -/
theorem IsPrimeProduct.factors {a : R} (h : IsPrimeProduct a) (ha : ¬ IsUnit a) :
    ∃ s : Multiset R, s ≠ 0 ∧ (∀ p ∈ s, Prime p) ∧ s.prod = a := by
  obtain ⟨u, s, hu, hs, rfl⟩ := h
  induction s using Multiset.induction_on with
  | empty => exact absurd (by simpa using hu) ha
  | cons p s _ =>
    obtain ⟨hp, hs⟩ := Multiset.forall_mem_cons.1 hs
    refine ⟨(u * p) ::ₘ s, Multiset.cons_ne_zero,
      Multiset.forall_mem_cons.2 ⟨?_, hs⟩, by simp [mul_assoc]⟩
    exact (associated_unit_mul_left p u hu).symm.prime hp

/-- Step 4: in this case factorisation is unique. -/
theorem step4 (H : ∀ a : R, a ≠ 0 → IsPrimeProduct a) : UniqueFactorizationMonoid R := by
  refine unique_of_prime (fun a ha hu => ?_) fun q hq => ?_
  · obtain ⟨s, -, hs, h⟩ := (H a ha).factors hu
    exact ⟨s, fun p hp => (hs p hp).irreducible, h⟩
  · -- `q` is a product of primes and does not split
    obtain ⟨s, h0, hs, h⟩ := (H q hq.ne_zero).factors hq.not_isUnit
    obtain ⟨p, hps⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hps
    have hp : Prime p := hs p hps
    rw [Multiset.prod_cons] at h
    have ht : IsUnit t.prod := (hq.isUnit_or_isUnit h.symm).resolve_left hp.not_isUnit
    rw [← h]
    exact (associated_mul_unit_right p t.prod ht).prime hp

/-- `ring.factors.kaplansky.proof`: an integral domain is a unique factorisation domain if and only
if every prime ideal other than `0` contains a prime element. -/
theorem kaplansky (R : Type*) [CommRing R] [IsDomain R] :
    UniqueFactorizationMonoid R ↔ ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃ p ∈ P, Prime p :=
  ⟨fun _ => step1, fun H => step4 fun _ ha => step3 H ha⟩

end Arche.Lessons.Next.N1Circle.Kaplansky
