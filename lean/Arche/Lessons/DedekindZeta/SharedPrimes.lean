import Arche.Lessons.DedekindZeta.Euler

/-! The Euler product of `ζ_K` collected over the prime numbers: an auxiliary form of
`nt.dedekind-zeta.euler` that the cyclotomic and quadratic certificates share. -/

namespace Arche.Lessons.DedekindZeta.SharedPrimes
open NumberField Ideal IsDedekindDomain
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- The prime ideals above `p`. -/
abbrev Over (p : ℕ) : Set (Ideal (𝓞 K)) := primesOver (span {(p : ℤ)}) (𝓞 K)

/-- The factor of `ζ_K(s)` that belongs to the prime number `p`. -/
def localFactor (p : ℕ) (s : ℂ) : ℂ :=
  ∏ᶠ P ∈ Over K p, (1 - (absNorm P : ℂ) ^ (-s))⁻¹

lemma bot_ne {p : ℕ} (hp : p.Prime) : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero

lemma maximal {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsMaximal :=
  ((span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp)).isMaximal (bot_ne hp)

lemma over_finite {p : ℕ} (hp : p.Prime) : (Over K p).Finite :=
  have := maximal hp
  primesOver_finite _ _

omit [NumberField K] in
variable {K} in
lemma prime_unique {p q : ℕ} {P : Ideal (𝓞 K)}
    (h : P ∈ Over K p) (h' : P ∈ Over K q) : p = q := by
  have e : span {(p : ℤ)} = span {(q : ℤ)} := h.2.over.trans h'.2.over.symm
  have := Int.natAbs_eq_iff_associated.mpr (span_singleton_eq_span_singleton.mp e)
  simpa using this

omit [NumberField K] in
variable {K} in
lemma prime_exists (P : HeightOneSpectrum (𝓞 K)) : ∃ p : Nat.Primes, P.asIdeal ∈ Over K p := by
  have pr := P.isPrime
  have ne : P.asIdeal.under ℤ ≠ ⊥ := IsIntegral.under_ne_bot _ P.ne_bot
  have hu : (P.asIdeal.under ℤ).IsPrime := inferInstance
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (P.asIdeal.under ℤ)).principal
  have ha' : P.asIdeal.under ℤ = span {((a.natAbs : ℕ) : ℤ)} := by
    rw [ha]; exact (Int.span_natAbs a).symm
  have h0 : a.natAbs ≠ 0 := by
    intro h; rw [h] at ha'; exact ne (by simpa using ha')
  refine ⟨⟨a.natAbs, ?_⟩, pr, ⟨ha'.symm⟩⟩
  rw [ha', span_singleton_prime (by exact_mod_cast h0)] at hu
  exact Nat.prime_iff_prime_int.mpr hu

/-- Collect the factors of the Euler product that belong to one prime number. -/
theorem collect {s a : ℂ} (H : HasProd (fun P : HeightOneSpectrum (𝓞 K) =>
    (1 - (absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) a) :
    HasProd (fun p : Nat.Primes => localFactor K p s) a := by
  let e : (Σ p : Nat.Primes, Over K p) ≃ HeightOneSpectrum (𝓞 K) :=
    Equiv.ofBijective (fun x => ⟨x.2.1, x.2.2.1, ne_bot_of_mem_primesOver (bot_ne x.1.2) x.2.2⟩) (by
      constructor
      · rintro ⟨p, P, hP⟩ ⟨q, Q, hQ⟩ h
        have h : P = Q := congrArg HeightOneSpectrum.asIdeal h
        subst h
        obtain rfl : p = q := Subtype.ext (prime_unique hP hQ)
        rfl
      · intro P
        obtain ⟨p, hp⟩ := prime_exists P
        exact ⟨⟨p, P.asIdeal, hp⟩, rfl⟩)
  refine (e.hasProd_iff.mpr H).sigma fun p => ?_
  let _ : Fintype (Over K p) := (over_finite K p.2).fintype
  have := hasProd_fintype (fun P : Over K p => (1 - (absNorm P.1 : ℂ) ^ (-s))⁻¹)
  rw [← finprod_eq_prod_of_fintype,
    finprod_set_coe_eq_finprod_mem (f := fun P : Ideal (𝓞 K) => (1 - (absNorm P : ℂ) ^ (-s))⁻¹)] at this
  exact this

/-- The Euler product over the prime numbers. -/
theorem hasProd_primes {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => localFactor K p s) (dedekindZeta K s) :=
  collect K ((Euler.euler K).2.1 s hs).1

/-- If all primes above `p` have the norm `N`, the factor is a power. -/
lemma localFactor_const {p : ℕ} (hp : p.Prime) {N : ℕ} (h : ∀ P ∈ Over K p, absNorm P = N) (s : ℂ) :
    localFactor K p s = ((1 - (N : ℂ) ^ (-s))⁻¹) ^ (Over K p).ncard := by
  rw [localFactor, finprod_mem_congr rfl (g := fun _ => (1 - (N : ℂ) ^ (-s))⁻¹)
    (fun P hP => by rw [h P hP]), finprod_mem_eq_finite_toFinset_prod _ (over_finite K hp),
    Finset.prod_const, Set.ncard_eq_toFinset_card _ (over_finite K hp)]
end
end Arche.Lessons.DedekindZeta.SharedPrimes
