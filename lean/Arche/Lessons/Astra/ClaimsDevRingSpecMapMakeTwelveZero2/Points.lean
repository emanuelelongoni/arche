import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Points
open PrimeSpectrum

/-- Label a point of Spec ℤ by the nonnegative generator of its ideal. -/
private lemma labelSpec (P : PrimeSpectrum ℤ) :
    ∃ n : ℕ, (n = 0 ∨ n.Prime) ∧ P.asIdeal = Ideal.span {(n : ℤ)} := by
  rcases Ideal.isPrime_int_iff.mp P.isPrime with h | ⟨p,hp,h⟩
  · exact ⟨0, Or.inl rfl, by simp [h]⟩
  exact ⟨p, Or.inr hp,h⟩

noncomputable def label (P : PrimeSpectrum ℤ) := (labelSpec P).choose

lemma good (P : PrimeSpectrum ℤ) : label P = 0 ∨ (label P).Prime :=
  (labelSpec P).choose_spec.1

lemma principal (P : PrimeSpectrum ℤ) : P.asIdeal = Ideal.span {(label P : ℤ)} :=
  (labelSpec P).choose_spec.2

lemma inj : Function.Injective label := by
  intro P Q h
  exact PrimeSpectrum.ext (by rw [principal, principal Q, h])

lemma get (n : ℕ) (hn : n = 0 ∨ n.Prime) : ∃ P, label P = n := by
  have hp : (Ideal.span {(n : ℤ)}).IsPrime := by
    rw [Ideal.isPrime_int_iff]
    rcases hn with rfl | h
    · left; simp
    exact .inr ⟨n,h,rfl⟩
  let P : PrimeSpectrum ℤ := ⟨_,hp⟩
  have eq : Ideal.span {(n : ℤ)} = Ideal.span {(label P : ℤ)} := principal P
  refine ⟨P,Nat.dvd_antisymm ?_ ?_⟩
  · rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← eq]
    exact Ideal.mem_span_singleton_self _
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, eq]
  exact Ideal.mem_span_singleton_self _

theorem residue (n : ℕ) (hn : n ≠ 0) :
    Nat.card (PrimeSpectrum (ZMod n)) = n.primeFactors.card := by
  let f := Int.castRingHom (ZMod n)
  have surj := ZMod.ringHom_surjective f
  have hit (P : PrimeSpectrum ℤ) :
      P ∈ Set.range (comap f) ↔ label P ∣ n := by
    rw [range_comap_of_surjective _ _ surj, mem_zeroLocus, principal]
    have ker : RingHom.ker f = Ideal.span {(n : ℤ)} := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd x n
    rw [ker]
    change Ideal.span {(n : ℤ)} ≤ Ideal.span {(label P : ℤ)} ↔ _
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  have eq : Set.range (label ∘ comap f) = (n.primeFactors : Set ℕ) := by
    rw [Set.range_comp]
    ext p
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    constructor
    · rintro ⟨P,h,rfl⟩
      have dvd := (hit P).mp h
      exact ⟨(good P).resolve_left (by intro e; rw [e,zero_dvd_iff] at dvd; contradiction),dvd,hn⟩
    rintro ⟨hp,hd,-⟩
    obtain ⟨P,rfl⟩ := get p (.inr hp)
    exact ⟨P,(hit P).mpr hd,rfl⟩
  rw [← Set.ncard_range_of_injective (inj.comp (comap_injective_of_surjective f surj)),
    eq, Set.ncard_coe_finset]

def denominators : Submonoid ℤ where
  carrier := {z | ¬ 2 ∣ z ∧ ¬ 3 ∣ z}
  one_mem' := by decide
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨fun h => ((show Prime (2 : ℤ) by norm_num).dvd_or_dvd h).elim ha hb,
      fun h => ((show Prime (3 : ℤ) by norm_num).dvd_or_dvd h).elim ha' hb'⟩

theorem local_labels :
    Set.range (label ∘ comap (algebraMap ℤ (Localization denominators))) =
      ({0,2,3} : Set ℕ) := by
  rw [Set.range_comp, localization_comap_range _ denominators]
  have hit (P : PrimeSpectrum ℤ) :
      Disjoint (denominators : Set ℤ) (P.asIdeal : Set ℤ) ↔
        label P = 0 ∨ label P = 2 ∨ label P = 3 := by
    rw [principal, Set.disjoint_left]
    constructor
    · intro h
      rcases good P with hz | hp
      · exact .inl hz
      right
      by_contra! hn
      have na : ¬ 2 ∣ (label P : ℤ) := by
        exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Ne.symm hn.1)
      have nb : ¬ 3 ∣ (label P : ℤ) := by
        exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Ne.symm hn.2)
      exact h (a := (label P : ℤ)) ⟨na,nb⟩ (Ideal.mem_span_singleton_self _)
    rintro cases z ⟨na,nb⟩ hz
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hz
    rcases cases with h | h | h
    · rw [h, Nat.cast_zero, zero_dvd_iff] at hz
      exact na (hz ▸ dvd_zero _)
    · apply na; simpa [h] using hz
    · apply nb; simpa [h] using hz
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq, hit, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P,h,rfl⟩; exact h
  intro h
  have hn : n = 0 ∨ n.Prime := by
    rcases h with rfl | rfl | rfl <;> decide
  obtain ⟨P,rfl⟩ := get n hn
  exact ⟨P,h,rfl⟩

theorem count_the_points :
    Nat.card (PrimeSpectrum (ZMod 30)) = 3 ∧
    Nat.card (PrimeSpectrum (ZMod 64)) = 1 ∧
    Nat.card (PrimeSpectrum (Localization denominators)) = 3 ∧
    Nat.card (PrimeSpectrum ℚ) = 1 := by
  refine ⟨?_,?_,?_,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩⟩
  · rw [residue _ (by decide), show 30 = 2*3*5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors, (show Nat.Prime 5 by decide).primeFactors]
    decide
  · rw [residue _ (by decide), show 64 = 2^6 by decide,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Finset.card_singleton]
  · rw [← Set.ncard_range_of_injective
      (inj.comp (localization_comap_injective (Localization denominators) denominators)),
      local_labels, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Points
