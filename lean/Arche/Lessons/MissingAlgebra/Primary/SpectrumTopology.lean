import Arche.Lessons.Rings.Spectrum
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic

/-! # The spectrum as a space (`ring.primary.spectrum-topology.proof`) -/

namespace Arche.Lessons.MissingAlgebra.Primary.SpectrumTopology

open PrimeSpectrum RingSpectrum

variable {R : Type*} [CommRing R]

/-- A closed set is irreducible if it is not empty and not the union of two smaller closed sets. -/
def IrreducibleClosed (Z : Set (PrimeSpectrum R)) : Prop :=
  IsClosed Z ∧ Z.Nonempty ∧ ∀ A B : Set (PrimeSpectrum R), IsClosed A → IsClosed B →
    A ⊂ Z → B ⊂ Z → Z ≠ A ∪ B

lemma mem_D {a : R} {P : PrimeSpectrum R} : P ∈ D a ↔ a ∉ P.asIdeal := Iff.rfl

/-- Every open set is a union of sets `D a`. -/
lemma exists_D {U : Set (PrimeSpectrum R)} (hU : IsOpen U) {P : PrimeSpectrum R} (hP : P ∈ U) :
    ∃ a, P ∈ D a ∧ D a ⊆ U := by
  obtain ⟨s, hs⟩ := (isOpen_iff U).1 hU
  have h : ¬ s ⊆ P.asIdeal := fun h => by
    have : P ∈ Uᶜ := hs ▸ h
    exact this hP
  obtain ⟨a, ha, haP⟩ := Set.not_subset.1 h
  refine ⟨a, haP, fun Q hQ => ?_⟩
  by_contra hQU
  have : Q ∈ zeroLocus s := hs ▸ hQU
  exact hQ (this ha)

/-- Step 1. If the sets `D (a i)` cover the spectrum, then `1` is a finite sum `∑ rᵢ aᵢ`, so
finitely many of them cover it. -/
theorem finite_cover_D {ι : Type*} (a : ι → R) (h : ∀ P : PrimeSpectrum R, ∃ i, P ∈ D (a i)) :
    ∃ J : Finset ι, ∀ P : PrimeSpectrum R, ∃ i ∈ J, P ∈ D (a i) := by
  have htop : Ideal.span (Set.range a) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨i, hi⟩ := h ⟨M, hM.isPrime⟩
    exact hi (hle (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨r, hr⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1
    ((Ideal.eq_top_iff_one _).1 htop)
  refine ⟨r.support, fun P => ?_⟩
  by_contra! hP
  refine (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top (hr ▸ ?_)
  exact Ideal.sum_mem _ fun i hi => P.asIdeal.mul_mem_left _ (not_not.1 (hP i hi))

/-- Step 1. The spectrum is quasi-compact. -/
theorem quasiCompact {ι : Type*} (U : ι → Set (PrimeSpectrum R)) (hU : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = Set.univ) : ∃ J : Finset ι, ⋃ i ∈ J, U i = Set.univ := by
  classical
  have h : ∀ P : PrimeSpectrum R, ∃ i a, P ∈ D a ∧ D a ⊆ U i := fun P => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ P)
    exact ⟨i, exists_D (hU i) hi⟩
  choose i a hPa hsub using h
  obtain ⟨J, hJ⟩ := finite_cover_D a fun P => ⟨P, hPa P⟩
  refine ⟨J.image i, Set.eq_univ_of_forall fun P => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := hJ P
  exact Set.mem_iUnion₂.2 ⟨i Q, Finset.mem_image_of_mem i hQ, hsub Q hPQ⟩

/-- The closure of the point `P` is the smallest `V(J)` with `J ⊆ P`, which is `V(P)`. -/
theorem closure_point (P : PrimeSpectrum R) : closure {P} = zeroLocus (P.asIdeal : Set R) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.singleton_subset_iff.2 (Set.Subset.refl _)) (isClosed_zeroLocus _)
  · intro Q hQ
    obtain ⟨J, hJ⟩ := (isClosed_iff_zeroLocus _).1 (isClosed_closure (s := {P}))
    have hP : P ∈ zeroLocus J := hJ ▸ subset_closure rfl
    rw [hJ]
    exact fun x hx => hQ (hP hx)

/-- Step 2. The intersection `P` of the prime ideals in an irreducible closed set `Z` is prime, and
`Z = V(P)`. -/
theorem generic {Z : Set (PrimeSpectrum R)} (hZ : IrreducibleClosed Z) :
    (⨅ Q ∈ Z, Q.asIdeal).IsPrime ∧ Z = zeroLocus ((⨅ Q ∈ Z, Q.asIdeal : Ideal R) : Set R) := by
  obtain ⟨hcl, ⟨Q₀, hQ₀⟩, hirr⟩ := hZ
  have hmem : ∀ x, x ∈ (⨅ Q ∈ Z, Q.asIdeal) ↔ ∀ Q ∈ Z, x ∈ Q.asIdeal := fun x => by
    simp only [Submodule.mem_iInf]
  -- if `V(a)` contains no point outside, `a` lies in all ideals of `Z`
  have key : ∀ a, Z = Z ∩ zeroLocus {a} → a ∈ (⨅ Q ∈ Z, Q.asIdeal) := fun a h =>
    (hmem a).2 fun Q hQ => by
      rw [h] at hQ
      exact hQ.2 rfl
  refine ⟨⟨fun h => ?_, fun {a b} hab => ?_⟩, ?_⟩
  · exact (Ideal.ne_top_iff_one _).1 Q₀.isPrime.ne_top ((hmem 1).1 (h ▸ Submodule.mem_top) Q₀ hQ₀)
  · have hun : Z = Z ∩ zeroLocus {a} ∪ Z ∩ zeroLocus {b} := by
      apply Set.Subset.antisymm
      · intro Q hQ
        rcases Q.isPrime.mem_or_mem ((hmem _).1 hab Q hQ) with h | h
        · exact Or.inl ⟨hQ, Set.singleton_subset_iff.2 h⟩
        · exact Or.inr ⟨hQ, Set.singleton_subset_iff.2 h⟩
      · exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
    by_contra! hcon
    exact hirr _ _ (hcl.inter (isClosed_zeroLocus _)) (hcl.inter (isClosed_zeroLocus _))
      (Set.inter_subset_left.ssubset_of_ne fun e => hcon.1 (key a e.symm))
      (Set.inter_subset_left.ssubset_of_ne fun e => hcon.2 (key b e.symm)) hun
  · obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus _).1 hcl
    apply Set.Subset.antisymm
    · exact fun Q hQ x hx => (hmem x).1 hx Q hQ
    · intro Q hQ
      rw [hI]
      refine fun x hx => hQ ((hmem x).2 fun Q' hQ' => ?_)
      rw [hI] at hQ'
      exact hQ' hx

/-- Step 3. An idempotent is determined by the set `D e`. -/
theorem idempotent_le {e f : R} (he : e ^ 2 = e) (hf : f ^ 2 = f) (h : D e = D f) : e = e * f := by
  have hP : ∀ P : Ideal R, P.IsPrime → e * (1 - f) ∈ P := fun P hP => by
    by_cases h1 : e ∈ P
    · exact P.mul_mem_right _ h1
    · have h2 : f ∉ P := by
        have : (⟨P, hP⟩ : PrimeSpectrum R) ∈ D f := h ▸ h1
        exact this
      have h3 : f * (1 - f) ∈ P := by
        rw [show f * (1 - f) = 0 by linear_combination -hf]
        exact P.zero_mem
      exact P.mul_mem_left e ((hP.mem_or_mem h3).resolve_left h2)
  obtain ⟨n, hn⟩ := nilpotent_iff_mem_prime.2 hP
  have hid : IsIdempotentElem (e * (1 - f)) := by
    change e * (1 - f) * (e * (1 - f)) = e * (1 - f)
    linear_combination (1 - f) ^ 2 * he + e * hf
  have h0 : e * (1 - f) = 0 := by
    have := hid.pow_succ_eq n
    rw [← this, pow_succ, hn, zero_mul]
  linear_combination h0

/-- `ring.primary.spectrum-topology.proof`. The spectrum is quasi-compact; every irreducible closed
set is the closure of exactly one point, the intersection of its prime ideals; and `e ↦ D e` is a
bijection from the idempotents to the open and closed subsets. -/
theorem spectrumTopology (R : Type*) [CommRing R] :
    (∀ (ι : Type*) (U : ι → Set (PrimeSpectrum R)), (∀ i, IsOpen (U i)) → ⋃ i, U i = Set.univ →
      ∃ J : Finset ι, ⋃ i ∈ J, U i = Set.univ) ∧
    (∀ Z : Set (PrimeSpectrum R), IrreducibleClosed Z →
      (∃! P : PrimeSpectrum R, Z = closure {P}) ∧
      ∃ P : PrimeSpectrum R, P.asIdeal = (⨅ Q ∈ Z, Q.asIdeal) ∧ Z = closure {P} ∧
        Z = zeroLocus (P.asIdeal : Set R)) ∧
    Set.BijOn (fun e : R => {P : PrimeSpectrum R | e ∉ P.asIdeal}) {e | e ^ 2 = e}
      {U | IsClopen U} := by
  refine ⟨fun ι U hU hc => quasiCompact U hU hc, fun Z hZ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hp, hV⟩ := generic hZ
    let P : PrimeSpectrum R := ⟨_, hp⟩
    have hcl : Z = closure {P} := hV.trans (closure_point P).symm
    refine ⟨⟨P, hcl, fun P' hP' => ?_⟩, P, rfl, hcl, hV⟩
    -- `P ∈ V(P')` and `P' ∈ V(P)`
    have h1 : P ∈ closure {P'} := hP' ▸ hcl ▸ subset_closure rfl
    have h2 : P' ∈ closure {P} := hcl ▸ hP' ▸ subset_closure rfl
    rw [closure_point] at h1 h2
    exact PrimeSpectrum.ext (le_antisymm h1 h2)
  · exact fun e he => (partition e (by rw [← pow_two]; exact he)).2.1
  · intro e he f hf h
    have h1 := idempotent_le he hf h
    have h2 := idempotent_le hf he h.symm
    exact h1.trans ((mul_comm e f).trans h2.symm)
  · intro U hU
    obtain ⟨e, he, hD, -⟩ := realise U hU
    exact ⟨e, by rw [Set.mem_ofPred_eq, pow_two, he], hD⟩

end Arche.Lessons.MissingAlgebra.Primary.SpectrumTopology
