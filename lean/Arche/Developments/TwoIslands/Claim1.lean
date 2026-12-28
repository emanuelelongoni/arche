import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoIslands.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.spec.pieces.two-islands`, stated in the section "What two
islands should mean". `PrimeSpectrum R` is the set of all prime ideals of `R` with its usual topology.
-/

/-- The set of the prime ideals that contain `r`. -/
def Zeros {R : Type*} [CommRing R] (r : R) : Set (PrimeSpectrum R) := {P | r ∈ P.asIdeal}

theorem isClosed_zeros {R : Type*} [CommRing R] (r : R) : IsClosed (Zeros r) := by
  convert PrimeSpectrum.isClosed_zeroLocus {r} using 1
  ext P
  simp [Zeros, PrimeSpectrum.mem_zeroLocus]

/-- An element lies in no prime ideal exactly if it is a unit. -/
theorem zeros_empty {R : Type*} [CommRing R] (r : R) : Zeros r = ∅ ↔ IsUnit r := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨M, hM, hr⟩ := exists_max_ideal_of_mem_nonunits hr
    exact (h ▸ (show (⟨M, hM.isPrime⟩ : PrimeSpectrum R) ∈ Zeros r from hr) :)
  · intro h
    exact Set.eq_empty_of_forall_notMem fun P hP => P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem hP h)

/-- The claim `m1`. A ring is the zero ring if it has only one element. -/
theorem certificate (S T : Type*) [CommRing S] [CommRing T] :
    IsClosed (Zeros ((1, 0) : S × T)) ∧ IsClosed (Zeros ((0, 1) : S × T)) ∧
    Zeros ((1, 0) : S × T) ∩ Zeros ((0, 1) : S × T) = ∅ ∧
    Zeros ((1, 0) : S × T) ∪ Zeros ((0, 1) : S × T) = Set.univ ∧
    (Zeros ((1, 0) : S × T) = ∅ ↔ Subsingleton T) ∧
    (Zeros ((0, 1) : S × T) = ∅ ↔ Subsingleton S) := by
  refine ⟨isClosed_zeros _, isClosed_zeros _, ?_, ?_, ?_, ?_⟩
  · refine Set.eq_empty_of_forall_notMem fun P hP => P.isPrime.ne_top ?_
    rw [Ideal.eq_top_iff_one]
    have h := P.asIdeal.add_mem hP.1 hP.2
    rwa [Prod.mk_add_mk, add_zero, zero_add] at h
  · refine Set.eq_univ_of_forall fun P => P.isPrime.mem_or_mem ?_
    rw [Prod.mk_mul_mk, mul_zero, zero_mul]
    exact P.asIdeal.zero_mem
  · rw [zeros_empty, Prod.isUnit_iff]
    simp [isUnit_zero_iff, subsingleton_iff_zero_eq_one]
  · rw [zeros_empty, Prod.isUnit_iff]
    simp [isUnit_zero_iff, subsingleton_iff_zero_eq_one]

end Arche.Developments.TwoIslands.Claim1
