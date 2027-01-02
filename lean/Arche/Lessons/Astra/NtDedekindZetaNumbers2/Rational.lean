import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
import Arche.Lessons.Frobenius.Element
import Arche.Lessons.DedekindZeta.Split

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Rational
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open NumberField.Ideal NumberField.RingOfIntegers

abbrev Place := HeightOneSpectrum (𝓞 ℚ)
abbrev norm (P : Place) : ℕ := absNorm P.asIdeal

lemma norm_span (p : ℕ) : absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
  rw [absNorm_span_natCast, RingOfIntegers.rank,finrank_self,pow_one]

def placeAt (p : ℕ) (hp : p.Prime) : Place :=
  ⟨Ideal.span {(p : 𝓞 ℚ)},isPrime_of_irreducible_absNorm (by rw [norm_span]; exact hp),
    by simpa using hp.ne_zero⟩

lemma over_norm (p : ℕ) (hp : p.Prime) : norm (placeAt p hp) = p := norm_span _

lemma over_eq (P : Place) {p : ℕ} (hp : p.Prime) (m : P ∈ Euler.above ℚ p) :
    placeAt p hp = P := by
  obtain ⟨u,_,v⟩ := Euler.above_card ℚ hp
  rw [finrank_self] at v
  exact (Set.ncard_le_one u).mp v _ (mem_span_singleton_self _) _ m

lemma number (P : Place) :
    (norm P).Prime ∧ P.asIdeal = Ideal.span {((norm P : ℕ) : 𝓞 ℚ)} := by
  obtain ⟨p,⟨hp,m⟩,_⟩ := Euler.existsUnique_prime P
  rw [← over_eq P hp m,over_norm]
  exact ⟨hp,rfl⟩

lemma inj : Injective norm := by
  intro P Q e
  apply HeightOneSpectrum.ext
  rw [(number P).2,(number Q).2,e]

lemma exceptional {T : Set ℕ} (h : T.Finite) : {P : Place | norm P ∈ T}.Finite :=
  h.preimage inj.injOn

variable (L : Type*) [Field L] [NumberField L]

/-- Passing between a rational prime in ℤ and its ideal in the integers of ℚ
leaves exactly the same collection of primes above it. -/
lemma primes_eq (P : Place) :
    primesOver P.asIdeal (𝓞 L) = primesOver (Ideal.span {((norm P : ℕ) : ℤ)}) (𝓞 L) := by
  have hp := (number P).1
  let : Fact (norm P).Prime := ⟨hp⟩
  ext Q
  constructor
  · rintro ⟨q,m⟩
    refine ⟨q,Element.liesOver Q ?_⟩
    have e : (norm P : 𝓞 ℚ) ∈ Q.under (𝓞 ℚ) := by
      rw [← m.over,(number P).2]
      exact mem_span_singleton_self _
    rw [under_def,Ideal.mem_comap] at e
    simpa using e
  · rintro ⟨q,m⟩
    have t : (norm P : ℤ) ∈ Q.under ℤ := by rw [← m.over]; exact mem_span_singleton_self _
    rw [under_def,Ideal.mem_comap] at t
    refine ⟨q,⟨(P.isPrime.isMaximal P.ne_bot).eq_of_le (IsPrime.under (𝓞 ℚ) Q).ne_top ?_⟩⟩
    rw [(number P).2,span_singleton_le_iff_mem,under_def,Ideal.mem_comap]
    simpa using t

theorem mem (P : Place) : P ∈ Split.Spl ℚ L ↔ splitsIn L (norm P) := by
  change (primesOver P.asIdeal (𝓞 L)).ncard = finrank ℚ L ↔ _
  rw [primes_eq]
  rfl

theorem infinite [IsGalois ℚ L] : (Split.Spl ℚ L).Infinite := by
  intro f
  have t := (Split.spl_isLogSum ℚ L).hasDensity.unique (Primes.density_finite f)
  exact (one_div_pos.mpr (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := L)))).ne' t

theorem exists_off [IsGalois ℚ L] {T : Set ℕ} (h : T.Finite) :
    ∃ p : ℕ, p.Prime ∧ p ∉ T ∧ splitsIn L p := by
  obtain ⟨P,u,v⟩ := (infinite L).exists_notMem_finite (exceptional h)
  exact ⟨_,(number P).1,v,(mem L P).mp u⟩
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Rational
