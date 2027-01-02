import Arche.Lessons.Rings.MaximalIdeals
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic

/-!
# No common zero means a sum equal to one

Certificate for `ring.spec.cover.proof`.  The proof takes the ideal of all finite sums `∑ r_i f_i` and
a maximal ideal above it.  Mathlib's criteria for covers by basic open sets and for empty zero loci
are not used.
-/

open PrimeSpectrum

namespace Arche.Lessons.Next.N1Shape.Cover

/-- The sets `D(f_i)` cover the spectrum exactly if no prime ideal contains all `f_i`. -/
theorem covers_iff {R I : Type*} [CommRing R] (f : I → R) :
    ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ ↔
      ∀ P : PrimeSpectrum R, ∃ i, f i ∉ P.asIdeal := by
  rw [Set.eq_univ_iff_forall]
  exact forall_congr' fun P => Set.mem_iUnion

/-- Step 1: a prime ideal that contained all `f_i` would contain `1`. -/
theorem covers_of_sum {R I : Type*} [CommRing R] (f : I → R) (J : Finset I) (r : I → R)
    (h : ∑ i ∈ J, r i * f i = 1) :
    ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ := by
  refine (covers_iff f).2 fun P => ?_
  by_contra hP
  push Not at hP
  refine P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ ?_))
  exact P.asIdeal.sum_mem fun i _ => P.asIdeal.mul_mem_left _ (hP i)

/-- Step 2: the ideal `K` of all finite sums `∑ r_i f_i`. -/
def sums {R I : Type*} [CommRing R] (f : I → R) : Ideal R where
  carrier := {x | ∃ (J : Finset I) (r : I → R), ∑ i ∈ J, r i * f i = x}
  zero_mem' := ⟨∅, 0, rfl⟩
  add_mem' := by
    classical
    rintro _ _ ⟨J, r, rfl⟩ ⟨J', r', rfl⟩
    refine ⟨J ∪ J', fun i => (if i ∈ J then r i else 0) + (if i ∈ J' then r' i else 0), ?_⟩
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  smul_mem' := by
    rintro a _ ⟨J, r, rfl⟩
    exact ⟨J, fun i => a * r i, by rw [smul_eq_mul, Finset.mul_sum]; simp only [mul_assoc]⟩

/-- Step 2: if `1 ∉ K`, then a maximal ideal above `K` is a point in no `D(f_i)`. -/
theorem sum_of_covers {R I : Type*} [CommRing R] (f : I → R)
    (h : ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ) :
    ∃ (J : Finset I) (r : I → R), ∑ i ∈ J, r i * f i = 1 := by
  by_contra h1
  have proper : sums f ≠ ⊤ := fun hK => h1 ((Ideal.eq_top_iff_one _).1 hK)
  obtain ⟨M, hM, hle⟩ := Arche.Rings.MaximalIdeals.above (sums f) proper
  obtain ⟨i, hi⟩ := (covers_iff f).1 h ⟨M, hM.isPrime⟩
  exact hi (hle ⟨{i}, 1, by simp⟩)

/-- Step 3: apply Step 2 to the family of all elements of the ideal. -/
theorem eq_top {R : Type*} [CommRing R] (K : Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → ¬K ≤ P) : K = ⊤ := by
  obtain ⟨J, r, hJ⟩ := sum_of_covers (fun x : K => (x : R)) <| (covers_iff _).2 fun P => by
    obtain ⟨x, hx, hP⟩ := Set.not_subset.1 (h P.asIdeal P.isPrime)
    exact ⟨⟨x, hx⟩, hP⟩
  exact (Ideal.eq_top_iff_one _).2 (hJ ▸ K.sum_mem fun x _ => K.mul_mem_left _ x.2)

/-- Step 4: two integers that are both `0` at a prime number do not give a cover. -/
theorem not_cover {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    (basicOpen a ∪ basicOpen b : Set (PrimeSpectrum ℤ)) ≠ Set.univ := by
  intro h
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  rcases (h ▸ Set.mem_univ _ : (⟨_, hP⟩ : PrimeSpectrum ℤ) ∈
    (basicOpen a ∪ basicOpen b : Set (PrimeSpectrum ℤ))) with h | h
  · exact h (Ideal.mem_span_singleton.2 ha)
  · exact h (Ideal.mem_span_singleton.2 hb)

/-- `ring.spec.cover.proof`.  The criterion for any family, the statement on ideals, and the example
with `36`, `100`, `225`. -/
theorem cover :
    (∀ (R I : Type*) [CommRing R] (f : I → R),
      ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ ↔
        ∃ (J : Finset I) (r : I → R), ∑ i ∈ J, r i * f i = 1) ∧
    (∀ (R : Type*) [CommRing R] (K : Ideal R), (∀ P : Ideal R, P.IsPrime → ¬K ≤ P) → K = ⊤) ∧
    ((225 : ℤ) + 100 - 9 * 36 = 1 ∧
      (basicOpen (36 : ℤ) ∪ basicOpen (100 : ℤ) ∪ basicOpen (225 : ℤ) :
        Set (PrimeSpectrum ℤ)) = Set.univ ∧
      (basicOpen (36 : ℤ) ∪ basicOpen (100 : ℤ) : Set (PrimeSpectrum ℤ)) ≠ Set.univ ∧
      (basicOpen (36 : ℤ) ∪ basicOpen (225 : ℤ) : Set (PrimeSpectrum ℤ)) ≠ Set.univ ∧
      (basicOpen (100 : ℤ) ∪ basicOpen (225 : ℤ) : Set (PrimeSpectrum ℤ)) ≠ Set.univ) := by
  refine ⟨fun R I _ f => ⟨sum_of_covers f, fun ⟨J, r, h⟩ => covers_of_sum f J r h⟩,
    fun R _ K => eq_top K, by norm_num, ?_,
    not_cover Nat.prime_two (by norm_num) (by norm_num),
    not_cover Nat.prime_three (by norm_num) (by norm_num),
    not_cover Nat.prime_five (by norm_num) (by norm_num)⟩
  have h := covers_of_sum ![(36 : ℤ), 100, 225] Finset.univ ![-9, 1, 1]
    (by simp [Fin.sum_univ_three])
  rw [← h]
  ext P
  simp [Fin.exists_fin_succ, or_assoc]

end Arche.Lessons.Next.N1Shape.Cover
