import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Finitely many prime ideals lie at the bottom

Certificate for `ring.climb.primes-below.proof`.  Mathlib's theorems on products of prime ideals in
a Noetherian ring and on the finiteness of the minimal prime ideals are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.PrimesBelow

section ring

variable {R : Type*} [CommRing R]

/-- `P₁, …, Pₙ` are prime ideals over `I`, not necessarily different, and their product lies in `I`.
For `n = 0` the product is `R`. -/
def Below (I : Ideal R) {n : ℕ} (P : Fin n → Ideal R) : Prop :=
  (∀ i, (P i).IsPrime ∧ I ≤ P i) ∧ ∏ i, P i ≤ I

/-- For `R` one can take `n = 0`. -/
theorem below_top : Below (⊤ : Ideal R) (Fin.elim0 : Fin 0 → Ideal R) :=
  ⟨fun i => i.elim0, le_top⟩

/-- For a prime ideal one can take the ideal itself. -/
theorem below_prime {I : Ideal R} (h : I.IsPrime) : Below I (fun _ : Fin 1 => I) :=
  ⟨fun _ => ⟨h, le_rfl⟩, by simp⟩

/-- `(I + (a))(I + (b)) ⊆ I` if `ab ∈ I`. -/
theorem mul_le {I : Ideal R} {a b : R} (hab : a * b ∈ I) :
    (I ⊔ Ideal.span {a}) * (I ⊔ Ideal.span {b}) ≤ I := by
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  refine sup_le (sup_le Ideal.mul_le_left ?_) (sup_le ?_ ?_)
  · exact Ideal.mul_le.mpr fun r hr s _ => I.mul_mem_right s hr
  · exact Ideal.mul_le.mpr fun r _ s hs => I.mul_mem_left r hs
  exact (Ideal.span_singleton_le_iff_mem I).mpr hab

/-- If `ab ∈ I`, the prime ideals for `I + (a)` and for `I + (b)` together serve for `I`. -/
theorem below_append {I : Ideal R} {a b : R} (hab : a * b ∈ I) {n m : ℕ} {P : Fin n → Ideal R}
    {Q : Fin m → Ideal R} (hP : Below (I ⊔ Ideal.span {a}) P)
    (hQ : Below (I ⊔ Ideal.span {b}) Q) : Below I (Fin.append P Q) := by
  constructor
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact ⟨(hP.1 i).1, le_sup_left.trans (hP.1 i).2⟩
    · rw [Fin.append_right]
      exact ⟨(hQ.1 i).1, le_sup_left.trans (hQ.1 i).2⟩
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact (Ideal.mul_mono hP.2 hQ.2).trans (mul_le hab)

/-- Step 1. Every ideal of a Noetherian ring has such prime ideals: a largest ideal without them is
neither `R` nor prime, so it lies in two larger ideals whose product it contains. -/
theorem exists_below [IsNoetherianRing R] (I : Ideal R) :
    ∃ (n : ℕ) (P : Fin n → Ideal R), Below I P := by
  by_contra hI
  obtain ⟨(J : Ideal R), hJ, largest⟩ := set_has_maximal_iff_noetherian.mpr (inferInstanceAs (IsNoetherian R R))
    {J : Ideal R | ¬ ∃ (n : ℕ) (P : Fin n → Ideal R), Below J P} ⟨I, hI⟩
  have larger : ∀ K : Ideal R, J < K → ∃ (n : ℕ) (P : Fin n → Ideal R), Below K P :=
    fun K hK => by_contra fun h => largest K h hK
  have ne_top : J ≠ ⊤ := by
    rintro rfl
    exact hJ ⟨0, _, below_top⟩
  have not_prime : ¬ J.IsPrime := fun h => hJ ⟨1, _, below_prime h⟩
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ J ∧ a ∉ J ∧ b ∉ J := by
    by_contra h
    push Not at h
    exact not_prime ⟨ne_top, fun {x y} hxy => or_iff_not_imp_left.mpr (h x y hxy)⟩
  have up : ∀ c, c ∉ J → J < J ⊔ Ideal.span {c} := fun c hc =>
    lt_of_le_of_ne le_sup_left fun e =>
      hc (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c))
  obtain ⟨n, P, hP⟩ := larger _ (up a ha)
  obtain ⟨m, Q, hQ⟩ := larger _ (up b hb)
  exact hJ ⟨n + m, _, below_append hab hP hQ⟩

/-- Step 2. A prime ideal over a product of ideals contains one of them. -/
theorem contains_one {n : ℕ} {P : Fin n → Ideal R} {Q : Ideal R} (hQ : Q.IsPrime)
    (h : ∏ i, P i ≤ Q) : ∃ i, P i ≤ Q := by
  by_contra none
  have : ∀ i, ∃ a, a ∈ P i ∧ a ∉ Q := fun i => by
    by_contra hi
    push Not at hi
    exact none ⟨i, hi⟩
  choose a ha haQ using this
  have hprod : ∏ i, a i ∈ Q := h (Ideal.prod_mem_prod fun i _ => ha i)
  obtain ⟨i, -, hi⟩ := hQ.prod_mem_iff.mp hprod
  exact haQ i hi

/-- Step 2. A prime ideal that is minimal over `I` is one of the `Pᵢ`. -/
theorem minimal_mem {I : Ideal R} {n : ℕ} {P : Fin n → Ideal R} (hP : Below I P) {Q : Ideal R}
    (hQ : Q ∈ I.minimalPrimes) : ∃ i, Q = P i := by
  obtain ⟨i, hi⟩ := contains_one hQ.1.1 (hP.2.trans hQ.1.2)
  exact ⟨i, le_antisymm (hQ.2 (hP.1 i) hi) hi⟩

/-- Step 3. An element has a power in `I` if and only if it lies in all `Pᵢ`. -/
theorem power_mem {I : Ideal R} {n : ℕ} {P : Fin n → Ideal R} (hP : Below I P) (a : R) :
    (∃ k, 1 ≤ k ∧ a ^ k ∈ I) ↔ a ∈ ⨅ i, P i := by
  rw [Submodule.mem_iInf]
  constructor
  · rintro ⟨k, -, hk⟩ i
    exact (hP.1 i).1.mem_of_pow_mem k ((hP.1 i).2 hk)
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have top : (1 : R) ∈ I := hP.2 (by simp)
      exact ⟨1, le_rfl, by simpa using I.mul_mem_left a top⟩
    · refine ⟨n, hn, hP.2 ?_⟩
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := P) (x := fun _ => a) fun i _ => h i
      simpa using this

/-- If the `Pᵢ` are given and none of them contains a different one, they are the minimal prime
ideals over `I`. -/
theorem minimalPrimes_eq {I : Ideal R} {n : ℕ} {P : Fin n → Ideal R} (hP : Below I P)
    (h : ∀ i j, P i ≤ P j → P i = P j) : I.minimalPrimes = Set.range P := by
  ext Q
  constructor
  · intro hQ
    obtain ⟨i, rfl⟩ := minimal_mem hP hQ
    exact ⟨i, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hP.1 j, fun Q hQ le => ?_⟩
    obtain ⟨i, hi⟩ := contains_one hQ.1 (hP.2.trans hQ.2)
    exact (h i j (hi.trans le)) ▸ hi

end ring

/-- `V(J)`: the common zeros in `K^m` of the polynomials in `J`. -/
def zeros {K : Type*} [Field K] {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K)) : Set (Fin m → K) :=
  {c | ∀ f ∈ J, MvPolynomial.eval c f = 0}

/-- Step 4. The zeros of `I` are the zeros of the `Pᵢ`. -/
theorem zeros_eq {K : Type*} [Field K] {m n : ℕ} {I : Ideal (MvPolynomial (Fin m) K)}
    {P : Fin n → Ideal (MvPolynomial (Fin m) K)} (hP : Below I P) :
    zeros I = ⋃ i, zeros (P i) := by
  ext c
  rw [Set.mem_iUnion]
  constructor
  · intro hc
    by_contra none
    have : ∀ i, ∃ f, f ∈ P i ∧ MvPolynomial.eval c f ≠ 0 := fun i => by
      by_contra hi
      push Not at hi
      exact none ⟨i, hi⟩
    choose f hf hfc using this
    have h0 := hc _ (hP.2 (Ideal.prod_mem_prod fun i _ => hf i))
    rw [map_prod] at h0
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hfc i) h0
  · rintro ⟨i, hi⟩ f hf
    exact hi f ((hP.1 i).2 hf)

universe u v

/-- Certificate for `ring.climb.primes-below.proof`: parts (a) to (d).  Parts (b), (c) and (d) hold
for each family `P` as in (a). -/
theorem primes_below :
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R),
      (∃ (n : ℕ) (P : Fin n → Ideal R), Below I P) ∧
      I.minimalPrimes.Finite ∧
      ∀ (n : ℕ) (P : Fin n → Ideal R), Below I P →
        (∀ Q : Ideal R, Q.IsPrime → I ≤ Q → ∃ i, P i ≤ Q) ∧
        (∀ Q ∈ I.minimalPrimes, ∃ i, Q = P i) ∧
        {a : R | ∃ k, 1 ≤ k ∧ a ^ k ∈ I} = ((⨅ i, P i : Ideal R) : Set R)) ∧
    (∀ (K : Type v) [Field K] (m : ℕ) (I : Ideal (MvPolynomial (Fin m) K)),
      (∃ (n : ℕ) (P : Fin n → Ideal (MvPolynomial (Fin m) K)), Below I P) ∧
      ∀ (n : ℕ) (P : Fin n → Ideal (MvPolynomial (Fin m) K)), Below I P →
        zeros I = ⋃ i, zeros (P i)) := by
  refine ⟨fun R _ _ I => ⟨exists_below I, ?_, fun n P hP => ⟨fun Q hQ hI => ?_, fun Q => ?_, ?_⟩⟩,
    fun K _ m I => ⟨exists_below I, fun n P => zeros_eq⟩⟩
  · obtain ⟨n, P, hP⟩ := exists_below I
    refine (Set.finite_range P).subset fun Q hQ => ?_
    obtain ⟨i, rfl⟩ := minimal_mem hP hQ
    exact ⟨i, rfl⟩
  · exact contains_one hQ (hP.2.trans hI)
  · exact minimal_mem hP
  · exact Set.ext (power_mem hP)

end Arche.Lessons.Next.N9Climb.PrimesBelow
