import Arche.Lessons.Dimension.Shared
import Arche.Lessons.CommutativeRings.PrincipalIdeal
import Arche.Lessons.CommutativeRings.Avoidance

/-!
Krull's height theorem and its converse. The theorem for one element is
`Arche.Lessons.CommutativeRings.PrincipalIdeal.heightBound`; Mathlib's height theorem is not used.
-/

namespace Arche.Lessons.Dimension.Height
open Ideal IsLocalRing Shared

-- These instances of Mathlib come from its own proof of the height theorem.
attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing

universe u

/-! ### Step 1: at most `r` -/

/-- If `P` is the only prime ideal that contains `Q` and `b`, then a power of each element `a i` of
`P` is `q i + c i * b` with `q i` in `Q`, with one exponent for all `i`. -/
lemma exchange {R : Type u} [CommRing R] {n : ℕ} (P Q : Ideal R) (b : R) (a : Fin n → R)
    (only : ∀ J : Ideal R, J.IsPrime → Q ≤ J → b ∈ J → P ≤ J) (ha : ∀ i, a i ∈ P) :
    ∃ (k : ℕ) (q c : Fin n → R), ∀ i, q i ∈ Q ∧ a i ^ k = q i + c i * b := by
  have rad : ∀ i, ∃ k, a i ^ k ∈ Q ⊔ span {b} := by
    intro i
    have : a i ∈ (Q ⊔ span {b}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro J ⟨le, hJ⟩
      exact only J hJ (le_sup_left.trans le) (le (Ideal.mem_sup_right (mem_span_singleton_self b))) (ha i)
    exact this
  choose e he using rad
  have all : ∀ i, ∃ q c, q ∈ Q ∧ a i ^ (∑ j, e j) = q + c * b := by
    intro i
    have mem := Ideal.pow_mem_of_pow_mem _ (he i) (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) : e i ≤ ∑ j, e j)
    obtain ⟨q, hq, z, hz, eq⟩ := Submodule.mem_sup.mp mem
    obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hz
    exact ⟨q, c, hq, eq.symm⟩
  choose q c h using all
  exact ⟨_, q, c, h⟩

/-- `Q` is minimal over the new elements `q i`, by the theorem for one element modulo them. -/
lemma minimal_below {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} {P Q : Ideal R}
    (hP : P.IsPrime) (hQ : Q.IsPrime) (lt : Q < P) (b : R) (hb : b ∈ P) (q : Fin n → R)
    (hq : ∀ i, q i ∈ Q)
    (only : ∀ J : Ideal R, J.IsPrime → (∀ i, q i ∈ J) → b ∈ J → J ≤ P → J = P) :
    Q ∈ (span (Set.range q)).minimalPrimes := by
  set I := span (Set.range q)
  have IQ : I ≤ Q := span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hq i)
  have IP := IQ.trans lt.le
  have minimal : P.map (Ideal.Quotient.mk I) ∈
      (span {Ideal.Quotient.mk I b}).minimalPrimes := by
    refine ⟨⟨map_mk_prime hP IP, ?_⟩, fun J ⟨hJ, le⟩ sub => ?_⟩
    · rw [span_singleton_le_iff_mem]; exact mem_map_of_mem _ hb
    · have := only (J.comap (Ideal.Quotient.mk I)) (hJ.comap _)
        (fun i => le_comap_mk J (subset_span ⟨i, rfl⟩))
        (mem_comap.mpr ((span_singleton_le_iff_mem _).mp le)) ((Ideal.comap_mono sub).trans (comap_map_mk IP).le)
      rw [← this, map_comap_mk]
  -- The theorem for one element.
  have one := CommutativeRings.PrincipalIdeal.heightBound _ _ minimal
  refine ⟨⟨hQ, IQ⟩, fun J ⟨hJ, le⟩ sub => ?_⟩
  by_contra ne
  have lt' : J < Q := lt_of_le_not_ge sub ne
  have := map_mk_prime hP IP
  have := map_mk_prime hQ IQ
  have := map_mk_prime hJ le
  have two : ((1 + 1 : ℕ) : ℕ∞) ≤ (P.map (Ideal.Quotient.mk I)).height :=
    succ_le_height.mpr ⟨_, inferInstance, map_mk_lt IQ lt,
      succ_le_height.mpr ⟨_, inferInstance, map_mk_lt le lt', by simp⟩⟩
  exact absurd (two.trans one) (by norm_num)

/-- After localisation at `P` the prime ideal `P` is the only maximal ideal. -/
lemma localise {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} (a : Fin n → R)
    (P : Ideal R) (hP : P ∈ (span (Set.range a)).minimalPrimes)
    (localCase : ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (a : Fin n → S),
      maximalIdeal S ∈ (span (Set.range a)).minimalPrimes → (maximalIdeal S).height ≤ n) :
    P.height ≤ n := by
  have := hP.isPrime
  have h := localCase (Localization.AtPrime P) (fun i => algebraMap R _ (a i)) (by
    rw [← map_span_range, IsLocalization.minimalPrimes_map P.primeCompl, Set.mem_preimage,
      Localization.AtPrime.under_maximalIdeal]
    exact hP)
  rwa [← IsLocalization.height_under P.primeCompl, Localization.AtPrime.under_maximalIdeal] at h

/-- ring.dimension.height.proof, Step 1: a prime ideal minimal over an ideal with `r` generators has
height at most `r`. -/
theorem height_le (r : ℕ) : ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] (a : Fin r → R)
    (P : Ideal R), P ∈ (span (Set.range a)).minimalPrimes → P.height ≤ r := by
  induction r with
  | zero =>
    intro R _ _ a P hP
    have := hP.isPrime
    refine Ideal.height_le_iff.mpr fun J hJ lt => absurd (hP.2 ⟨hJ, ?_⟩ lt.le) lt.not_ge
    simp
  | succ n ih =>
    intro R _ _ a P hP
    refine localise a P hP ?_
    clear hP P a
    intro R _ _ _ a hP
    have pm : (maximalIdeal R).IsPrime := inferInstance
    refine Ideal.height_le_iff_covBy.mpr fun Q hQ lt between => ?_
    -- Not all generators lie in `Q`.
    obtain ⟨j, hj⟩ : ∃ j, a j ∉ Q := by
      by_contra! all
      exact lt.not_ge (hP.2 ⟨hQ, span_le.mpr (by rintro _ ⟨i, rfl⟩; exact all i)⟩ lt.le)
    have aP : ∀ i, a i ∈ maximalIdeal R := fun i => hP.le (subset_span ⟨i, rfl⟩)
    have only : ∀ J : Ideal R, J.IsPrime → Q ≤ J → a j ∈ J → maximalIdeal R ≤ J := by
      intro J hJ QJ mem
      by_contra not
      exact between J hJ (lt_of_le_of_ne QJ fun e => hj (e ▸ mem))
        (lt_of_le_not_ge (le_maximalIdeal hJ.ne_top) not)
    obtain ⟨k, q, c, h⟩ := exchange (maximalIdeal R) Q (a j) (fun i => a (j.succAbove i)) only
      fun i => aP _
    -- A prime ideal that contains the `q i` and `a j` contains all generators.
    have minimal := minimal_below pm hQ lt (a j) (aP j) q (fun i => (h i).1) (by
      intro J hJ qJ bJ sub
      refine le_antisymm sub (hP.2 ⟨hJ, span_le.mpr ?_⟩ sub)
      rintro _ ⟨i, rfl⟩
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove j i
      · exact bJ
      · exact hJ.mem_of_pow_mem k (by
          rw [(h i).2]; exact J.add_mem (qJ i) (J.mul_mem_left _ bJ)))
    have := ih q Q minimal
    rw [Nat.cast_succ]
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr this

/-- ring.dimension.height.proof, Step 1, last sentence: heights are finite. -/
theorem height_ne_top {R : Type u} [CommRing R] [IsNoetherianRing R] (P : Ideal R) (hP : P.IsPrime) :
    P.height ≠ ⊤ := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  have := height_le n a P (by
    rw [show span (Set.range a) = P from ha]
    exact ⟨⟨hP, le_rfl⟩, fun _ h _ => h.2⟩)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) this

/-! ### Step 2: enough elements -/

/-- Choose the elements one after the other. -/
lemma choose_elements {R : Type u} [CommRing R] [IsNoetherianRing R] (P : Ideal R) (r : ℕ)
    (hr : P.height = r) (i : ℕ) (hi : i ≤ r) : ∃ a : Fin i → R, (∀ j, a j ∈ P) ∧
      ∀ Q ∈ (span (Set.range a)).minimalPrimes, (i : ℕ∞) ≤ Q.height := by
  induction i with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
  | succ i ih =>
    obtain ⟨a, aP, ha⟩ := ih (by omega)
    have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (span (Set.range a))
    -- None of the minimal prime ideals contains `P`, by part (a).
    obtain ⟨b, bP, hb⟩ : ∃ b ∈ P, ∀ Q ∈ (span (Set.range a)).minimalPrimes, b ∉ Q := by
      by_contra! cover
      obtain ⟨Q, hQ, le⟩ := CommutativeRings.Avoidance.avoidance P (fun Q : Ideal R => Q)
        fin.toFinset (fun Q hQ => (fin.mem_toFinset.mp hQ).isPrime)
        (fun b hb => by
          obtain ⟨Q, hQ, h⟩ := cover b hb
          exact ⟨Q, fin.mem_toFinset.mpr hQ, h⟩)
      have := (Ideal.height_mono le).trans (height_le i a Q (fin.mem_toFinset.mp hQ))
      rw [hr] at this
      have : r ≤ i := by exact_mod_cast this
      omega
    refine ⟨Fin.snoc a b, ?_, fun Q hQ => ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using bP
      · simpa using aP j
    have := hQ.isPrime
    have mem : ∀ j, Fin.snoc (α := fun _ => R) a b j ∈ Q := fun j => hQ.le (subset_span ⟨j, rfl⟩)
    have sub : span (Set.range a) ≤ Q := span_le.mpr (by
      rintro _ ⟨j, rfl⟩; simpa using mem j.castSucc)
    obtain ⟨Q', hQ', le⟩ := Ideal.exists_minimalPrimes_le sub
    have bQ : b ∈ Q := by simpa using mem (Fin.last i)
    exact succ_le_height.mpr ⟨Q', hQ'.isPrime,
      lt_of_le_of_ne le fun e => hb Q' hQ' (e ▸ bQ), ha Q' hQ'⟩

/-- ring.dimension.height.proof, Step 2: a prime ideal of height `r` is minimal over an ideal with
`r` generators. -/
theorem exists_equations {R : Type u} [CommRing R] [IsNoetherianRing R] (P : Ideal R)
    (hP : P.IsPrime) (r : ℕ) (hr : P.height = r) :
    ∃ a : Fin r → R, P ∈ (span (Set.range a)).minimalPrimes := by
  obtain ⟨a, aP, ha⟩ := choose_elements P r hr r le_rfl
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := P) (I := span (Set.range a))
    (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact aP j))
  have := hQ.isPrime
  obtain rfl | lt := eq_or_lt_of_le le
  · exact ⟨a, hQ⟩
  · have := succ_le_height.mpr ⟨Q, hQ.isPrime, lt, ha Q hQ⟩
    rw [hr] at this
    have : r + 1 ≤ r := by exact_mod_cast this
    omega

/-- ring.dimension.height.proof -/
theorem krull_height {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ((∀ (r : ℕ) (a : Fin r → R) (P : Ideal R),
        P ∈ (span (Set.range a)).minimalPrimes → P.height ≤ r) ∧
      ∀ P : Ideal R, P.IsPrime → P.height ≠ ⊤) ∧
    ∀ (r : ℕ) (P : Ideal R), P.IsPrime → P.height = r →
      ∃ a : Fin r → R, P ∈ (span (Set.range a)).minimalPrimes :=
  ⟨⟨fun r a P => height_le r a P, height_ne_top⟩, fun r P hP => exists_equations P hP r⟩

end Arche.Lessons.Dimension.Height
