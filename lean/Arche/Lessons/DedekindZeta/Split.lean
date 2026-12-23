import Arche.Lessons.DedekindZeta.Primes
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Tactic

/-! The density of the prime ideals that split completely, and Bauer's theorem
(`nt.dedekind-zeta.split`). -/

namespace Arche.Lessons.DedekindZeta.Split

open Filter Topology Module NumberField Ideal IsDedekindDomain Set Primes

open Euler (N)

open scoped Pointwise

/-- `Spl(L)`: the nonzero prime ideals `P` of `K` with `[L : K]` different prime ideals of `L`
above `P`. -/
def Spl (K L : Type*) [Field K] [Field L] [Algebra K L] : Set (HeightOneSpectrum (𝓞 K)) :=
  {P | (primesOver P.asIdeal (𝓞 L)).ncard = finrank K L}

section Extension

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- `∑ eᵢ fᵢ = [L : K]`. -/
theorem fundamental (P : HeightOneSpectrum (𝓞 K)) [Fintype (primesOver P.asIdeal (𝓞 L))] :
    ∑ Q : primesOver P.asIdeal (𝓞 L), Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) =
      finrank K L := by
  have := P.isPrime
  rw [sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

theorem ef_pos (P : HeightOneSpectrum (𝓞 K)) (Q : primesOver P.asIdeal (𝓞 L)) :
    1 ≤ Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := by
  have : Q.1.IsPrime := Q.2.1
  exact Nat.mul_pos (Q.1.ramificationIdx_pos (𝓞 K)) (Q.1.inertiaDeg_pos (𝓞 K))

theorem finite_over (P : HeightOneSpectrum (𝓞 K)) : (primesOver P.asIdeal (𝓞 L)).Finite := by
  have := P.isPrime.isMaximal P.ne_bot
  exact IsDedekindDomain.primesOver_finite _ _

theorem card_over (P : HeightOneSpectrum (𝓞 K)) :
    1 ≤ (primesOver P.asIdeal (𝓞 L)).ncard ∧
      (primesOver P.asIdeal (𝓞 L)).ncard ≤ finrank K L := by
  have := P.isPrime.isMaximal P.ne_bot
  have := (finite_over K L P).fintype
  refine ⟨IsDedekindDomain.one_le_primesOver_ncard _ _, ?_⟩
  rw [← fundamental K L P, ← Set.fintypeCard_eq_ncard, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun Q _ ↦ ef_pos K L P Q

/-- `P` splits completely if and only if all `eᵢ` and all `fᵢ` are `1`. -/
theorem mem_spl_iff (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ Spl K L ↔ ∀ Q ∈ primesOver P.asIdeal (𝓞 L),
      Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 := by
  have := (finite_over K L P).fintype
  have h : P ∈ Spl K L ↔ ∑ _Q : primesOver P.asIdeal (𝓞 L), 1 =
      ∑ Q : primesOver P.asIdeal (𝓞 L), Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := by
    rw [fundamental K L P, ← Finset.card_eq_sum_ones, Finset.card_univ,
      Set.fintypeCard_eq_ncard]
    rfl
  rw [h, Finset.sum_eq_sum_iff_of_le fun Q _ ↦ ef_pos K L P Q]
  constructor
  · intro h Q hQ
    exact mul_eq_one.1 (h ⟨Q, hQ⟩ (Finset.mem_univ _)).symm
  · intro h Q _
    rw [(h Q.1 Q.2).1, (h Q.1 Q.2).2]

/-! ### Step 1. The density -/

omit [NumberField K] [NumberField L] in
variable {K} in
theorem over_under (Q : HeightOneSpectrum (𝓞 L)) :
    Q.asIdeal ∈ primesOver (Q.under (𝓞 K)).asIdeal (𝓞 L) :=
  ⟨Q.isPrime, ⟨rfl⟩⟩

variable {K} in
/-- `N(Q) = N(P)^f`. -/
theorem norm_eq (Q : HeightOneSpectrum (𝓞 L)) :
    N (Q.under (𝓞 K)) ^ Q.asIdeal.inertiaDeg (𝓞 K) = N Q := by
  have := (over_under (K := K) L Q).1
  have := (over_under (K := K) L Q).2
  exact absNorm_pow_inertiaDeg (Q.under (𝓞 K)).asIdeal Q.asIdeal

/-- The prime ideals of `L` above `Spl(L)`. -/
def aboveSpl : Set (HeightOneSpectrum (𝓞 L)) := {Q | Q.under (𝓞 K) ∈ Spl K L}

variable {K} in
/-- A prime ideal `Q` of `L` whose norm is a prime number `p` not dividing the discriminant of
`L` lies above `Spl(L)`. -/
theorem mem_aboveSpl [IsGalois K L] {Q : HeightOneSpectrum (𝓞 L)} (hQ : Q ∈ primeNorm L)
    (hd : ¬ ((N Q : ℕ) : ℤ) ∣ discr L) : Q ∈ aboveSpl K L := by
  have hp : (N Q).Prime := hQ
  have h1 := (over_under (K := K) L Q).1
  have h2 := (over_under (K := K) L Q).2
  -- the residue degree
  have hf : Q.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    rw [← norm_eq (K := K) L Q] at hp
    exact hp.eq_one_of_pow
  -- the ramification index
  have he : Q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    have hmem : (((N Q : ℕ) : ℤ) : 𝓞 L) ∈ Q.asIdeal := by
      rw [Int.cast_natCast]; exact absNorm_mem Q.asIdeal
    have hu : Algebra.IsUnramifiedAt ℤ Q.asIdeal :=
      (not_dvd_discr_iff_forall_mem L (𝓞 L) (Nat.prime_iff_prime_int.1 hp)).1 hd Q.asIdeal
        Q.isPrime hmem
    have h3 : Q.asIdeal.ramificationIdx ℤ = 1 := Q.asIdeal.ramificationIdx_eq_one ℤ
    have h4 := ramificationIdx_above_dvd (R := ℤ) (Q.under (𝓞 K)).asIdeal Q.asIdeal
    rw [h3] at h4
    exact Nat.dvd_one.1 h4
  -- all prime ideals above `P` have the same `e` and `f`
  refine (mem_spl_iff K L _).2 fun Q' hQ' ↦ ?_
  have h3 := hQ'.1
  have h4 := hQ'.2
  rw [ramificationIdx_eq_of_isGaloisGroup (Q.under (𝓞 K)).asIdeal Q' Q.asIdeal Gal(L/K),
    inertiaDeg_eq_of_isGaloisGroup (Q.under (𝓞 K)).asIdeal Q' Q.asIdeal Gal(L/K)]
  exact ⟨he, hf⟩

/-- Up to finitely many, all prime ideals of `L` whose norm is a prime number lie above
`Spl(L)`. -/
theorem finite_exceptions [IsGalois K L] : (primeNorm L \ aboveSpl K L).Finite := by
  have hfin : (⋃ p ∈ (discr L).natAbs.primeFactors, Euler.above L p).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun p hp ↦
      (Euler.above_card L (Nat.prime_of_mem_primeFactors hp)).1
  refine hfin.subset fun Q hQ ↦ ?_
  have hd : ((N Q : ℕ) : ℤ) ∣ discr L := by
    by_contra h; exact hQ.2 (mem_aboveSpl L hQ.1 h)
  refine Set.mem_iUnion₂.2 ⟨N Q, Nat.mem_primeFactors.2 ⟨hQ.1, Int.natCast_dvd.1 hd,
    Int.natAbs_ne_zero.2 (discr_ne_zero L)⟩, ?_⟩
  exact absNorm_mem Q.asIdeal

variable {K} in
theorem primeSum_eq (M : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    primeSum M s = ∑' P, M.indicator (fun P ↦ (N P : ℝ) ^ (-s)) P :=
  tsum_subtype M fun P ↦ (N P : ℝ) ^ (-s)

variable {K} in
theorem primeSum_le_add {A T F : Set (HeightOneSpectrum (𝓞 K))} (h : A ⊆ T ∪ F) {s : ℝ}
    (hs : 1 < s) : primeSum A s ≤ primeSum T s + primeSum F s := by
  have hs' := summable_primes (K := K) hs
  rw [primeSum_eq, primeSum_eq, primeSum_eq, ← (hs'.indicator T).tsum_add (hs'.indicator F)]
  refine (hs'.indicator A).tsum_le_tsum (fun P ↦ ?_) ((hs'.indicator T).add (hs'.indicator F))
  have h0 := term_nonneg s P
  have hT := Set.indicator_nonneg (s := T) (fun P _ ↦ term_nonneg s P) P
  have hF := Set.indicator_nonneg (s := F) (fun P _ ↦ term_nonneg s P) P
  by_cases hA : P ∈ A
  · rw [Set.indicator_of_mem hA]
    rcases h hA with h | h
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_mem h (s := F)]; linarith
  · rw [Set.indicator_of_notMem hA]; linarith

variable {K} in
theorem primeSum_mono {A T : Set (HeightOneSpectrum (𝓞 K))} (h : A ⊆ T) {s : ℝ}
    (hs : 1 < s) : primeSum A s ≤ primeSum T s := by
  have := primeSum_le_add (F := ∅) (by simpa using h) hs
  simpa [primeSum] using this

/-- The sum of `N(Q)⁻ˢ` over all `Q` above `Spl(L)` is `ln(1/(s-1)) + O(1)`. -/
theorem aboveSpl_isLogSum [IsGalois K L] : IsLogSum (aboveSpl K L) 1 := by
  obtain ⟨C, hC⟩ := all_isLogSum L
  obtain ⟨C', hC'⟩ := primeNorm_isLogSum L
  refine ⟨max C (C' + (primeNorm L \ aboveSpl K L).ncard), fun s h1 h2 ↦ ?_⟩
  have e1 := hC s h1 h2
  have e2 := hC' s h1 h2
  have e3 := primeSum_mono (subset_univ (aboveSpl K L)) h1
  have e4 := primeSum_le_add (A := primeNorm L) (T := aboveSpl K L)
    (F := primeNorm L \ aboveSpl K L) (by rw [union_sdiff_self]; exact subset_union_right) h1
  have e5 := primeSum_finite (finite_exceptions K L) (s := s) (by linarith)
  rw [abs_le] at e1 e2 ⊢
  have e6 := le_max_left C (C' + (primeNorm L \ aboveSpl K L).ncard)
  have e7 := le_max_right C (C' + (primeNorm L \ aboveSpl K L).ncard)
  constructor <;> linarith

/-- Each `P ∈ Spl(L)` lies below exactly `n` prime ideals `Q`, and `N(Q) = N(P)`. -/
theorem primeSum_aboveSpl {s : ℝ} (hs : 1 < s) :
    primeSum (aboveSpl K L) s = finrank K L * primeSum (Spl K L) s := by
  let g : aboveSpl K L → Spl K L := fun Q ↦ ⟨Q.1.under (𝓞 K), Q.2⟩
  let f : aboveSpl K L → ℝ := fun Q ↦ (N Q.1 : ℝ) ^ (-s)
  have hf : Summable f := (summable_primes (K := L) hs).subtype _
  have hfib (P : Spl K L) : ∑' Q : g ⁻¹' {P}, f Q = finrank K L * (N P.1 : ℝ) ^ (-s) := by
    have hconst : (fun Q : g ⁻¹' {P} ↦ f Q) = fun _ ↦ (N P.1 : ℝ) ^ (-s) := by
      funext Q
      have hQ : Q.1.1.under (𝓞 K) = P.1 := congrArg Subtype.val Q.2
      have h1 := ((mem_spl_iff K L _).1 Q.1.2 _ (over_under L Q.1.1)).2
      have h2 := norm_eq (K := K) L Q.1.1
      rw [h1, pow_one, hQ] at h2
      change (N Q.1.1 : ℝ) ^ (-s) = _
      rw [h2]
    have hcard : Nat.card (g ⁻¹' {P}) = finrank K L := by
      rw [← (show (primesOver P.1.asIdeal (𝓞 L)).ncard = finrank K L from P.2),
        ← Nat.card_coe_set_eq]
      have hu (Q : primesOver P.1.asIdeal (𝓞 L)) :
          (⟨Q.1, Q.2.1, ne_bot_of_mem_primesOver P.1.ne_bot Q.2⟩ :
            HeightOneSpectrum (𝓞 L)).under (𝓞 K) = P.1 :=
        HeightOneSpectrum.ext Q.2.2.over.symm
      refine Nat.card_congr ⟨fun Q ↦ ⟨Q.1.1.asIdeal, ?_⟩,
        fun Q ↦ ⟨⟨⟨Q.1, Q.2.1, ne_bot_of_mem_primesOver P.1.ne_bot Q.2⟩, ?_⟩, ?_⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      · have hQ : Q.1.1.under (𝓞 K) = P.1 := congrArg Subtype.val Q.2
        rw [← hQ]; exact over_under L Q.1.1
      · change _ ∈ Spl K L
        rw [hu Q]; exact P.2
      · exact Subtype.ext (hu Q)
    rw [hconst, tsum_const, hcard, nsmul_eq_mul]
  have h := (hf.hasSum.tsum_fiberwise g).tsum_eq
  simp only [hfib] at h
  rw [tsum_mul_left] at h
  exact h.symm

/-- Part (a) in the form `(1/n) ln(1/(s-1)) + O(1)`. -/
theorem spl_isLogSum [IsGalois K L] : IsLogSum (Spl K L) (1 / finrank K L) := by
  obtain ⟨C, hC⟩ := aboveSpl_isLogSum K L
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
  refine ⟨C / finrank K L, fun s h1 h2 ↦ ?_⟩
  have h := hC s h1 h2
  rw [primeSum_aboveSpl K L h1] at h
  rw [le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul]
  rw [abs_of_pos hn]
  refine le_of_eq_of_le ?_ h
  congr 1
  field_simp

/-! ### Step 2. The composite field -/

/-- The decomposition group of a prime ideal above `P` is trivial if and only if `P` splits
completely; it has `e f` elements. -/
theorem card_decomposition [IsGalois K L] (P : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 L)}
    (hQ : Q ∈ primesOver P.asIdeal (𝓞 L)) :
    Nat.card (MulAction.stabilizer Gal(L/K) Q) =
      Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
  have := P.isPrime
  have := P.isPrime.isMaximal P.ne_bot
  have := hQ.1
  have := hQ.2
  have hfin : Finite P.asIdeal.ResidueField := by
    have : Finite (𝓞 K ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
    exact Finite.of_surjective _ (P.asIdeal.bijective_algebraMap_quotient_residueField).2
  rw [card_stabilizer_eq (G := Gal(L/K)) P.asIdeal Q,
    ramificationIdxIn_eq_ramificationIdx P.asIdeal Q Gal(L/K),
    inertiaDegIn_eq_inertiaDeg P.asIdeal Q Gal(L/K)]

variable {K L} in
theorem eq_one_of_fix [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} (hP : P ∈ Spl K L)
    {Q : Ideal (𝓞 L)} (hQ : Q ∈ primesOver P.asIdeal (𝓞 L)) {σ : Gal(L/K)} (hσ : σ • Q = Q) :
    σ = 1 := by
  have h := card_decomposition K L P hQ
  rw [((mem_spl_iff K L P).1 hP Q hQ).1, ((mem_spl_iff K L P).1 hP Q hQ).2, mul_one] at h
  have := (Subgroup.card_eq_one.1 h).le (show σ ∈ MulAction.stabilizer Gal(L/K) Q from hσ)
  simpa using this

variable (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

omit [NumberField K] [NumberField L] [NumberField E] in
variable {K} in
theorem under_over {P : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 E)}
    (hQ : Q ∈ primesOver P.asIdeal (𝓞 E)) :
    Q.under (𝓞 L) ∈ primesOver P.asIdeal (𝓞 L) := by
  have := hQ.1
  have := hQ.2
  exact ⟨inferInstance, LiesOver.tower_bot Q (Q.under (𝓞 L)) P.asIdeal⟩

/-- If `P` splits completely in `E`, it does so in each field between `K` and `E`, since `e` and
`f` are multiplicative. -/
theorem spl_tower : Spl K E ⊆ Spl K L := by
  intro P hP
  refine (mem_spl_iff K L P).2 fun Q hQ ↦ ?_
  have := hQ.1
  have := hQ.2
  have hQ0 : Q ≠ ⊥ := ne_bot_of_mem_primesOver P.ne_bot hQ
  have := hQ.1.isMaximal hQ0
  obtain ⟨R, hR, hRQ⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) Q
  have := hR.isPrime
  have hRP : R.LiesOver P.asIdeal := LiesOver.trans R Q P.asIdeal
  obtain ⟨h1, h2⟩ := (mem_spl_iff K E P).1 hP R ⟨hR.isPrime, hRP⟩
  exact ⟨Nat.dvd_one.1 (h1 ▸ ramificationIdx_below_dvd (R := 𝓞 K) Q R),
    Nat.dvd_one.1 (h2 ▸ inertiaDeg_below_dvd (R := 𝓞 K) Q R)⟩

omit [NumberField E] in
/-- An automorphism of `E` that fixes the prime ideal `Q` above `P ∈ Spl(L)` is the identity on
`L`. -/
theorem fixes [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} (hP : P ∈ Spl K L)
    {Q : Ideal (𝓞 E)} (hQ : Q ∈ primesOver P.asIdeal (𝓞 E)) {σ : Gal(E/K)} (hσ : σ • Q = Q)
    (x : L) : σ (algebraMap L E x) = algebraMap L E x := by
  let τ : Gal(L/K) := AlgEquiv.restrictNormal σ L
  have hτ (y : L) : algebraMap L E (τ y) = σ (algebraMap L E y) :=
    AlgEquiv.restrictNormal_commutes σ L y
  have hO (y : 𝓞 L) : algebraMap (𝓞 L) (𝓞 E) (τ • y) = σ • algebraMap (𝓞 L) (𝓞 E) y :=
    RingOfIntegers.ext (hτ y)
  have hfix : τ • Q.under (𝓞 L) = Q.under (𝓞 L) := by
    ext y
    have h1 : algebraMap (𝓞 L) (𝓞 E) (τ⁻¹ • y) = σ⁻¹ • algebraMap (𝓞 L) (𝓞 E) y := by
      rw [eq_inv_smul_iff, ← hO, smul_inv_smul]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, under_def, Ideal.mem_comap, Ideal.mem_comap,
      h1, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]
  have h1 : τ = 1 := eq_one_of_fix hP (under_over L E hQ) hfix
  rw [← hτ, h1]; rfl

/-- `Spl(E) = Spl(L) ∩ Spl(M)`, if an automorphism of `E` is the identity as soon as it is so on
`L` and on `M`. -/
theorem spl_compositum (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M E]
    [IsScalarTower K M E] [IsGalois K L] [IsGalois K M] [IsGalois K E]
    (hgen : ∀ σ : Gal(E/K), (∀ x : L, σ (algebraMap L E x) = algebraMap L E x) →
      (∀ x : M, σ (algebraMap M E x) = algebraMap M E x) → σ = 1) :
    Spl K E = Spl K L ∩ Spl K M := by
  refine Subset.antisymm (subset_inter (spl_tower K L E) (spl_tower K M E)) ?_
  rintro P ⟨hL, hM⟩
  refine (mem_spl_iff K E P).2 fun Q hQ ↦ ?_
  have h : MulAction.stabilizer Gal(E/K) Q = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦
      hgen σ (fixes K L E hL hQ hσ) (fixes K M E hM hQ hσ)
  have hc := card_decomposition K E P hQ
  rw [h, Subgroup.card_bot] at hc
  exact mul_eq_one.1 hc.symm

end Extension

/-! ### Step 3. Bauer's theorem -/

variable (K : Type*) [Field K] [NumberField K]

variable {K} in
/-- Two sets, one inside of the other, that differ by finitely many elements have the same
density. -/
theorem isLogSum_of_finite {A T : Set (HeightOneSpectrum (𝓞 K))} (h : A ⊆ T) (hf : (T \ A).Finite)
    {δ : ℝ} (hT : IsLogSum T δ) : IsLogSum A δ := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨C + (T \ A).ncard, fun s h1 h2 ↦ ?_⟩
  have e1 := hC s h1 h2
  have e2 := primeSum_mono h h1
  have e3 := primeSum_le_add (A := T) (T := A) (F := T \ A)
    (by rw [union_sdiff_self]; exact subset_union_right) h1
  have e4 := primeSum_finite hf (s := s) (by linarith)
  rw [abs_le] at e1 ⊢
  constructor <;> linarith

variable {K} {Ω : Type*} [Field Ω] [Algebra K Ω] (L M : IntermediateField K Ω)
  [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L] [IsGalois K M]

omit [IsGalois K L] [IsGalois K M] in
variable {L M} in
theorem spl_anti (h : L ≤ M) : Spl K M ⊆ Spl K L := by
  have : NumberField L := NumberField.of_module_finite K L
  have : NumberField M := NumberField.of_module_finite K M
  let : Algebra L M := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  exact spl_tower K L M

/-- `Spl(LM) = Spl(L) ∩ Spl(M)`. -/
theorem spl_sup : Spl K (L ⊔ M : IntermediateField K Ω) = Spl K L ∩ Spl K M := by
  have : NumberField L := NumberField.of_module_finite K L
  have : NumberField M := NumberField.of_module_finite K M
  have : NumberField (L ⊔ M : IntermediateField K Ω) := NumberField.of_module_finite K _
  let : Algebra L (L ⊔ M : IntermediateField K Ω) :=
    (IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ M)).toRingHom.toAlgebra
  let : Algebra M (L ⊔ M : IntermediateField K Ω) :=
    (IntermediateField.inclusion (le_sup_right : M ≤ L ⊔ M)).toRingHom.toAlgebra
  have : IsScalarTower K L (L ⊔ M : IntermediateField K Ω) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  have : IsScalarTower K M (L ⊔ M : IntermediateField K Ω) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  refine spl_compositum K L _ M fun σ hL hM ↦ ?_
  -- the elements fixed by `σ` form a field that contains `L` and `M`
  let F := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hF (x : (L ⊔ M : IntermediateField K Ω)) : x ∈ F ↔ σ x = x := by
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun h ↦ h σ (Subgroup.mem_zpowers σ), fun h τ hτ ↦ ?_⟩
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal((L ⊔ M : IntermediateField K Ω)/K) x :=
      (Subgroup.zpowers_le).2 h
    exact this hτ
  have hle : L ⊔ M ≤ IntermediateField.lift F := by
    refine sup_le (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact (IntermediateField.mem_lift ⟨x, le_sup_left (a := L) (b := M) hx⟩).2
        ((hF _).2 (hL ⟨x, hx⟩))
    · exact (IntermediateField.mem_lift ⟨x, le_sup_right (a := L) (b := M) hx⟩).2
        ((hF _).2 (hM ⟨x, hx⟩))
  exact AlgEquiv.ext fun x ↦ (hF x).1 ((IntermediateField.mem_lift x).1 (hle x.2))

/-- Part (b), Bauer's theorem. -/
theorem bauer : L ≤ M ↔ (Spl K M \ Spl K L).Finite := by
  have : NumberField L := NumberField.of_module_finite K L
  have : NumberField M := NumberField.of_module_finite K M
  have : NumberField (L ⊔ M : IntermediateField K Ω) := NumberField.of_module_finite K _
  constructor
  · intro h
    rw [sdiff_eq_empty.2 (spl_anti h)]; exact finite_empty
  · intro h
    have hdiff : (Spl K M \ Spl K (L ⊔ M : IntermediateField K Ω)).Finite := by
      rw [spl_sup]; exact h.subset fun P hP ↦ ⟨hP.1, fun h' ↦ hP.2 ⟨h', hP.1⟩⟩
    have hsub : Spl K (L ⊔ M : IntermediateField K Ω) ⊆ Spl K M := by
      rw [spl_sup]; exact inter_subset_right
    have h1 := (isLogSum_of_finite hsub hdiff (spl_isLogSum K M)).hasDensity
    have h2 := (spl_isLogSum K (L ⊔ M : IntermediateField K Ω)).hasDensity
    have h3 := h1.unique h2
    rw [one_div, one_div, inv_inj, Nat.cast_inj] at h3
    have h4 : M = L ⊔ M := IntermediateField.eq_of_le_of_finrank_eq le_sup_right h3
    exact h4 ▸ le_sup_left

/-- In `K` itself every prime ideal splits completely. -/
theorem spl_bot : Spl K (⊥ : IntermediateField K Ω) = univ := by
  have : NumberField (⊥ : IntermediateField K Ω) := NumberField.of_module_finite K _
  refine eq_univ_of_forall fun P ↦ ?_
  have h := card_over K (⊥ : IntermediateField K Ω) P
  rw [IntermediateField.finrank_bot] at h
  change _ = _
  rw [IntermediateField.finrank_bot]
  exact le_antisymm h.2 h.1

universe u v w

/-- `nt.dedekind-zeta.split.proof`: part (a), part (b), and the two consequences. The fields `L`
and `M` of (b) are finite Galois extensions of `K` inside of any extension field `Ω` of `K`, for
example an algebraic closure. -/
theorem split (K : Type u) [Field K] [NumberField K] :
    (∀ (L : Type v) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      HasDensity (Spl K L) (1 / finrank K L)) ∧
    ∀ (Ω : Type w) [Field Ω] [Algebra K Ω] (L M : IntermediateField K Ω)
      [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L] [IsGalois K M],
      (L ≤ M ↔ (Spl K M \ Spl K L).Finite) ∧
      (L = M ↔ (Spl K L \ Spl K M ∪ Spl K M \ Spl K L).Finite) ∧
      ((Spl K L)ᶜ.Finite → L = ⊥) := by
  refine ⟨fun L _ _ _ _ ↦ ?_, fun Ω _ _ L M _ _ _ _ ↦ ⟨bauer L M, ?_, fun h ↦ ?_⟩⟩
  · have : NumberField L := NumberField.of_module_finite K L
    exact (spl_isLogSum K L).hasDensity
  · rw [finite_union, ← bauer L M, ← bauer M L]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
  · refine le_bot_iff.1 ((bauer L ⊥).2 ?_)
    rw [spl_bot, ← compl_eq_univ_sdiff]; exact h

end Arche.Lessons.DedekindZeta.Split
