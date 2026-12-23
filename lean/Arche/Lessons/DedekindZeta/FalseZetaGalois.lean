import Arche.Lessons.DedekindZeta.Split
import Arche.Lessons.DedekindZeta.SharedPrimes
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The paragraph "What is true" of `nt.dedekind-zeta.false-zeta.witness`: finite Galois
extensions of the rational numbers with the same zeta function are isomorphic. -/

namespace Arche.Lessons.DedekindZeta.FalseZetaGalois
open NumberField Ideal IsDedekindDomain Module Filter
noncomputable section

/-- The number of the ideals with the norm `n`. -/
def count (L : Type*) [Field L] [NumberField L] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 L) // absNorm I = n}

lemma abscissa (K : Type*) [Field K] [NumberField K] :
    LSeries.abscissaOfAbsConv (fun n => (count K n : ℂ)) < ⊤ := by
  have two : 1 < (2 : ℂ).re := by norm_num
  have : LSeriesSummable (fun n => (count K n : ℂ)) 2 := by
    by_contra h
    exact ((Euler.euler K).2.1 2 two).2 (tsum_eq_zero_of_not_summable h)
  exact this.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

/-- From the zeta function one reads the number of the ideals with a given norm. -/
lemma count_eq {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
    (h : ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta M s) {n : ℕ} (hn : n ≠ 0) :
    count L n = count M n := by
  have := LSeries.eq_of_LSeries_eventually_eq (f := fun n => (count L n : ℂ))
    (g := fun n => (count M n : ℂ)) (abscissa L) (abscissa M) (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact h x (by simpa using hx)) hn
  exact Nat.cast_injective this

/-- Isomorphic fields have the same numbers of ideals. -/
lemma count_congr {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M] (e : L ≃+* M)
    (n : ℕ) : count L n = count M n := by
  let f : 𝓞 L ≃+* 𝓞 M := RingOfIntegers.mapRingEquiv e
  let g : Ideal (𝓞 L) ≃ Ideal (𝓞 M) :=
    { toFun := fun I => I.comap (f.symm : 𝓞 M →+* 𝓞 L)
      invFun := fun J => J.comap (f : 𝓞 L →+* 𝓞 M)
      left_inv := fun I => by ext x; simp
      right_inv := fun J => by
        ext x
        change f (f.symm x) ∈ J ↔ _
        rw [f.apply_symm_apply] }
  refine Nat.card_congr (g.subtypeEquiv fun I => ?_)
  have : absNorm (g I) = absNorm I := by
    rw [absNorm_apply, absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    refine Nat.card_congr (Ideal.quotientEquiv _ _ f.symm ?_).toEquiv
    ext x
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro hx
      exact ⟨f x, by simpa [g] using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [this]

/-- An ideal inside of another one with the same norm is equal to it. -/
lemma eq_of_norm {L : Type*} [Field L] [NumberField L] {I J : Ideal (𝓞 L)} (h : I ≤ J) (hI : I ≠ ⊥)
    (e : absNorm I = absNorm J) : I = J := by
  obtain ⟨C, rfl⟩ := dvd_iff_le.mpr h
  have J0 : absNorm J ≠ 0 := by
    rw [Ne, absNorm_eq_zero_iff]; rintro rfl; simp at hI
  rw [map_mul] at e
  have : absNorm C = 1 := by
    apply mul_left_cancel₀ J0; rw [e, mul_one]
  rw [absNorm_eq_one_iff.mp this, mul_top]

/-- A prime ideal of the rational numbers has a prime number as its norm, and is given by it. -/
lemma prime_norm (P : HeightOneSpectrum (𝓞 ℚ)) :
    (absNorm P.asIdeal).Prime ∧ P.asIdeal = span {((absNorm P.asIdeal : ℕ) : 𝓞 ℚ)} := by
  obtain ⟨p, hp⟩ := SharedPrimes.prime_exists P
  have norm : absNorm (span {((p : ℕ) : 𝓞 ℚ)}) = p := by
    rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one]
  have p0 : span {((p : ℕ) : 𝓞 ℚ)} ≠ ⊥ := by simpa using p.2.ne_zero
  have mem : ((p : ℕ) : 𝓞 ℚ) ∈ P.asIdeal := by
    have : ((p : ℕ) : ℤ) ∈ P.asIdeal.under ℤ := by
      rw [← hp.2.over]; exact mem_span_singleton_self _
    simpa [under_def, mem_comap] using this
  have le : span {((p : ℕ) : 𝓞 ℚ)} ≤ P.asIdeal := (span_singleton_le_iff_mem _).mpr mem
  have d := absNorm_dvd_absNorm_of_le le
  rw [norm] at d
  have e : absNorm P.asIdeal = p :=
    ((Nat.dvd_prime p.2).mp d).resolve_left (mt absNorm_eq_one_iff.mp P.isPrime.ne_top)
  exact ⟨by rw [e]; exact p.2, by rw [e]; exact (eq_of_norm le p0 (norm.trans e.symm)).symm⟩

lemma norm_injective {P P' : HeightOneSpectrum (𝓞 ℚ)} (h : absNorm P.asIdeal = absNorm P'.asIdeal) :
    P = P' := by
  apply HeightOneSpectrum.ext
  rw [(prime_norm P).2, (prime_norm P').2, h]

section
variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

/-- If `L` and `M` have the same numbers of ideals, then a prime number that splits completely in
`L` and does not divide the discriminant of the Galois extension `M` splits completely in `M`. -/
lemma spl_transfer [IsGalois ℚ M] (h : ∀ n ≠ 0, count L n = count M n)
    {P : HeightOneSpectrum (𝓞 ℚ)} (hP : P ∈ Split.Spl ℚ L)
    (hd : ¬ ((absNorm P.asIdeal : ℕ) : ℤ) ∣ discr M) : P ∈ Split.Spl ℚ M := by
  have pr := (prime_norm P).1
  -- an ideal of `L` with the norm `p`
  have := P.isPrime.isMaximal P.ne_bot
  obtain ⟨⟨Q, hQ⟩⟩ := P.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have hQ1 := hQ.1
  have hQ2 := hQ.2
  have f1 := ((Split.mem_spl_iff ℚ L P).mp hP Q hQ).2
  have nQ : absNorm Q = absNorm P.asIdeal := by
    rw [← absNorm_pow_inertiaDeg P.asIdeal Q, f1, pow_one]
  have pos : 0 < count L (absNorm P.asIdeal) := by
    have : Finite {I : Ideal (𝓞 L) // absNorm I = absNorm P.asIdeal} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq _
    exact Nat.card_pos_iff.mpr ⟨⟨⟨Q, nQ⟩⟩, this⟩
  -- so there is one in `M`
  rw [h _ pr.ne_zero] at pos
  obtain ⟨⟨⟨I, hI⟩⟩, -⟩ := Nat.card_pos_iff.mp pos
  have hIp : I.IsPrime := isPrime_of_irreducible_absNorm (by rw [hI]; exact pr)
  let R : HeightOneSpectrum (𝓞 M) := ⟨I, hIp, by
    rintro rfl; rw [absNorm_bot] at hI; exact pr.ne_zero hI.symm⟩
  have mem := Split.mem_aboveSpl (K := ℚ) M (Q := R) (by
    change (absNorm I).Prime; rw [hI]; exact pr) (by
    change ¬ ((absNorm I : ℕ) : ℤ) ∣ discr M; rw [hI]; exact hd)
  have : R.under (𝓞 ℚ) = P := by
    apply norm_injective
    have a := Split.norm_eq (K := ℚ) M R
    have b := (prime_norm (R.under (𝓞 ℚ))).1
    have a' : absNorm (R.under (𝓞 ℚ)).asIdeal ^ R.asIdeal.inertiaDeg (𝓞 ℚ) =
      absNorm P.asIdeal := a.trans hI
    have := (Nat.Prime.eq_one_or_self_of_dvd pr _ (a' ▸ dvd_pow_self _ (by
      intro h0; rw [h0, pow_zero] at a'; exact pr.ne_one a'.symm)))
    exact this.resolve_left b.ne_one
  rw [← this]; exact mem

lemma finite_divisors (d : ℤ) (hd : d ≠ 0) :
    {P : HeightOneSpectrum (𝓞 ℚ) | ((absNorm P.asIdeal : ℕ) : ℤ) ∣ d}.Finite := by
  refine Set.Finite.of_finite_image (f := fun P => absNorm P.asIdeal)
    ((Finset.finite_toSet d.natAbs.divisors).subset ?_) fun _ _ _ _ h => norm_injective h
  rintro _ ⟨P, hP, rfl⟩
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hP, by simpa using hd⟩

/-- Two finite Galois extensions of `ℚ` with the same zeta function are isomorphic. -/
theorem galois (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M]
    [IsGalois ℚ L] [IsGalois ℚ M]
    (h : ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta M s) : Nonempty (L ≃+* M) := by
  let Ω := AlgebraicClosure ℚ
  let i : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let j : M →ₐ[ℚ] Ω := IsAlgClosed.lift
  let eL : L ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  let eM : M ≃ₐ[ℚ] j.fieldRange := AlgEquiv.ofInjectiveField j
  have : FiniteDimensional ℚ i.fieldRange := eL.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ j.fieldRange := eM.toLinearEquiv.finiteDimensional
  have : NumberField i.fieldRange := NumberField.of_module_finite ℚ _
  have : NumberField j.fieldRange := NumberField.of_module_finite ℚ _
  have : IsGalois ℚ i.fieldRange := IsGalois.of_algEquiv eL
  have : IsGalois ℚ j.fieldRange := IsGalois.of_algEquiv eM
  have c (n : ℕ) (hn : n ≠ 0) : count i.fieldRange n = count j.fieldRange n := by
    rw [← count_congr eL.toRingEquiv, ← count_congr eM.toRingEquiv, count_eq h hn]
  have e : i.fieldRange = j.fieldRange := by
    refine (((Split.split.{0, 0, 0} ℚ).2 Ω i.fieldRange j.fieldRange).2.1).mpr ?_
    refine ((finite_divisors _ (discr_ne_zero i.fieldRange)).union
      (finite_divisors _ (discr_ne_zero j.fieldRange))).subset ?_
    rintro P (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; by_contra hd; exact h2 (spl_transfer c h1 hd)
    · left; by_contra hd; exact h2 (spl_transfer (fun n hn => (c n hn).symm) h1 hd)
  exact ⟨(eL.trans ((IntermediateField.equivOfEq e).trans eM.symm)).toRingEquiv⟩
end

end
end Arche.Lessons.DedekindZeta.FalseZetaGalois
