import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # Finitely many number fields with a bounded discriminant -/

namespace Arche.Lessons.Frobenius.Hermite

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Real NNReal ENNReal IntermediateField

section Field

variable (K : Type*) [Field K] [NumberField K]

/-- Step 1. The quotient of consecutive values of `n ^ n / n!` is at least `2`. -/
lemma growth (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ^ (n - 1) ≤ n ^ n / n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have b : (2 : ℝ) ≤ (1 + 1 / n) ^ n := by
      have := one_add_mul_le_pow (a := (1 / n : ℝ)) (by
        have : (0 : ℝ) ≤ 1 / n := by positivity
        linarith) n
      rwa [mul_one_div_cancel n0.ne', one_add_one_eq_two] at this
    have q : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (n + 1).factorial =
        (1 + 1 / n) ^ n * (n ^ n / n.factorial) := by
      have : (1 + 1 / n : ℝ) * n = n + 1 := by field_simp
      rw [← mul_div_assoc, ← mul_pow, this, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [q, show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ, mul_comm]
    gcongr

/-- Step 1. The degree is bounded in terms of the discriminant. -/
theorem step1 {D : ℕ} (hD : |discr K| ≤ D) : finrank ℚ K ≤ 4 * D := by
  set n := finrank ℚ K with hn
  have n1 : 1 ≤ n := finrank_pos
  have mink := abs_discr_ge' K
  rw [← hn] at mink
  have r2 : 2 * nrComplexPlaces K ≤ n := by
    have := card_add_two_mul_card_eq_rank K
    omega
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_le_four
  have a1 : (1 : ℝ) ≤ 4 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith
  have fac : (0 : ℝ) < n.factorial := by positivity
  -- `(π / 4) ^ n (n ^ n / n!) ^ 2 ≤ |d|`
  have h1 : (π / 4) ^ n * (n ^ n / n.factorial : ℝ) ^ 2 ≤ |discr K| := by
    refine le_trans ?_ mink
    have : (π / 4) ^ n * (n ^ n / n.factorial : ℝ) ^ 2 =
        (n : ℝ) ^ (2 * n) / ((4 / π) ^ n * n.factorial ^ 2) := by
      rw [div_pow, div_pow, div_pow, ← pow_mul, mul_comm n 2]
      field_simp
    rw [this]
    gcongr
  have h2 : ((3 : ℝ) / 4) ^ n * (2 ^ (n - 1)) ^ 2 ≤ D := by
    refine le_trans ?_ (h1.trans (by exact_mod_cast hD))
    have := growth n n1
    gcongr
  have h3 : ((3 : ℝ) / 4) ^ n * (2 ^ (n - 1)) ^ 2 = 3 ^ n / 4 := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, ← pow_mul, mul_comm m 2, pow_mul, div_pow, pow_succ 4]
    norm_num
    field_simp
  rw [h3, div_le_iff₀ (by norm_num)] at h2
  have h4 : 3 ^ n ≤ 4 * D := by rw [mul_comm]; exact_mod_cast h2
  exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans h4

/-- The constant of Step 2. -/
noncomputable def B (D : ℕ) : ℝ≥0 := NNReal.sqrt D * 2 ^ (4 * D) + 1

/-- Step 2. The covolume of the lattice of integers, times `2 ^ n`, is less than the constant. -/
theorem covolume {D : ℕ} (hD : |discr K| ≤ D) : minkowskiBound K ↑1 < B D := by
  have : NNReal.sqrt D * 2 ^ (4 * D) < B D := lt_add_of_pos_right _ zero_lt_one
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr this)
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank,
    volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show ((NNReal.sqrt D : ℝ≥0) : ℝ≥0∞) = 1 * NNReal.sqrt D by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs, NNReal.coe_natCast,
      ← Int.cast_natCast, Int.cast_le]
  · exact one_le_two
  · exact step1 K hD

/-- Step 2. An integer that is small at all places except `w₀`. -/
theorem step2 {D : ℕ} (hD : |discr K| ≤ D) (w₀ : InfinitePlace K) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ (∀ w, w ≠ w₀ → w a < 1) ∧ w₀ a ≤ B D + 1 ∧
      (IsReal w₀ ∨ |(w₀.embedding a).re| < 1) := by
  classical
  have bound := covolume K hD
  rcases isReal_or_isComplex w₀ with hw | hw
  · let f : InfinitePlace K → ℝ≥0 := fun w => if w = w₀ then B D else 1
    have vol : minkowskiBound K ↑1 < volume (convexBodyLT K f) := by
      have : volume (convexBodyLT K f) = convexBodyLTFactor K * B D := by
        rw [convexBodyLT_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀),
          Finset.prod_eq_one fun w hw => by simp [f, Finset.ne_of_mem_erase hw]]
        simp [f, mult, hw]
      rw [this]
      refine bound.trans_le ?_
      conv_lhs => rw [← one_mul (B D : ℝ≥0∞)]
      gcongr
      exact_mod_cast one_le_convexBodyLTFactor K
    obtain ⟨a, a0, ha⟩ := exists_ne_zero_mem_ringOfIntegers_lt K vol
    refine ⟨a, a0, fun w ne => by simpa [f, ne] using ha w, ?_, Or.inl hw⟩
    have : w₀ a < B D := by simpa [f] using ha w₀
    linarith
  · let f : InfinitePlace K → ℝ≥0 := fun w => if w = w₀ then NNReal.sqrt (B D) else 1
    have vol : minkowskiBound K ↑1 < volume (convexBodyLT' K f ⟨w₀, hw⟩) := by
      have : volume (convexBodyLT' K f ⟨w₀, hw⟩) = convexBodyLT'Factor K * B D := by
        rw [convexBodyLT'_volume, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w₀),
          Finset.prod_eq_one fun w hw => by simp [f, Finset.ne_of_mem_erase hw]]
        simp [f, mult, not_isReal_iff_isComplex.mpr hw]
      rw [this]
      refine bound.trans_le ?_
      conv_lhs => rw [← one_mul (B D : ℝ≥0∞)]
      gcongr
      exact_mod_cast one_le_convexBodyLT'Factor K
    obtain ⟨a, a0, ha, re, im⟩ := exists_ne_zero_mem_ringOfIntegers_lt' K ⟨w₀, hw⟩ vol
    refine ⟨a, a0, fun w ne => by simpa [f, ne] using ha w ne, ?_, Or.inr re⟩
    have im' : |(w₀.embedding a).im| < B D := by
      have e : ((f w₀ : ℝ≥0) : ℝ) ^ 2 = B D := by
        rw [← NNReal.coe_pow]; simp [f]
      rwa [e] at im
    rw [← norm_embedding_eq]
    have re' : |(w₀.embedding a).re| < 1 := re
    linarith [Complex.norm_le_abs_re_add_abs_im (w₀.embedding a)]

variable {K}

/-- Step 3. Such an integer generates the field. -/
theorem step3 {a : 𝓞 K} (a0 : a ≠ 0) {w₀ : InfinitePlace K} (small : ∀ w, w ≠ w₀ → w a < 1)
    (h : IsReal w₀ ∨ |(w₀.embedding a).re| < 1) : ℚ⟮(a : K)⟯ = ⊤ := by
  classical
  -- the norm has an absolute value of at least `1`
  have large : 1 ≤ w₀ a := by
    by_contra! lt
    have all (w : InfinitePlace K) : w a < 1 := by
      by_cases e : w = w₀
      · rwa [e]
      · exact small w e
    have norm : (1 : ℝ) ≤ |Algebra.norm ℚ (a : K)| := by
      rw [← Algebra.coe_norm_int]
      push_cast
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr a0)
    have prod := prod_eq_abs_norm (a : K)
    have : ∏ w : InfinitePlace K, w a ^ mult w < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
      have lt' : w₀ (a : K) ^ mult w₀ < 1 := pow_lt_one₀ (apply_nonneg _ _) lt mult_pos.ne'
      refine (mul_le_of_le_one_right (by positivity) ?_).trans_lt lt'
      exact Finset.prod_le_one₀ (fun w _ => by positivity)
        fun w _ => pow_le_one₀ (apply_nonneg _ _) (all w).le
    rw [prod] at this
    push_cast at this norm
    linarith
  -- the embedding of `w₀` is the only one with its value at `a`
  rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun x => IsAlgClosed.splits _) _
    w₀.embedding.toRatAlgHom]
  intro ψ hψ
  have hψ : w₀.embedding a = ψ a := hψ
  have same : InfinitePlace.mk ψ.toRingHom = w₀ := by
    by_contra ne
    have := small _ ne
    rw [InfinitePlace.apply] at this
    rw [← norm_embedding_eq, hψ] at large
    exact absurd this (not_lt.mpr large)
  have eq : w₀.embedding = ψ.toRingHom := by
    have e := same.symm
    rw [← mk_embedding w₀, mk_eq_iff] at e
    rcases e with e | e
    · exact e
    · rcases h with real | re
      · rwa [conjugate_embedding_eq_of_isReal real] at e
      · -- otherwise `σ₁(a)` is real and has an absolute value less than `1`
        exfalso
        have conj : (starRingEnd ℂ) (w₀.embedding a) = w₀.embedding a := by
          rw [hψ]; conv_rhs => rw [← AlgHom.coe_toRingHom ψ]
          rw [← hψ]
          exact DFunLike.congr_fun e (a : K)
        have im := Complex.conj_eq_iff_im.mp conj
        have := Complex.norm_le_abs_re_add_abs_im (w₀.embedding a)
        rw [im, abs_zero, add_zero, norm_embedding_eq] at this
        linarith
  exact AlgHom.ext fun x => DFunLike.congr_fun eq x

end Field

/-- nt.frobenius.hermite.proof. -/
theorem hermite (D : ℕ) :
    {K : IntermediateField ℚ ℂ | ∃ _ : NumberField K, |discr K| ≤ D}.Finite := by
  -- Step 4. The polynomials of bounded degree with bounded coefficients, and their roots
  let M : ℕ := ⌈((B D : ℝ) + 1) ^ (4 * D) * 2 ^ (4 * D)⌉₊
  have fin := Polynomial.bUnion_roots_finite (algebraMap ℤ ℂ) (4 * D)
    (Set.finite_Icc (-M : ℤ) M)
  refine (fin.image fun x => ℚ⟮x⟯).subset ?_
  rintro K ⟨_, hK⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨a, a0, small, large, h⟩ := step2 K hK w₀
  have gen := step3 a0 small h
  have deg := step1 K hK
  have int := a.isIntegral_coe
  have monic := minpoly.monic int
  have mapped := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have B0 : (0 : ℝ) ≤ B D := (B D).2
  have bound (φ : K →+* ℂ) : ‖φ a‖ ≤ B D + 1 := by
    change InfinitePlace.mk φ a ≤ _
    by_cases e : InfinitePlace.mk φ = w₀
    · rwa [e]
    · linarith [small _ e]
  refine ⟨(a : K), ?_, ?_⟩
  · simp_rw [Set.mem_iUnion]
    refine ⟨minpoly ℤ (a : K), ⟨?_, fun i => ?_⟩, ?_⟩
    · rw [← monic.natDegree_map (algebraMap ℤ ℚ), ← mapped,
        (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a : K)).mp gen]
      exact deg
    · have c := Embeddings.coeff_bdd_of_norm_le bound i
      rw [mapped, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs,
        max_eq_left (by linarith)] at c
      have c' : ((|(minpoly ℤ (a : K)).coeff i| : ℤ) : ℝ) ≤ M := by
        push_cast
        refine (c.trans ?_).trans (Nat.le_ceil _)
        have : ((finrank ℚ K).choose (finrank ℚ K / 2) : ℝ) ≤ 2 ^ (4 * D) := by
          exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos deg)
        gcongr
        linarith
      exact Set.mem_Icc.mpr (abs_le.mp (by exact_mod_cast c'))
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (monic.map _).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (Polynomial.aeval_algebraMap_eq_zero_iff ℂ (a : K) _).mpr (minpoly.aeval ℤ (a : K))
  · have := congrArg IntermediateField.lift gen
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin, Set.image_singleton] at this
    exact this

end Arche.Lessons.Frobenius.Hermite
