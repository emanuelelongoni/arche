import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! The Dedekind zeta function converges for `Re s > 1` and is a product over the prime ideals
(`nt.dedekind-zeta.euler`). -/

namespace Arche.Lessons.DedekindZeta.Euler

open Filter Topology NumberField Ideal IsDedekindDomain Module

open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

variable {K} in
/-- The norm of a nonzero prime ideal. -/
noncomputable def N (P : HeightOneSpectrum (𝓞 K)) : ℕ := absNorm P.asIdeal

/-- The prime ideals that contain the number `p`. -/
def above (p : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {P | (p : 𝓞 K) ∈ P.asIdeal}

/-! ### Step 1. The prime ideals above a prime number -/

omit [NumberField K] in
variable {K} in
theorem mem_above {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ above K p ↔ P.asIdeal ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by
  have hmax : (span {(p : ℤ)}).IsMaximal :=
    ((span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hp)).isMaximal (by simpa using hp.ne_zero)
  have h1 : P ∈ above K p ↔ span {(p : ℤ)} ≤ P.asIdeal.under ℤ := by
    rw [span_singleton_le_iff_mem, under_def, Ideal.mem_comap]
    simp [above]
  have : P.asIdeal.IsPrime := P.isPrime
  rw [h1]
  constructor
  · intro h
    exact ⟨P.isPrime, ⟨hmax.eq_of_le (IsPrime.under ℤ P.asIdeal).ne_top h⟩⟩
  · rintro ⟨-, h⟩
    exact h.over.le

theorem image_above {p : ℕ} (hp : p.Prime) :
    HeightOneSpectrum.asIdeal '' above K p = primesOver (span {(p : ℤ)}) (𝓞 K) := by
  ext Q
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (mem_above hp P).1 hP
  · intro hQ
    have h0 : Q ≠ ⊥ := ne_bot_of_mem_primesOver (by simpa using hp.ne_zero) hQ
    exact ⟨⟨Q, hQ.1, h0⟩, (mem_above hp _).2 hQ, rfl⟩

/-- `e₁f₁ + ⋯ + e_g f_g = n` and `e_i, f_i ≥ 1` give `1 ≤ g ≤ n`. -/
theorem above_card {p : ℕ} (hp : p.Prime) :
    (above K p).Finite ∧ 1 ≤ (above K p).ncard ∧ (above K p).ncard ≤ finrank ℚ K := by
  classical
  have hprime : (span {(p : ℤ)}).IsPrime :=
    (span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have hmax : (span {(p : ℤ)}).IsMaximal := hprime.isMaximal (by simpa using hp.ne_zero)
  have hfin : (primesOver (span {(p : ℤ)}) (𝓞 K)).Finite := IsDedekindDomain.primesOver_finite _ _
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun _ _ h ↦ HeightOneSpectrum.ext h
  have hc : (above K p).ncard = (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard := by
    rw [← image_above K hp, Set.ncard_image_of_injective _ hinj]
  refine ⟨Set.Finite.of_finite_image (by rwa [image_above K hp]) hinj.injOn, ?_, ?_⟩
  · rw [hc]; exact IsDedekindDomain.one_le_primesOver_ncard _ _
  · have : Fintype (primesOver (span {(p : ℤ)}) (𝓞 K)) := hfin.fintype
    have h := sum_ramification_inertia_eq_finrank (span {(p : ℤ)}) (𝓞 K)
    rw [RingOfIntegers.rank] at h
    rw [hc, ← h, ← Set.fintypeCard_eq_ncard, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun Q _ ↦ ?_
    have : Q.1.IsPrime := Q.2.1
    exact Nat.mul_pos (Q.1.ramificationIdx_pos ℤ) (Q.1.inertiaDeg_pos ℤ)

variable {K} in
/-- The norm of a prime ideal above `p` is a power of `p`. -/
theorem norm_above {p : ℕ} (hp : p.Prime) {P : HeightOneSpectrum (𝓞 K)} (hP : P ∈ above K p) :
    ∃ f, 1 ≤ f ∧ N P = p ^ f := by
  have h := (mem_above hp P).1 hP
  have := h.1
  have := h.2
  exact ⟨P.asIdeal.inertiaDeg ℤ, P.asIdeal.inertiaDeg_pos ℤ,
    (pow_inertiaDeg p P.asIdeal).symm⟩

variable {K} in
/-- Each prime ideal contains exactly one prime number. -/
theorem existsUnique_prime (P : HeightOneSpectrum (𝓞 K)) : ∃! p : ℕ, p.Prime ∧ P ∈ above K p := by
  have h1 : N P ≠ 1 := fun h ↦ P.isPrime.ne_top (absNorm_eq_one_iff.1 h)
  have hN : ∃ q : ℕ, q.Prime ∧ P ∈ above K q := by
    have hmem : ((N P : ℕ) : 𝓞 K) ∈ P.asIdeal := absNorm_mem P.asIdeal
    have h0 : N P ≠ 0 := by
      rw [N, Ne, absNorm_eq_zero_iff]; exact P.ne_bot
    have key : ∀ m : ℕ, m ≠ 0 → (m : 𝓞 K) ∈ P.asIdeal → ∃ q : ℕ, q.Prime ∧ P ∈ above K q := by
      intro m
      induction m using Nat.recOnMul with
      | zero => exact fun h ↦ absurd rfl h
      | one => exact fun _ h ↦ absurd ((eq_top_iff_one _).2 (by simpa using h)) P.isPrime.ne_top
      | prime q hq => exact fun _ h ↦ ⟨q, hq, h⟩
      | mul a b ha hb =>
        intro h h'
        rw [Nat.cast_mul] at h'
        rcases P.isPrime.mem_or_mem h' with h'' | h''
        · exact ha (left_ne_zero_of_mul h) h''
        · exact hb (right_ne_zero_of_mul h) h''
    exact key _ h0 hmem
  obtain ⟨q, hq, hPq⟩ := hN
  refine ⟨q, ⟨hq, hPq⟩, fun r ⟨hr, hPr⟩ ↦ ?_⟩
  obtain ⟨f, hf, e⟩ := norm_above hq hPq
  obtain ⟨g, hg, e'⟩ := norm_above hr hPr
  have : r ∣ q ^ f := by rw [← e, e']; exact dvd_pow_self _ (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow this)

variable {K} in
theorem two_le_N (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ N P := by
  obtain ⟨p, ⟨hp, hP⟩, -⟩ := existsUnique_prime P
  obtain ⟨f, hf, e⟩ := norm_above hp hP
  rw [e]
  exact hp.two_le.trans (Nat.le_self_pow (by omega) p)

/-! ### Step 2. Multiply out finitely many factors -/

variable {K} in
/-- A nonzero prime ideal as a nonzero ideal. -/
def toIdeal (P : HeightOneSpectrum (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩

/-- The ideals all of whose prime factors belong to `S`. -/
def Smooth (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K))⁰ :=
  {I | ∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal ∣ (I : Ideal (𝓞 K)) → P ∈ S}

variable {K} in
theorem prime_of (P : HeightOneSpectrum (𝓞 K)) : Prime P.asIdeal :=
  Ideal.prime_of_isPrime P.ne_bot P.isPrime

variable {K} in
theorem smooth_empty : Smooth K ∅ = {1} := by
  ext I
  constructor
  · intro h
    by_contra hI
    have h1 : (I : Ideal (𝓞 K)) ≠ ⊤ := fun e ↦ hI (Subtype.ext (by simpa using e))
    obtain ⟨M, hM, hIM⟩ := exists_le_maximal _ h1
    have hM0 : M ≠ ⊥ := fun e ↦ nonZeroDivisors.coe_ne_zero I (le_bot_iff.1 (e ▸ hIM))
    exact absurd (h ⟨M, hM.isPrime, hM0⟩ (dvd_iff_le.2 hIM)) (Finset.notMem_empty _)
  · rintro rfl P h
    exact absurd (isUnit_of_dvd_one h) (prime_of P).not_isUnit

variable {K} in
/-- Unique factorisation: an ideal with prime factors in `S ∪ {P}` is `Pᵏ I` in exactly one
way. -/
theorem smooth_insert [DecidableEq (HeightOneSpectrum (𝓞 K))] {P : HeightOneSpectrum (𝓞 K)}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hP : P ∉ S) :
    ∃ e : ℕ × Smooth K S ≃ Smooth K (insert P S),
      ∀ k I, ((e (k, I) : (Ideal (𝓞 K))⁰)) = toIdeal P ^ k * I.1 := by
  have hdvd {Q : HeightOneSpectrum (𝓞 K)} (h : Q.asIdeal ∣ P.asIdeal) : Q = P := by
    refine HeightOneSpectrum.ext ?_
    exact associated_iff_eq.1 ((prime_of Q).associated_of_dvd (prime_of P) h)
  have hmem (k : ℕ) (I : Smooth K S) : toIdeal P ^ k * I.1 ∈ Smooth K (insert P S) := by
    intro Q hQ
    rw [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hQ
    rcases (prime_of Q).dvd_or_dvd hQ with h | h
    · exact Finset.mem_insert.2 (Or.inl (hdvd ((prime_of Q).dvd_of_dvd_pow h)))
    · exact Finset.mem_insert_of_mem (I.2 Q h)
  have hnot (I : Smooth K S) : ¬ P.asIdeal ∣ (I.1 : Ideal (𝓞 K)) := fun h ↦ hP (I.2 P h)
  refine ⟨Equiv.ofBijective (fun x ↦ ⟨toIdeal P ^ x.1 * x.2.1, hmem _ _⟩) ⟨?_, ?_⟩,
    fun _ _ ↦ rfl⟩
  · rintro ⟨k, I⟩ ⟨l, J⟩ h
    have h' : P.asIdeal ^ k * (I.1 : Ideal (𝓞 K)) = P.asIdeal ^ l * (J.1 : Ideal (𝓞 K)) :=
      congrArg (fun x ↦ ((x.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) h
    have hP0 : P.asIdeal ≠ 0 := P.ne_bot
    have hkl : k = l := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        rw [add_assoc, pow_add, mul_assoc] at h'
        have := mul_left_cancel₀ (pow_ne_zero k hP0) h'
        exact hnot I (this ▸ (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        rw [add_assoc, pow_add, mul_assoc] at h'
        have := mul_left_cancel₀ (pow_ne_zero l hP0) h'
        exact hnot J (this ▸ (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
    subst hkl
    have := mul_left_cancel₀ (pow_ne_zero k hP0) h'
    exact Prod.ext rfl (Subtype.ext (Subtype.ext this))
  · rintro ⟨I, hI⟩
    have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
    obtain ⟨k, J, hJ, e⟩ := (FiniteMultiplicity.of_prime_left (prime_of P) hI0)
      |>.exists_eq_pow_mul_and_not_dvd |> fun ⟨J, e, hJ⟩ ↦ (⟨_, J, hJ, e⟩ :
        ∃ k J, ¬ P.asIdeal ∣ J ∧ (I : Ideal (𝓞 K)) = P.asIdeal ^ k * J)
    have hJ0 : J ≠ 0 := fun h ↦ hI0 (by rw [e, h, mul_zero])
    refine ⟨(k, ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩, fun Q hQ ↦ ?_⟩), ?_⟩
    · rcases Finset.mem_insert.1 (hI Q (e ▸ dvd_mul_of_dvd_right hQ _)) with h | h
      · exact absurd (h ▸ hQ) hJ
      · exact h
    · exact Subtype.ext (Subtype.ext e.symm)

variable {K} in
/-- The finite product over the prime ideals in `S` is the sum over the ideals whose prime
factors belong to `S`. -/
theorem finite_product {F : Type*} [NormedField F] [CompleteSpace F]
    (f : (Ideal (𝓞 K))⁰ →* F) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hf : ∀ P ∈ S, ‖f (toIdeal P)‖ < 1) :
    Summable (fun I : Smooth K S ↦ ‖f I‖) ∧
      HasSum (fun I : Smooth K S ↦ f I) (∏ P ∈ S, (1 - f (toIdeal P))⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : Unique (Smooth K ∅) := by rw [smooth_empty]; exact Set.uniqueSingleton _
    have h1 : ((default : Smooth K ∅) : (Ideal (𝓞 K))⁰) = 1 :=
      smooth_empty.le (default : Smooth K ∅).2
    refine ⟨(hasSum_unique _).summable, ?_⟩
    have := hasSum_unique (fun I : Smooth K ∅ ↦ f I)
    rwa [h1, map_one] at this
  | insert P S hP ih =>
    obtain ⟨ih1, ih2⟩ := ih fun Q hQ ↦ hf Q (Finset.mem_insert_of_mem hQ)
    have hP1 := hf P (Finset.mem_insert_self _ _)
    obtain ⟨e, he⟩ := smooth_insert hP
    have hg : Summable fun k : ℕ ↦ ‖f (toIdeal P) ^ k‖ := by
      simpa using summable_geometric_of_lt_one (norm_nonneg _) hP1
    have h1 : Summable fun x : ℕ × Smooth K S ↦ ‖f (toIdeal P) ^ x.1 * f x.2‖ :=
      Summable.mul_norm (f := fun k : ℕ ↦ f (toIdeal P) ^ k) (g := fun I : Smooth K S ↦ f I) hg ih1
    have h2 : HasSum (fun x : ℕ × Smooth K S ↦ f (toIdeal P) ^ x.1 * f x.2)
        ((1 - f (toIdeal P))⁻¹ * ∏ Q ∈ S, (1 - f (toIdeal Q))⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hP1).mul ih2 h1.of_norm
    have hcomp (x : ℕ × Smooth K S) : f (e x) = f (toIdeal P) ^ x.1 * f x.2 := by
      rw [← map_pow, ← map_mul, ← he]
    rw [Finset.prod_insert hP]
    exact ⟨e.summable_iff.1 (by simpa [Function.comp_def, hcomp] using h1),
      e.hasSum_iff.1 (by simpa [Function.comp_def, hcomp] using h2)⟩

/-! ### Step 2, continued. Convergence, the product and the bound (c) -/

variable {K} in
theorem norm_pos (I : (Ideal (𝓞 K))⁰) : 0 < absNorm (I : Ideal (𝓞 K)) :=
  absNorm_pos_of_nonZeroDivisors I

/-- The multiplicative function `I ↦ N(I)⁻ˢ` on the nonzero ideals. -/
noncomputable def term (s : ℂ) : (Ideal (𝓞 K))⁰ →* ℂ where
  toFun I := (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' I J := by
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]

/-- The multiplicative function `I ↦ N(I)^{-σ}` for real `σ`. -/
noncomputable def realTerm (σ : ℝ) : (Ideal (𝓞 K))⁰ →* ℝ where
  toFun I := (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' I J := by
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

variable {K} in
theorem norm_term (s : ℂ) (I : (Ideal (𝓞 K))⁰) : ‖term K s I‖ = realTerm K s.re I := by
  change ‖(absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)‖ = (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re)
  rw [Complex.norm_natCast_cpow_of_pos (norm_pos I), Complex.neg_re]

variable {K} in
theorem term_ofReal (σ : ℝ) (I : (Ideal (𝓞 K))⁰) : term K σ I = (realTerm K σ I : ℂ) := by
  change (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(σ : ℂ)) =
    (((absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ) : ℝ) : ℂ)
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp

variable {K} in
theorem realTerm_nonneg (σ : ℝ) (I : (Ideal (𝓞 K))⁰) : 0 ≤ realTerm K σ I :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

variable {K} in
theorem realTerm_prime (σ : ℝ) (P : HeightOneSpectrum (𝓞 K)) :
    realTerm K σ (toIdeal P) = (N P : ℝ) ^ (-σ) := rfl

/-- For `m ≥ 2` and `σ > 0` the number `m^{-σ}` is less than `1`. -/
theorem rpow_lt {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) : (m : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hm) (by linarith)

theorem prime_term_lt {s : ℂ} (hs : 0 < s.re) (P : HeightOneSpectrum (𝓞 K)) :
    ‖term K s (toIdeal P)‖ < 1 := by
  rw [norm_term, realTerm_prime]; exact rpow_lt (two_le_N P) hs

/-- `ζ(σ)` as a real series. -/
noncomputable def zeta (σ : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-σ)

/-- `∏_{p < x} (1 - p^{-σ})⁻¹ ≤ ζ(σ)`. -/
theorem prime_product_le {σ : ℝ} (hσ : 1 < σ) (x : ℕ) :
    ∏ p ∈ x.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ zeta σ := by
  let g : ℕ →* ℝ :=
    { toFun := fun m ↦ (m : ℝ) ^ (-σ)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have h0 (m : ℕ) : 0 ≤ g m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : Summable g := Real.summable_nat_rpow.2 (by linarith)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := g)
    (fun {p} hp ↦ by
      rw [Real.norm_of_nonneg (h0 p)]; exact rpow_lt hp.two_le (by linarith)) x).2
  change ∏ p ∈ x.primesBelow, (1 - g p)⁻¹ ≤ ∑' m, g m
  rw [← h.tsum_eq]
  exact hsum.tsum_subtype_le _ _ h0

/-- At most `n` prime ideals belong to each prime number, and `N(P) ≥ p`. -/
theorem product_le {σ : ℝ} (hσ : 1 < σ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∏ P ∈ S, (1 - (N P : ℝ) ^ (-σ))⁻¹ ≤ zeta σ ^ finrank ℚ K := by
  classical
  choose q hq _ using fun P : HeightOneSpectrum (𝓞 K) ↦ existsUnique_prime P
  have hqN (P) : q P ≤ N P := by
    obtain ⟨f, hf, e⟩ := norm_above (hq P).1 (hq P).2
    rw [e]; exact Nat.le_self_pow (by omega) _
  let x := S.sup N + 1
  have hmaps : ∀ P ∈ S, q P ∈ x.primesBelow := fun P hP ↦
    Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_le ((hqN P).trans (Finset.le_sup hP)), (hq P).1⟩
  have hpos {m : ℕ} (hm : 2 ≤ m) : 0 < 1 - (m : ℝ) ^ (-σ) :=
    sub_pos.2 (rpow_lt hm (by linarith))
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  calc ∏ p ∈ x.primesBelow, ∏ P ∈ S with q P = p, (1 - (N P : ℝ) ^ (-σ))⁻¹
      ≤ ∏ p ∈ x.primesBelow, ((1 - (p : ℝ) ^ (-σ))⁻¹) ^ finrank ℚ K := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.prod_nonneg fun P _ ↦
          (inv_pos.2 (hpos (two_le_N P))).le) fun p hp ↦ ?_
        have hp' := (Nat.mem_primesBelow.1 hp).2
        have hc : 1 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ :=
          (one_le_inv₀ (hpos hp'.two_le)).2
            (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        have hcard : (S.filter fun P ↦ q P = p).card ≤ finrank ℚ K := by
          obtain ⟨h1, -, h2⟩ := above_card K hp'
          refine le_trans ?_ h2
          rw [Set.ncard_eq_toFinset_card _ h1]
          refine Finset.card_le_card fun P hP ↦ ?_
          rw [Set.Finite.mem_toFinset, ← (Finset.mem_filter.1 hP).2]
          exact (hq P).2
        refine le_trans ?_ (pow_le_pow_right₀ hc hcard)
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun P _ ↦ (inv_pos.2 (hpos (two_le_N P))).le) fun P hP ↦ ?_
        refine inv_anti₀ (hpos hp'.two_le) (sub_le_sub_left ?_ 1)
        have h1 : p ≤ N P := (Finset.mem_filter.1 hP).2 ▸ hqN P
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp'.pos) (by exact_mod_cast h1)
          (by linarith)
    _ = (∏ p ∈ x.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹) ^ finrank ℚ K := Finset.prod_pow _ _ _
    _ ≤ zeta σ ^ finrank ℚ K := by
        refine pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ ?_) (prime_product_le hσ x) _
        exact (inv_pos.2 (hpos (Nat.mem_primesBelow.1 hp).2.two_le)).le

/-- The real finite product is the sum over the smooth ideals. -/
theorem real_product {σ : ℝ} (hσ : 1 < σ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    HasSum (fun I : Smooth K S ↦ realTerm K σ I) (∏ P ∈ S, (1 - (N P : ℝ) ^ (-σ))⁻¹) :=
  (finite_product (realTerm K σ) S fun P _ ↦ by
    rw [Real.norm_of_nonneg (realTerm_nonneg _ _), realTerm_prime]
    exact rpow_lt (two_le_N P) (by linarith)).2

/-- `∑_{N(I) ≤ x} N(I)^{-σ} ≤ ζ(σ)ⁿ` for every finite set of ideals. -/
theorem partial_le {σ : ℝ} (hσ : 1 < σ) (T : Finset (Ideal (𝓞 K))⁰) :
    ∑ I ∈ T, realTerm K σ I ≤ zeta σ ^ finrank ℚ K := by
  classical
  let x := T.sup fun I ↦ absNorm (I : Ideal (𝓞 K))
  let S := (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) x).toFinset
  have hT (I) (hI : I ∈ T) : I ∈ Smooth K S := by
    intro P hP
    refine (Set.Finite.mem_toFinset _).2 ?_
    exact (Nat.le_of_dvd (norm_pos I) (map_dvd absNorm hP)).trans
      (Finset.le_sup (f := fun I : (Ideal (𝓞 K))⁰ ↦ absNorm (I : Ideal (𝓞 K))) hI)
  refine le_trans ?_ (product_le K hσ S)
  have h := sum_le_hasSum (T.attach.map ⟨fun I ↦ (⟨I.1, hT I.1 I.2⟩ : Smooth K S),
    fun I J h ↦ Subtype.ext (congrArg (fun x ↦ (x.1 : (Ideal (𝓞 K))⁰)) h)⟩)
    (fun I _ ↦ realTerm_nonneg σ I.1) (real_product K hσ S)
  rw [Finset.sum_map] at h
  exact (Finset.sum_attach T fun I ↦ realTerm K σ I).symm.le.trans h

theorem summable_real {σ : ℝ} (hσ : 1 < σ) : Summable (realTerm K σ) :=
  summable_of_sum_le (realTerm_nonneg σ) (partial_le K hσ)

theorem summable_norm {s : ℂ} (hs : 1 < s.re) : Summable fun I ↦ ‖term K s I‖ := by
  simpa only [norm_term] using summable_real K hs

/-- Mathlib's Dirichlet series with the coefficients `a_K(n)` is the sum over the ideals. -/
theorem zeta_eq {s : ℂ} (hs : 1 < s.re) :
    HasSum (term K s) (dedekindZeta K s) ∧
      LSeriesSummable (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s := by
  have hsum : Summable (term K s) := (summable_norm K hs).of_norm
  let g : (Ideal (𝓞 K))⁰ → ℕ := fun I ↦ absNorm (I : Ideal (𝓞 K))
  have hfib (n : ℕ) : ∑' I : g ⁻¹' {n}, term K s I =
      LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s n := by
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty (g ⁻¹' {0}) := ⟨fun I ↦ (norm_pos I.1).ne' I.2⟩
      rw [tsum_empty, LSeries.term_zero]
    · have hconst : (fun I : g ⁻¹' {n} ↦ term K s I) = fun _ ↦ (n : ℂ) ^ (-s) := by
        funext I
        have : absNorm (I.1 : Ideal (𝓞 K)) = n := I.2
        change (absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) = _
        rw [this]
      have hcard : Nat.card (g ⁻¹' {n}) = Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
        refine Nat.card_congr ⟨fun I ↦ ⟨I.1, I.2⟩, fun I ↦ ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero
          fun h ↦ hn ?_⟩, I.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← I.2, h]; simp
      rw [hconst, tsum_const, hcard, LSeries.term_of_ne_zero hn, nsmul_eq_mul, Complex.cpow_neg,
        div_eq_mul_inv]
  have h := hsum.hasSum.tsum_fiberwise g
  simp only [hfib] at h
  have e : ∑' I, term K s I = dedekindZeta K s := h.tsum_eq.symm
  exact ⟨e ▸ hsum.hasSum, h.summable⟩

/-- The finite products tend to the sum over all ideals, since each ideal is smooth for all large
finite sets of prime ideals. -/
theorem hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (N P : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  classical
  have hfin (S : Finset (HeightOneSpectrum (𝓞 K))) :
      ∏ P ∈ S, (1 - (N P : ℂ) ^ (-s))⁻¹ = ∑' I, (Smooth K S).indicator (term K s) I := by
    have h := (finite_product (term K s) S fun P _ ↦ prime_term_lt K (by linarith) P).2
    rw [← tsum_subtype]
    exact h.tsum_eq.symm
  rw [HasProd, SummationFilter.unconditional_filter, ← (zeta_eq K hs).1.tsum_eq]
  simp only [hfin]
  refine tendsto_tsum_of_dominated_convergence (summable_norm K hs) (fun I ↦ ?_)
    (Eventually.of_forall fun S I ↦ norm_indicator_le_norm_self _ _)
  refine tendsto_const_nhds.congr' ?_
  have hfI : {P : HeightOneSpectrum (𝓞 K) | N P ≤ absNorm (I : Ideal (𝓞 K))}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le _
  filter_upwards [eventually_ge_atTop hfI.toFinset] with S hS
  refine (Set.indicator_of_mem (fun P hP ↦ hS ?_) _).symm
  exact (Set.Finite.mem_toFinset _).2 (Nat.le_of_dvd (norm_pos I) (map_dvd absNorm hP))

/-! ### Step 3. Holomorphic and not zero -/

theorem holomorphic : DifferentiableOn ℂ (dedekindZeta K) {s | 1 < s.re} := by
  intro s hs
  have hs : 1 < s.re := hs
  -- the uniform bound for `Re s > σ₀ > 1`
  obtain ⟨σ₀, h1, h2⟩ := exists_between hs
  have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun z ↦ ∑' I, term K z I) {z : ℂ | σ₀ < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_real K h1) (fun I ↦ ?_) hopen
      fun I z hz ↦ ?_
    · have h0 : (absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (norm_pos I).ne'
      exact fun z _ ↦ ((differentiableAt_id.neg).const_cpow (Or.inl h0)).differentiableWithinAt
    · rw [norm_term]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast norm_pos I)
        (neg_le_neg (le_of_lt hz))
  have he : dedekindZeta K =ᶠ[𝓝 s] fun z ↦ ∑' I, term K z I := by
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact ((zeta_eq K (h1.trans hz)).1.tsum_eq).symm
  exact ((hd.differentiableAt (hopen.mem_nhds h2)).congr_of_eventuallyEq he).differentiableWithinAt

theorem ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  classical
  let Z : ℝ := ∑' I, realTerm K s.re I
  have hZ : 0 < Z := by
    refine (summable_real K hs).tsum_pos (realTerm_nonneg _) 1 ?_
    rw [map_one]; exact one_pos
  -- the finite products of `|1 - N(P)⁻ˢ|` are at most `ζ_K(σ)`
  have hbound (S : Finset (HeightOneSpectrum (𝓞 K))) :
      ∏ P ∈ S, ‖1 - (N P : ℂ) ^ (-s)‖ ≤ Z := by
    have h1 : ∏ P ∈ S, ‖1 - (N P : ℂ) ^ (-s)‖ ≤ ∏ P ∈ S, (1 - (N P : ℝ) ^ (-s.re))⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ ?_
      have hlt := rpow_lt (two_le_N P) (σ := s.re) (by linarith)
      have h0 : 0 ≤ (N P : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hn : ‖(N P : ℂ) ^ (-s)‖ = (N P : ℝ) ^ (-s.re) := norm_term s (toIdeal P)
      refine (norm_sub_le _ _).trans ?_
      rw [hn, norm_one, le_inv_comm₀ (by linarith) (by linarith), ← one_div,
        le_div_iff₀ (by linarith)]
      nlinarith
    refine h1.trans ?_
    rw [← (real_product K hs S).tsum_eq]
    exact (summable_real K hs).tsum_subtype_le _ _ (realTerm_nonneg _)
  -- so the finite products of the inverses are at least `1 / ζ_K(σ)` in absolute value
  have hlim := (hasProd K hs).norm
  have hge : Z⁻¹ ≤ ‖dedekindZeta K s‖ := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun S ↦ ?_)
    rw [Finset.prod_inv_distrib, norm_inv, norm_prod]
    refine inv_anti₀ (Finset.prod_pos fun P _ ↦ norm_pos_iff.2 fun h ↦ ?_) (hbound S)
    have h1 : (N P : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
    have h2 := prime_term_lt K (s := s) (by linarith) P
    have h3 : term K s (toIdeal P) = 1 := h1
    rw [h3, norm_one] at h2
    exact lt_irrefl _ h2
  exact norm_pos_iff.1 ((inv_pos.2 hZ).trans_le hge)

/-- For real `σ > 1` the value `ζ_K(σ)` is the real sum over the ideals. -/
theorem zeta_real {σ : ℝ} (hσ : 1 < σ) :
    dedekindZeta K σ = ((∑' I, realTerm K σ I : ℝ) : ℂ) := by
  rw [← (zeta_eq K (s := σ) (by simpa using hσ)).1.tsum_eq, Complex.ofReal_tsum]
  exact tsum_congr fun I ↦ term_ofReal σ I

theorem riemann_real {σ : ℝ} (hσ : 1 < σ) : riemannZeta σ = (zeta σ : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), zeta, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp [Complex.cpow_neg]

/-- `nt.dedekind-zeta.euler.proof`, all parts. (a) The sum over the nonzero ideals converges
absolutely for `Re s > 1`, Mathlib's `dedekindZeta K s` is its value, and the function is
holomorphic. (b) It is the product over the nonzero prime ideals and has no zero. (c) Between `1`
and `n` prime ideals contain a prime number `p`, their norms are powers of `p`, and
`ζ_K(σ) ≤ ζ(σ)ⁿ` for real `σ > 1`, where both values are positive real numbers. -/
theorem euler :
    ((∀ s : ℂ, 1 < s.re →
        Summable (fun I : (Ideal (𝓞 K))⁰ ↦ ‖(absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)‖) ∧
        dedekindZeta K s = ∑' I : (Ideal (𝓞 K))⁰, (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) ∧
      DifferentiableOn ℂ (dedekindZeta K) {s | 1 < s.re}) ∧
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
        (dedekindZeta K s) ∧ dedekindZeta K s ≠ 0) ∧
    ((∀ p : ℕ, p.Prime →
        {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal}.Finite ∧
        1 ≤ {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal}.ncard ∧
        {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal}.ncard ≤ finrank ℚ K ∧
        ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal →
          ∃ f, 1 ≤ f ∧ absNorm P.asIdeal = p ^ f) ∧
      ∀ σ : ℝ, 1 < σ → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ dedekindZeta K σ = a ∧ riemannZeta σ = b ∧
        a ≤ b ^ finrank ℚ K) := by
  refine ⟨⟨fun s hs ↦ ⟨summable_norm K hs, (zeta_eq K hs).1.tsum_eq.symm⟩, holomorphic K⟩,
    fun s hs ↦ ⟨hasProd K hs, ne_zero K hs⟩, fun p hp ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := above_card K hp
    exact ⟨h1, h2, h3, fun P hP ↦ norm_above hp hP⟩
  · refine ⟨_, _, ?_, ?_, zeta_real K hσ, riemann_real hσ, ?_⟩
    · refine (summable_real K hσ).tsum_pos (realTerm_nonneg _) 1 ?_
      rw [map_one]; exact one_pos
    · refine (Real.summable_nat_rpow.2 (by linarith)).tsum_pos
        (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 1 ?_
      simp
    · exact (summable_real K hσ).tsum_le_of_sum_le (partial_le K hσ)

end Arche.Lessons.DedekindZeta.Euler
