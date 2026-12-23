import Arche.Lessons.DedekindZeta.Split
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The average number of the roots of a polynomial modulo the primes
(`x.nt.dedekind-zeta.roots`). -/

namespace Arche.Lessons.DedekindZeta.Roots

open Filter Topology Module NumberField Ideal IsDedekindDomain Set Primes Split Polynomial

open NumberField.RingOfIntegers NumberField.Ideal

open Euler (N)

open scoped IntermediateField

/-- The number `r(p)` of the roots of `f` in `𝔽_p`. -/
noncomputable def r (f : ℤ[X]) (p : ℕ) : ℕ :=
  Nat.card {a : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot a}

theorem r_le {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime) : r f p ≤ f.natDegree := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := (hf.map _).ne_zero
  have e : r f p = (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
    refine Nat.subtype_card _ fun a ↦ ?_
    rw [Multiset.mem_toFinset, mem_roots h0]
  rw [e, ← hf.natDegree_map (Int.castRingHom (ZMod p))]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

section Field

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-! ### The primes that are left out -/

/-- Some integer `d ≥ 1` satisfies `d 𝓞 ⊆ ℤ[θ]`. So the primes that divide the index of `ℤ[θ]`
are finitely many; Mathlib's `exponent θ` is the least such `d`, and it has the same prime
divisors as the index. -/
theorem exponent_ne_zero (hθ : ℚ⟮(θ : K)⟯ = ⊤) : exponent θ ≠ 0 := by
  classical
  let A := Algebra.adjoin ℤ {θ}
  have hθA : θ ∈ A := Algebra.subset_adjoin rfl
  have h1 (y : K) : ∃ d : ℕ, d ≠ 0 ∧ ∃ a ∈ A, (a : K) = d * y := by
    have hy : y ∈ Algebra.adjoin ℚ {(θ : K)} := by
      have halg : IsAlgebraic ℚ (θ : K) := Algebra.IsAlgebraic.isAlgebraic _
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, hθ]
      trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, one_ne_zero, θ, hθA, by rw [mem_singleton_iff.1 hx]; simp⟩
    | algebraMap q =>
      refine ⟨q.den, q.den_ne_zero, (q.num : 𝓞 K), intCast_mem A _, ?_⟩
      have h : ((q.den : ℚ) * q) = q.num := Rat.den_mul_eq_num q
      have := congrArg (algebraMap ℚ K) h
      rw [map_mul, map_natCast, map_intCast] at this
      exact (by simp : (((q.num : 𝓞 K)) : K) = (q.num : K)).trans this.symm
    | add x y _ _ hx hy =>
      obtain ⟨d, hd, a, ha, e⟩ := hx
      obtain ⟨d', hd', a', ha', e'⟩ := hy
      refine ⟨d * d', mul_ne_zero hd hd', d' * a + d * a',
        add_mem (mul_mem (natCast_mem A _) ha) (mul_mem (natCast_mem A _) ha'), ?_⟩
      simp only [map_add, map_mul, map_natCast, e, e']
      push_cast; ring
    | mul x y _ _ hx hy =>
      obtain ⟨d, hd, a, ha, e⟩ := hx
      obtain ⟨d', hd', a', ha', e'⟩ := hy
      refine ⟨d * d', mul_ne_zero hd hd', a * a', mul_mem ha ha', ?_⟩
      simp only [map_mul, e, e']
      push_cast; ring
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  choose d hd a ha e using fun i ↦ h1 (b i : K)
  have he (i) : (d i : 𝓞 K) * b i = a i := by
    refine RingOfIntegers.ext ?_
    rw [e i]; simp
  let D := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i
  have hmem : (D : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro x
    rw [← b.sum_repr x, Finset.mul_sum]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨c, hc⟩ : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have : (D : 𝓞 K) * (b.repr x i • b i) = ((b.repr x i * c : ℤ) : 𝓞 K) * a i := by
      rw [← he i, hc, zsmul_eq_mul]; push_cast; ring
    rw [this]
    exact mul_mem (intCast_mem A _) (ha i)
  intro h0
  have h2 : under ℤ (conductor ℤ θ) = ⊥ := absNorm_eq_zero_iff.1 h0
  have h3 : (D : ℤ) ∈ under ℤ (conductor ℤ θ) := by
    rw [under_def, Ideal.mem_comap]; simpa using hmem
  rw [h2] at h3
  exact hD (by exact_mod_cast (Ideal.mem_bot.1 h3))

/-! ### Step 1. Roots and prime ideals of norm `p` -/

/-- A root `a` of `f` in `𝔽_p` belongs to the factor `X - a` of degree `1`. -/
noncomputable def rootsEquiv (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] :
    {a : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot a} ≃
      {g : monicFactorsMod θ p // (g : (ZMod p)[X]).natDegree = 1} :=
  Equiv.ofBijective (fun a ↦ ⟨⟨X - C a.1, mem_monicFactorsMod_iff.2
      ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.2 a.2⟩⟩, natDegree_X_sub_C _⟩) <| by
    constructor
    · intro a b h
      have h' : (X - C a.1 : (ZMod p)[X]) = X - C b.1 := congrArg (fun g ↦ (g.1.1 : (ZMod p)[X])) h
      exact Subtype.ext (C_injective (sub_right_injective h'))
    · rintro ⟨⟨g, hg⟩, hdeg⟩
      obtain ⟨-, hmon, hdvd⟩ := mem_monicFactorsMod_iff.1 hg
      have e : g = X - C (-g.coeff 0) := by
        rw [C_neg, sub_neg_eq_add]; exact hmon.eq_X_add_C hdeg
      refine ⟨⟨-g.coeff 0, ?_⟩, Subtype.ext (Subtype.ext e.symm)⟩
      rw [← dvd_iff_isRoot, ← e]; exact hdvd

/-- The prime ideals above `p` with the residue degree `1` are those of norm `p`. -/
noncomputable def normEquiv (p : ℕ) [hp : Fact p.Prime] :
    {Q : primesOver (span {(p : ℤ)}) (𝓞 K) // Q.1.inertiaDeg ℤ = 1} ≃
      {P : HeightOneSpectrum (𝓞 K) // absNorm P.asIdeal = p} where
  toFun Q := ⟨⟨Q.1.1, Q.1.2.1, ne_bot_of_mem_primesOver (by simpa using hp.1.ne_zero) Q.1.2⟩, by
    have := Q.1.2.1
    have := Q.1.2.2
    have h := pow_inertiaDeg p Q.1.1
    rw [Q.2, pow_one] at h
    exact h.symm⟩
  invFun P := ⟨⟨P.1.asIdeal, (Euler.mem_above hp.1 P.1).1 (by
      have := absNorm_mem P.1.asIdeal
      rw [P.2] at this; exact this)⟩, by
    have hP := (Euler.mem_above hp.1 P.1).1 (by
      have := absNorm_mem P.1.asIdeal
      rw [P.2] at this; exact this)
    have := hP.1
    have := hP.2
    have h := pow_inertiaDeg p P.1.asIdeal
    rw [P.2] at h
    exact Nat.pow_right_injective hp.1.two_le (h.trans (pow_one p).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a prime `p` that does not divide the index, the roots of `f` in `𝔽_p` correspond to the
prime ideals of norm `p`; the root `a` belongs to the ideal that contains `θ - a`. -/
theorem correspondence {p : ℕ} [hp : Fact p.Prime] (h : ¬ p ∣ exponent θ) :
    ∃ e : {a : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot a} ≃
      {P : HeightOneSpectrum (𝓞 K) // absNorm P.asIdeal = p},
      ∀ a, ∀ m : ℤ, (m : ZMod p) = a.1 → θ - (m : 𝓞 K) ∈ (e a).1.asIdeal := by
  let E : {g : monicFactorsMod θ p // (g : (ZMod p)[X]).natDegree = 1} ≃
      {Q : primesOver (span {(p : ℤ)}) (𝓞 K) // Q.1.inertiaDeg ℤ = 1} :=
    (primesOverSpanEquivMonicFactorsMod h).symm.subtypeEquiv fun g ↦ by
      rw [inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' h g.2]
  refine ⟨(rootsEquiv θ p).trans (E.trans (normEquiv p)), fun a m hm ↦ ?_⟩
  have h1 := primesOverSpanEquivMonicFactorsMod_symm_eq_span h
    ((rootsEquiv θ p a).1) (a := m) (by rw [hm]; rfl)
  change θ - (m : 𝓞 K) ∈ ((primesOverSpanEquivMonicFactorsMod h).symm
    (rootsEquiv θ p a).1 : Ideal (𝓞 K))
  rw [h1]
  exact subset_span (by simp)

variable (K) in
/-- The number of the prime ideals of norm `p`. -/
noncomputable def d (p : ℕ) : ℕ := Nat.card {P : HeightOneSpectrum (𝓞 K) // absNorm P.asIdeal = p}

theorem d_eq {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ exponent θ) : r (minpoly ℤ θ) p = d K p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, -⟩ := correspondence h
  exact Nat.card_congr e

theorem finite_norm {p : ℕ} (hp : p.Prime) :
    {P : HeightOneSpectrum (𝓞 K) | absNorm P.asIdeal = p}.Finite ∧ d K p ≤ finrank ℚ K := by
  obtain ⟨h1, -, h2⟩ := Euler.above_card K hp
  have hsub : {P : HeightOneSpectrum (𝓞 K) | absNorm P.asIdeal = p} ⊆ Euler.above K p := by
    intro P hP
    have h : absNorm P.asIdeal = p := hP
    have := absNorm_mem P.asIdeal
    rw [h] at this; exact this
  exact ⟨h1.subset hsub, (Set.ncard_le_ncard hsub h1).trans h2⟩

theorem summable_bounded {c : ℕ → ℕ} {n : ℕ} (hc : ∀ p, p.Prime → c p ≤ n) {s : ℝ} (hs : 1 < s) :
    Summable fun p : Nat.Primes ↦ (c p : ℝ) * (p : ℝ) ^ (-s) := by
  have h1 : Summable fun p : Nat.Primes ↦ (p : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow.2 (by linarith : -s < -1)).comp_injective Nat.Primes.coe_nat_injective
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) (h1.mul_left (n : ℝ))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc p p.2)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

variable (K) in
/-- The sum over the prime ideals of prime norm, collected by their norms. -/
theorem primeNorm_sum {s : ℝ} (hs : 1 < s) :
    primeSum (primeNorm K) s = ∑' p : Nat.Primes, (d K p : ℝ) * (p : ℝ) ^ (-s) := by
  let g : primeNorm K → Nat.Primes := fun P ↦ ⟨absNorm P.1.asIdeal, P.2⟩
  let f : primeNorm K → ℝ := fun P ↦ (N P.1 : ℝ) ^ (-s)
  have hf : Summable f := (summable_primes (K := K) hs).subtype _
  have hfib (p : Nat.Primes) : ∑' P : g ⁻¹' {p}, f P = (d K p : ℝ) * (p : ℝ) ^ (-s) := by
    have hN (P : g ⁻¹' {p}) : absNorm P.1.1.asIdeal = p := congrArg Subtype.val P.2
    have hconst : (fun P : g ⁻¹' {p} ↦ f P) = fun _ ↦ (p : ℝ) ^ (-s) := by
      funext P
      change (absNorm P.1.1.asIdeal : ℝ) ^ (-s) = _
      rw [hN P]
    have hcard : Nat.card (g ⁻¹' {p}) = d K p :=
      Nat.card_congr ⟨fun P ↦ ⟨P.1.1, hN P⟩,
        fun P ↦ ⟨⟨P.1, show (absNorm P.1.asIdeal).Prime from P.2.symm ▸ p.2⟩, Subtype.ext P.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hconst, tsum_const, hcard, nsmul_eq_mul]
  have h := (hf.hasSum.tsum_fiberwise g).tsum_eq
  simp only [hfib] at h
  exact h.symm

/-- `∑ r(p) p⁻ˢ = ln(1/(s-1)) + O(1)`. -/
theorem average (hθ : ℚ⟮(θ : K)⟯ = ⊤) : ∃ C, ∀ s : ℝ, 1 < s → s ≤ 2 →
    |∑' p : Nat.Primes, (r (minpoly ℤ θ) p : ℝ) * (p : ℝ) ^ (-s) -
      Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C, hC⟩ := primeNorm_isLogSum K
  have hmon : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  let n := max (minpoly ℤ θ).natDegree (finrank ℚ K)
  have hr (p : ℕ) (hp : p.Prime) : r (minpoly ℤ θ) p ≤ n := (r_le hmon hp).trans (le_max_left _ _)
  have hd (p : ℕ) (hp : p.Prime) : d K p ≤ n := (finite_norm hp).2.trans (le_max_right _ _)
  let T : Finset Nat.Primes := (exponent θ).primeFactors.subtype Nat.Prime
  refine ⟨C + T.card * n, fun s h1 h2 ↦ ?_⟩
  have e1 := hC s h1 h2
  rw [primeNorm_sum K h1, one_mul] at e1
  have hdiff : |∑' p : Nat.Primes, (r (minpoly ℤ θ) p : ℝ) * (p : ℝ) ^ (-s) -
      ∑' p : Nat.Primes, (d K p : ℝ) * (p : ℝ) ^ (-s)| ≤ T.card * n := by
    rw [← (summable_bounded hr h1).tsum_sub (summable_bounded hd h1),
      tsum_eq_sum (s := T) fun p hp ↦ ?_]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (n : ℝ) fun p _ ↦ ?_).trans_eq (nsmul_eq_mul _ _))
      have h3 : (r (minpoly ℤ θ) p : ℝ) ≤ n := by exact_mod_cast hr p p.2
      have h4 : (d K p : ℝ) ≤ n := by exact_mod_cast hd p p.2
      have h5 : (0 : ℝ) ≤ r (minpoly ℤ θ) p := Nat.cast_nonneg _
      have h6 : (0 : ℝ) ≤ d K p := Nat.cast_nonneg _
      have h7 : (p : ℝ) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le) (by linarith)
      have h8 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [← sub_mul, abs_mul, abs_of_nonneg h8]
      refine (mul_le_of_le_one_right (abs_nonneg _) h7).trans ?_
      rw [abs_le]; constructor <;> linarith
    · have h3 : ¬ (p : ℕ) ∣ exponent θ := fun h ↦ hp (Finset.mem_subtype.2
        (Nat.mem_primeFactors.2 ⟨p.2, h, exponent_ne_zero hθ⟩))
      rw [d_eq p.2 h3, sub_self]
  rw [abs_le] at e1 hdiff ⊢
  constructor <;> linarith

end Field

/-! ### Step 2. Primes without a root -/

/-- The prime ideals of `ℚ` are given by the prime numbers. -/
theorem rational_primes : ∃ e : Nat.Primes ≃ HeightOneSpectrum (𝓞 ℚ), ∀ p, N (e p) = p := by
  have hnorm {p : ℕ} (hp : p.Prime) {P : HeightOneSpectrum (𝓞 ℚ)} (hP : P ∈ Euler.above ℚ p) :
      N P = p := by
    obtain ⟨f, hf, e⟩ := Euler.norm_above hp hP
    have h1 : N P ∣ p := by
      have h2 : absNorm P.asIdeal ∣ absNorm (span {(p : 𝓞 ℚ)}) :=
        map_dvd absNorm (dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 hP))
      rw [absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at h2
      exact h2
    exact ((Nat.dvd_prime hp).1 h1).resolve_left fun h ↦ by
      have := Euler.two_le_N P; omega
  have hne (p : Nat.Primes) : (Euler.above ℚ p).Nonempty := by
    obtain ⟨h1, h2, -⟩ := Euler.above_card ℚ p.2
    exact (Set.ncard_pos h1).1 h2
  choose e he using hne
  refine ⟨Equiv.ofBijective e ⟨fun p q h ↦ ?_, fun P ↦ ?_⟩, fun p ↦ hnorm p.2 (he p)⟩
  · have h1 := hnorm p.2 (he p)
    have h2 := hnorm q.2 (he q)
    exact Subtype.ext (by rw [← h1, ← h2, h])
  · obtain ⟨p, ⟨hp, hP⟩, -⟩ := Euler.existsUnique_prime P
    obtain ⟨h1, -, h2⟩ := Euler.above_card ℚ hp
    rw [Module.finrank_self] at h2
    exact ⟨⟨p, hp⟩, (Set.ncard_le_one h1).1 h2 _ (he ⟨p, hp⟩) _ hP⟩

/-- If a prime ideal of `ℚ` with the norm `p` splits completely in `K`, then `K` has `n` prime
ideals of norm `p`. -/
theorem split_count {K : Type*} [Field K] [NumberField K] {P : HeightOneSpectrum (𝓞 ℚ)}
    (hP : P ∈ Spl ℚ K) {p : ℕ} (hp : p.Prime) (hN : N P = p) : finrank ℚ K ≤ d K p := by
  rw [← (show (primesOver P.asIdeal (𝓞 K)).ncard = finrank ℚ K from hP), ← Nat.card_coe_set_eq]
  have := (finite_norm (K := K) hp).1.to_subtype
  have hnorm (Q : primesOver P.asIdeal (𝓞 K)) : absNorm Q.1 = p := by
    have h1 := ((mem_spl_iff ℚ K P).1 hP Q.1 Q.2).2
    have := Q.2.1
    have := Q.2.2
    have h2 := absNorm_pow_inertiaDeg P.asIdeal Q.1
    rw [h1, pow_one] at h2
    exact h2.symm.trans hN
  exact Nat.card_le_card_of_injective
    (β := {Q : HeightOneSpectrum (𝓞 K) // absNorm Q.asIdeal = p})
    (fun Q ↦ ⟨⟨Q.1, Q.2.1, ne_bot_of_mem_primesOver P.ne_bot Q.2⟩, hnorm Q⟩)
    fun Q Q' h ↦ Subtype.ext (congrArg (fun R ↦ R.1.asIdeal) h)

/-- Part (b) for a root `θ` in a Galois extension `L` of `ℚ`. -/
theorem no_root {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (K : IntermediateField ℚ L)
    {θ : 𝓞 K} (hθ : ℚ⟮(θ : K)⟯ = ⊤) (hn : 2 ≤ finrank ℚ K) :
    {p : ℕ | p.Prime ∧ r (minpoly ℤ θ) p = 0}.Infinite := by
  classical
  intro hfin
  obtain ⟨C, hC⟩ := average hθ
  obtain ⟨C₁, hC₁⟩ := all_isLogSum ℚ
  obtain ⟨C₂, hC₂⟩ := spl_isLogSum ℚ L
  obtain ⟨e, he⟩ := rational_primes
  let n := finrank ℚ K
  let δ : ℝ := 1 / finrank ℚ L
  have hδ : 0 < δ := one_div_pos.2 (Nat.cast_pos.2 finrank_pos)
  have hmon : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  -- the finitely many exceptions
  let T : Finset Nat.Primes :=
    ((exponent θ).primeFactors ∪ hfin.toFinset).subtype Nat.Prime
  let c : Nat.Primes → ℝ := fun p ↦ 1 + (n - 1) * (Spl ℚ L).indicator (fun _ ↦ 1) (e p)
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcn (p) : c p ≤ n := by
    by_cases h : e p ∈ Spl ℚ L
    · simp [c, Set.indicator_of_mem h]
    · simp only [c, Set.indicator_of_notMem h]; linarith
  -- `r(p) ≥ 1` always, and `r(p) = n` if `p` splits completely in `L`
  have hlow (p : Nat.Primes) (hp : p ∉ T) : c p ≤ r (minpoly ℤ θ) p := by
    have h1 : ¬ (p : ℕ) ∣ exponent θ := fun h ↦ hp (Finset.mem_subtype.2 (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨p.2, h, exponent_ne_zero hθ⟩)))
    have h2 : r (minpoly ℤ θ) p ≠ 0 := fun h ↦ hp (Finset.mem_subtype.2 (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).2 ⟨p.2, h⟩)))
    by_cases h : e p ∈ Spl ℚ L
    · have h3 := split_count (spl_tower ℚ K L h) p.2 (he p)
      rw [← d_eq p.2 h1] at h3
      exact (hcn p).trans (by exact_mod_cast h3)
    · simp only [c, Set.indicator_of_notMem h, mul_zero, add_zero]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
  have key (s : ℝ) (h1 : 1 < s) (h2 : s ≤ 2) :
      (n - 1) * δ * Real.log (1 / (s - 1)) ≤ C + C₁ + (n - 1) * C₂ + T.card * n := by
    have hsQ : Summable fun P : HeightOneSpectrum (𝓞 ℚ) ↦ (N P : ℝ) ^ (-s) := summable_primes h1
    have hR := summable_bounded (c := r (minpoly ℤ θ)) (fun p hp ↦ r_le hmon hp) h1
    -- the sum on the right side of the prose, written over the prime numbers
    have hsum : HasSum (fun p : Nat.Primes ↦ c p * (p : ℝ) ^ (-s))
        (primeSum (univ : Set (HeightOneSpectrum (𝓞 ℚ))) s +
          (n - 1) * primeSum (Spl ℚ L) s) := by
      have h3 := hsQ.hasSum.add ((hsQ.indicator (Spl ℚ L)).hasSum.mul_left ((n : ℝ) - 1))
      rw [← primeSum_univ, ← primeSum_eq] at h3
      refine (e.hasSum_iff.2 h3).congr_fun fun p ↦ ?_
      simp only [Function.comp_apply, c, Set.indicator_apply, he]
      split_ifs <;> ring
    have hT : ∑' p : Nat.Primes, c p * (p : ℝ) ^ (-s) ≤
        ∑' p : Nat.Primes, (r (minpoly ℤ θ) p : ℝ) * (p : ℝ) ^ (-s) + T.card * n := by
      have h3 : HasSum (fun p : Nat.Primes ↦ if p ∈ T then (n : ℝ) else 0) (T.card * n) := by
        have := hasSum_sum_of_ne_finset_zero (s := T)
          (L := SummationFilter.unconditional _)
          (f := fun p : Nat.Primes ↦ if p ∈ T then (n : ℝ) else 0) fun p hp ↦ ite_eq_right hp
        simpa using this
      rw [← h3.tsum_eq, ← hR.tsum_add h3.summable]
      refine hsum.summable.tsum_le_tsum (fun p ↦ ?_) (hR.add h3.summable)
      have h8 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h7 : (p : ℝ) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le) (by linarith)
      by_cases hp : p ∈ T
      · rw [ite_eq_left hp]
        have h9 : c p * (p : ℝ) ^ (-s) ≤ n * 1 :=
          mul_le_mul (hcn p) h7 h8 (Nat.cast_nonneg _)
        have h10 : 0 ≤ (r (minpoly ℤ θ) p : ℝ) * (p : ℝ) ^ (-s) := by positivity
        linarith
      · rw [ite_eq_right hp, add_zero]
        exact mul_le_mul_of_nonneg_right (hlow p hp) h8
    rw [hsum.tsum_eq] at hT
    have e1 := (abs_le.1 (hC s h1 h2)).2
    have e2 := (abs_le.1 (hC₁ s h1 h2)).1
    have e3 := mul_le_mul_of_nonneg_left (abs_le.1 (hC₂ s h1 h2)).1 hn1
    change (n - 1) * -C₂ ≤ (n - 1) * (primeSum (Spl ℚ L) s - δ * _) at e3
    rw [mul_sub, ← mul_assoc] at e3
    linarith
  -- but the left side tends to infinity
  have hpos : 0 < ((n : ℝ) - 1) * δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) hδ
  have hlim := log_atTop.const_mul_atTop hpos
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (near_one.and
    (hlim.eventually_gt_atTop (C + C₁ + (n - 1) * C₂ + T.card * n))).exists
  exact absurd (key s h1 h2) (not_le.2 h3)

/-- A root of `f` as an element `θ` of the ring of integers of `ℚ(θ)`. -/
theorem generator {F : Type*} [Field F] [CharZero F] {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible f) {x : F} (hx : aeval x f = 0) :
    ∃ _ : NumberField ℚ⟮x⟯, ∃ θ : 𝓞 ℚ⟮x⟯, ((θ : ℚ⟮x⟯) : F) = x ∧
      ℚ⟮(θ : ℚ⟮x⟯)⟯ = ⊤ ∧ minpoly ℤ θ = f ∧ finrank ℚ ℚ⟮x⟯ = f.natDegree := by
  have hint : IsIntegral ℤ x := ⟨f, hm, hx⟩
  have hintQ : IsIntegral ℚ x := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hintQ
  have hK : NumberField ℚ⟮x⟯ := { }
  have hgen : IsIntegral ℤ (IntermediateField.AdjoinSimple.gen ℚ x) := by
    refine ⟨f, hm, ?_⟩
    have h1 : algebraMap ℚ⟮x⟯ F (aeval (IntermediateField.AdjoinSimple.gen ℚ x) f) = 0 := by
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hx]
    exact (map_eq_zero _).1 h1
  let θ : 𝓞 ℚ⟮x⟯ := ⟨IntermediateField.AdjoinSimple.gen ℚ x, hgen⟩
  have hroot : aeval θ f = 0 := by
    refine RingOfIntegers.ext ?_
    refine (algebraMap ℚ⟮x⟯ F).injective ?_
    change algebraMap ℚ⟮x⟯ F (algebraMap (𝓞 ℚ⟮x⟯) ℚ⟮x⟯ (aeval θ f)) = _
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    change aeval x f = _
    rw [hx]; simp
  have hmin : minpoly ℤ θ = f := by
    have hd : minpoly ℤ θ ∣ f := minpoly.isIntegrallyClosed_dvd θ.isIntegral hroot
    have ha : Associated (minpoly ℤ θ) f :=
      (hi.dvd_iff.1 hd).resolve_left (minpoly.not_isUnit ℤ θ) |>.symm
    exact eq_of_monic_of_associated (minpoly.monic θ.isIntegral) hm ha
  have hdeg : finrank ℚ ℚ⟮x⟯ = f.natDegree := by
    have h1 : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    have h2 : minpoly ℤ x = f := by
      have hd : minpoly ℤ x ∣ f := minpoly.isIntegrallyClosed_dvd hint hx
      exact eq_of_monic_of_associated (minpoly.monic hint) hm
        ((hi.dvd_iff.1 hd).resolve_left (minpoly.not_isUnit ℤ x)).symm
    rw [IntermediateField.adjoin.finrank hintQ, h1, h2, hm.natDegree_map]
  have htop : ℚ⟮IntermediateField.AdjoinSimple.gen ℚ x⟯ = ⊤ := by
    refine IntermediateField.lift_injective _ ?_
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top,
      IntermediateField.AdjoinSimple.coe_gen]
  exact ⟨hK, θ, rfl, htop, hmin, hdeg⟩

/-- `x.nt.dedekind-zeta.roots.solution`. (a) The average of `r(p)` is `1`; and for every root `θ`
of `f` in `ℂ` and all but finitely many primes `p` the roots `a` of `f` in `𝔽_p` correspond to the
prime ideals of norm `p` in `ℚ(θ)`, where the ideal of `a` contains `θ - a`. (b) For `n ≥ 2`
infinitely many primes have `r(p) = 0`. -/
theorem roots (f : ℤ[X]) (hm : f.Monic) (hi : Irreducible f) :
    (Tendsto (fun s : ℝ ↦ (∑' p : Nat.Primes, (r f p : ℝ) * (p : ℝ) ^ (-s)) /
        Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) ∧
      ∀ θ : ℂ, aeval θ f = 0 → ∃ _ : NumberField ℚ⟮θ⟯, {p : ℕ | p.Prime ∧
        ¬ ∃ e : {a : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot a} ≃
          {P : HeightOneSpectrum (𝓞 ℚ⟮θ⟯) // absNorm P.asIdeal = p},
          ∀ a, ∀ m : ℤ, (m : ZMod p) = a.1 → ∀ t : 𝓞 ℚ⟮θ⟯, ((t : ℚ⟮θ⟯) : ℂ) = θ →
            t - (m : 𝓞 ℚ⟮θ⟯) ∈ (e a).1.asIdeal}.Finite) ∧
    (2 ≤ f.natDegree → {p : ℕ | p.Prime ∧ r f p = 0}.Infinite) := by
  have hdeg : f.degree ≠ 0 := fun h ↦ hi.not_isUnit (by
    rw [eq_one_of_monic_natDegree_zero hm (natDegree_eq_of_degree_eq_some h)]; exact isUnit_one)
  refine ⟨⟨?_, fun x hx ↦ ?_⟩, fun hn ↦ ?_⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f hdeg
    obtain ⟨_, θ, -, h1, h2, -⟩ := generator hm hi hx
    obtain ⟨C, hC⟩ := average h1
    rw [h2] at hC
    have hC0 : Tendsto (fun s : ℝ ↦ C / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) :=
      log_atTop.const_div_atTop C
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hC0
    filter_upwards [near_one, log_atTop.eventually_gt_atTop 0] with s hs hl
    rw [Real.dist_eq, div_sub' hl.ne', abs_div, abs_of_pos hl, mul_one]
    exact div_le_div_of_nonneg_right (hC s hs.1 hs.2) hl.le
  · obtain ⟨hK, θ, h0, h1, h2, -⟩ := generator hm hi hx
    subst h2
    refine ⟨hK, ?_⟩
    refine ((exponent θ).primeFactors.finite_toSet).subset fun p ⟨hp, hno⟩ ↦ ?_
    refine Nat.mem_primeFactors.2 ⟨hp, by_contra fun h ↦ hno ?_, exponent_ne_zero h1⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e, he⟩ := correspondence h
    refine ⟨e, fun a m hm t ht ↦ ?_⟩
    have : t = θ := RingOfIntegers.ext (Subtype.ext (ht.trans h0.symm))
    rw [this]; exact he a m hm
  · let L := (f.map (Int.castRingHom ℚ)).SplittingField
    have : NumberField L := { }
    have : IsGalois ℚ L := { }
    have hspl := SplittingField.splits (f.map (Int.castRingHom ℚ))
    obtain ⟨x, hx⟩ : ∃ x : L, aeval x f = 0 := by
      obtain ⟨x, hx⟩ := hspl.exists_eval_eq_zero (by
        rw [degree_map, hm.degree_map]; exact hdeg)
      refine ⟨x, ?_⟩
      rw [eval_map, eval₂_map] at hx
      rw [aeval_def, ← hx]
      congr 1
    obtain ⟨_, θ, -, h1, h2, h3⟩ := generator hm hi hx
    rw [← h2]
    exact no_root ℚ⟮x⟯ h1 (h3 ▸ hn)

end Arche.Lessons.DedekindZeta.Roots
