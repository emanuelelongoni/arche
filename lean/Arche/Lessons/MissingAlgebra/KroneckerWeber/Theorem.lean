import Arche.Lessons.MissingAlgebra.KroneckerWeber.Reduce

/-! # Steps 4 and 5 and the statement of `nt.kronecker-weber.theorem.proof` -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem

open NumberField Total Abelian IntermediateField Ramification IsDedekindDomain Reduce

/-! ### Step 4 -/

/-- If `q` is unramified, it does not lie in the square of a prime ideal. -/
theorem not_mem_sq {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : q.Prime)
    (h : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    (hQ : (q : 𝓞 K) ∈ Q) : (q : 𝓞 K) ∉ Q ^ 2 := by
  have := Fact.mk hq
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hQ
    exact hq.ne_zero (by exact_mod_cast hQ)
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, inferInstance, hQ0⟩
  have hover : Q.LiesOver (Ideal.span {(q : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hq)).2 (by simpa using hQ)
  have hover' : w.asIdeal.LiesOver (pr q).asIdeal := hover
  have he : w.asIdeal.ramificationIdx ℤ = 1 :=
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.1 h Q hover
  have h1 := HeightOneSpectrum.valuation_liesOver K (pr q) w (q : ℚ)
  rw [he, pow_one, val_p] at h1
  intro h2
  have h3 : Lev w 2 (((q : 𝓞 K)) : K) := lev_int.2 h2
  have e : (((q : 𝓞 K)) : K) = algebraMap ℚ K (q : ℚ) := by simp
  rw [Lev, e, ← h1, WithZero.exp_le_exp] at h3
  norm_num at h3

/-- The ideal `(q, √d)` has the square `(q)`, so `q` is ramified in a field that contains `√d`,
when the odd prime `q` divides the squarefree integer `d`. -/
theorem ramified_of_dvd {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : q.Prime) {d : ℤ}
    (hd : Squarefree d) (hqd : (q : ℤ) ∣ d) {x : 𝓞 K} (hx : x ^ 2 = d) :
    ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)}) := by
  intro h
  obtain ⟨d', rfl⟩ := hqd
  have hqp := Nat.prime_iff_prime_int.1 hq
  -- `q` and `d / q` are coprime
  have hcop : IsCoprime (q : ℤ) d' := by
    refine (Prime.coprime_iff_not_dvd hqp).2 fun ⟨c, hc⟩ => hqp.not_isUnit (hd q ⟨c, by rw [hc]; ring⟩)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 K) * q + v * d' = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) huv
  push_cast at hx
  have hsq : Ideal.span {(q : 𝓞 K), x} ^ 2 = Ideal.span {(q : 𝓞 K)} := by
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hy with rfl | rfl | rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · rw [← pow_two, hx]; exact dvd_mul_right _ _
    · rw [Ideal.span_singleton_le_iff_mem]
      have e : (q : 𝓞 K) = u * (q * q) + v * (x * x) := by
        rw [← pow_two x, hx]; linear_combination (-(q : 𝓞 K)) * huv'
      have h1 : (u : 𝓞 K) * (q * q) + v * (x * x) ∈
          Ideal.span {(q : 𝓞 K) * q, (q : 𝓞 K) * x, x * q, x * x} :=
        add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      rw [← e] at h1
      exact h1
  have hne : Ideal.span {(q : 𝓞 K), x} ≠ ⊤ := by
    intro h1
    rw [h1, Ideal.top_pow] at hsq
    have := Fact.mk hq
    have : (Ideal.span {(q : ℤ)}).IsPrime := (pr q).isPrime
    obtain ⟨P, hP, hP'⟩ := (inferInstance : Nonempty ((Ideal.span {(q : ℤ)}).primesOver (𝓞 K)))
    have h2 : (q : 𝓞 K) ∈ P := by
      have h : (q : ℤ) ∈ P.under ℤ := hP'.over ▸ Ideal.mem_span_singleton_self _
      simpa using h
    exact hP.ne_top (top_le_iff.1 (hsq.le.trans ((Ideal.span_singleton_le_iff_mem _).2 h2)))
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
  have := hQ.isPrime
  refine not_mem_sq hq h Q (hle (Ideal.subset_span (by simp))) ?_
  exact Ideal.pow_right_mono hle 2 (hsq ▸ Ideal.mem_span_singleton_self _)

/-- **Step 4**: a quadratic field in which no odd prime is ramified is `ℚ(x)` with
`x² ∈ {-1, 2, -2}`. -/
theorem step4 {K : IntermediateField ℚ ℂ} (hK : Ab K) (hd : Module.finrank ℚ K = 2)
    (ho : OnlyAt 2 K) : ∃ x ∈ K, (x ^ 2 = -1 ∨ x ^ 2 = 2 ∨ x ^ 2 = -2) ∧ K = adjoin ℚ {x} := by
  classical
  have := hK.nf; have := hK.gal
  have h2 : Nat.card Gal(K/ℚ) = 2 := hK.card.trans hd
  have : Nontrivial Gal(K/ℚ) := by rw [← Finite.one_lt_card_iff_nontrivial, h2]; norm_num
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(K/ℚ))
  have hσ2 : σ * σ = 1 := by rw [← pow_two, ← h2]; exact pow_card_eq_one'
  have hall (τ : Gal(K/ℚ)) : τ = 1 ∨ τ = σ := by
    have h3 := isCyclic_of_prime_card h2
    by_contra! h
    have h4 : ({1, σ, τ} : Finset Gal(K/ℚ)).card ≤ 2 := by
      rw [← h2, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    rw [Finset.card_eq_three.2 ⟨1, σ, τ, hσ.symm, h.1.symm, h.2.symm, rfl⟩] at h4
    omega
  -- `K = ℚ(√d)` with a squarefree integer `d`
  obtain ⟨y, hy⟩ : ∃ y : K, σ y ≠ y := by
    by_contra! h; exact hσ (AlgEquiv.ext h)
  have hx0 : y - σ y ≠ 0 := sub_ne_zero.2 hy.symm
  have hσx : σ (y - σ y) = -(y - σ y) := by
    have : σ (σ y) = y := DFunLike.congr_fun hσ2 y
    rw [map_sub, this]; ring
  obtain ⟨r, hr⟩ : (y - σ y) ^ 2 ∈ Set.range (algebraMap ℚ K) := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) _).2 fun τ => ?_
    rcases hall τ with rfl | rfl
    · rfl
    · rw [map_pow, hσx, neg_sq]
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [map_zero] at hr; exact pow_ne_zero 2 hx0 hr.symm
  obtain ⟨b, d, hbd, hdsq⟩ : ∃ b d : ℤ, d * b ^ 2 = r.num * r.den ∧ Squarefree d := by
    obtain ⟨b, a, h1, h2⟩ := exists_sq_mul_squarefree (r.num * r.den).natAbs
    refine ⟨b, (r.num * r.den).sign * a, ?_, ?_⟩
    · rw [mul_assoc]
      conv_rhs => rw [← Int.sign_mul_natAbs (r.num * r.den), ← h1]
      push_cast; ring
    · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero
        (mul_ne_zero (Rat.num_ne_zero.2 hr0) (by exact_mod_cast r.den_ne_zero)), one_mul,
        Int.natAbs_natCast]
      exact h2
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := mul_ne_zero (Rat.num_ne_zero.2 hr0) (by exact_mod_cast r.den_ne_zero : (r.den : ℤ) ≠ 0)
    exact this (by rw [← hbd]; ring)
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb0
  have hdK : (r.den : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
  set x : K := (r.den : K) / b * (y - σ y) with hx
  have hxσ : σ x = -x := by rw [hx, map_mul, map_div₀, map_natCast, map_intCast, hσx]; ring
  have hx0' : x ≠ 0 := mul_ne_zero (div_ne_zero hdK hbK) hx0
  have hxsq : x ^ 2 = d := by
    have h3 : (r.den : K) * algebraMap ℚ K r = r.num := by
      have h := congrArg (Rat.cast : ℚ → K) (Rat.den_mul_eq_num r)
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
      exact h
    have h4 : (d : K) * b ^ 2 = r.num * r.den := by exact_mod_cast congrArg (Int.cast : ℤ → K) hbd
    rw [hx, mul_pow, div_pow, ← hr, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hbK), h4]
    linear_combination (r.den : K) * h3
  -- no odd prime divides `d`
  have hint : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hxsq]; exact isIntegral_algebraMap (R := ℤ) (x := d)
  have hodd (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) : q = 2 := by
    by_contra hq2
    obtain ⟨X, hX⟩ : ∃ X : 𝓞 K, (X : K) = x := ⟨⟨x, hint⟩, rfl⟩
    refine ramified_of_dvd (x := X) hq hdsq hqd ?_ (ho q hq hq2)
    have hXK : algebraMap (𝓞 K) K X = x := hX
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_pow, map_intCast, hXK]
    exact hxsq
  have habs : d.natAbs = 1 ∨ d.natAbs = 2 := by
    have h3 := Nat.eq_prime_pow_of_unique_prime_dvd (n := d.natAbs) (p := 2)
      (Int.natAbs_ne_zero.2 hdsq.ne_zero) fun {q} hq hqd => hodd q hq (Int.natCast_dvd.2 hqd)
    have h4 : Squarefree d.natAbs := Int.squarefree_natAbs.2 hdsq
    rw [h3] at h4 ⊢
    have h5 : d.natAbs.primeFactorsList.length ≤ 1 := by
      by_contra! h5
      have := h4 2 (by rw [← pow_two]; exact pow_dvd_pow 2 h5)
      norm_num at this
    interval_cases d.natAbs.primeFactorsList.length <;> simp
  have hd1 : d ≠ 1 := by
    rintro rfl
    have h3 : (x - 1) * (x + 1) = 0 := by rw [Int.cast_one] at hxsq; linear_combination hxsq
    rcases mul_eq_zero.1 h3 with h | h
    · have hx1 : x = 1 := by linear_combination h
      rw [hx1, map_one] at hxσ; norm_num at hxσ
    · have hx1 : x = -1 := by linear_combination h
      rw [hx1, map_neg, map_one] at hxσ; norm_num at hxσ
  have hxC : (x : ℂ) ^ 2 = d := by
    have := congrArg (algebraMap K ℂ) hxsq
    simpa using this
  refine ⟨x, x.2, ?_, ?_⟩
  · rw [hxC]
    have h3 : d = -1 ∨ d = 2 ∨ d = -2 := by omega
    rcases h3 with rfl | rfl | rfl <;> simp
  · have hle : adjoin ℚ {(x : ℂ)} ≤ K := adjoin_simple_le_iff.2 x.2
    have h3 := finrank_dvd hK hle
    rw [hd] at h3
    refine (eq_of_le_of_finrank_eq hle ?_).symm
    rw [hd]
    refine ((Nat.dvd_prime Nat.prime_two).1 h3).resolve_left fun h4 => ?_
    have h5 : (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) :=
      IntermediateField.finrank_eq_one_iff.1 h4 ▸ mem_adjoin_simple_self ℚ (x : ℂ)
    obtain ⟨s, hs⟩ := mem_bot.1 h5
    have h6 : x = algebraMap ℚ K s := Subtype.ext hs.symm
    rw [h6, σ.commutes, ← h6] at hxσ
    exact hx0' (self_eq_neg.1 hxσ)

/-! ### Step 5 -/

/-- The real numbers as a subfield of `ℂ`. -/
noncomputable def Re : IntermediateField ℚ ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange

theorem mem_Re {z : ℂ} : z ∈ Re ↔ ∃ r : ℝ, (r : ℂ) = z := Iff.rfl

theorem I_mem : Complex.I ∈ cyc 4 := by
  have h : Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) = Complex.I :=
    (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
  change Complex.I ∈ adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ))}
  rw [h]
  exact mem_adjoin_simple_self ℚ _

/-- `K = K⁺(i)` with `K⁺ = K ∩ ℝ`, if `i ∈ K`. -/
theorem le_real_sup {K : IntermediateField ℚ ℂ} (hK : Ab K) (hI : Complex.I ∈ K) :
    K ≤ K ⊓ Re ⊔ cyc 4 := by
  have := hK.gal
  have hconj (z : ℂ) (hz : z ∈ K) : (starRingEnd ℂ) z ∈ K := by
    let f : K →ₐ[ℚ] ℂ := ((Complex.conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ).comp K.val
    have h1 : f.fieldRange = K := AlgHom.fieldRange_of_normal f
    rw [← h1]
    exact ⟨⟨z, hz⟩, rfl⟩
  intro z hz
  have hre : ((z.re : ℝ) : ℂ) ∈ K := by
    have : ((z.re : ℝ) : ℂ) = (z + (starRingEnd ℂ) z) * (2 : ℚ)⁻¹ := by
      rw [Complex.add_conj]; push_cast; ring
    rw [this]
    exact mul_mem (add_mem hz (hconj z hz)) (by
      simp)
  have him : ((z.im : ℝ) : ℂ) ∈ K := by
    have : ((z.im : ℝ) : ℂ) = (z - (z.re : ℝ)) * -Complex.I := by
      conv_rhs => rw [← Complex.re_add_im z]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linear_combination (z.im : ℂ) * Complex.I_mul_I
    rw [this]
    exact mul_mem (sub_mem hz hre) (neg_mem hI)
  rw [← Complex.re_add_im z]
  have hl : K ⊓ Re ≤ K ⊓ Re ⊔ cyc 4 := le_sup_left
  have hr : cyc 4 ≤ K ⊓ Re ⊔ cyc 4 := le_sup_right
  exact add_mem (hl ⟨hre, _, rfl⟩) (mul_mem (hl ⟨him, _, rfl⟩) (hr I_mem))

/-- Every real quadratic field in which only `2` is ramified is `ℚ(√2)`. -/
theorem real_quadratic {K : IntermediateField ℚ ℂ} (hK : Ab K) (hR : K ≤ Re)
    (hd : Module.finrank ℚ K = 2) (ho : OnlyAt 2 K) : K = adjoin ℚ {((√2 : ℝ) : ℂ)} := by
  obtain ⟨x, hx, h, hKx⟩ := step4 hK hd ho
  obtain ⟨r, rfl⟩ := mem_Re.1 (hR hx)
  have h2 : r ^ 2 = 2 := by
    rcases h with h | h | h
    · have h1 : r ^ 2 = -1 := by exact_mod_cast h
      nlinarith [sq_nonneg r]
    · exact_mod_cast h
    · have h1 : r ^ 2 = -2 := by exact_mod_cast h
      nlinarith [sq_nonneg r]
  have h3 : √2 = |r| := by rw [← h2, Real.sqrt_sq_eq_abs]
  rw [hKx, h3]
  rcases abs_choice r with h4 | h4
  · rw [h4]
  · rw [h4, Complex.ofReal_neg]
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      simpa using neg_mem (mem_adjoin_simple_self ℚ (-(r : ℂ)))
    · rw [adjoin_simple_le_iff]
      exact neg_mem (mem_adjoin_simple_self ℚ (r : ℂ))

/-- The group of a real field of `2`-power degree in which only `2` is ramified has at most one
subgroup of index `2`, and it is cyclic. -/
theorem cyclic_real {K : IntermediateField ℚ ℂ} (hK : Ab K) (hR : K ≤ Re) {m : ℕ}
    (hd : Module.finrank ℚ K = 2 ^ m) (ho : OnlyAt 2 K) : IsCyclic Gal(K/ℚ) := by
  refine (cyclic_or_sub hK Nat.prime_two hd).resolve_right ?_
  rintro ⟨L, hL, hLd, he⟩
  have hLa := hK.down hL
  have := hLa.fin
  have hc : Nat.card Gal(L/ℚ) = 4 := hLa.card.trans hLd
  -- two different subgroups of index `2`
  have hz (σ : Gal(L/ℚ)) (hσ : σ ≠ 1) : (Subgroup.zpowers σ).index = 2 := by
    have h1 := (Subgroup.zpowers σ).card_mul_index
    rw [Nat.card_zpowers, orderOf_eq_prime (he σ) hσ, hc] at h1
    omega
  have hq (σ : Gal(L/ℚ)) (hσ : σ ≠ 1) :
      fx L (Subgroup.zpowers σ) = adjoin ℚ {((√2 : ℝ) : ℂ)} := by
    have h1 := (fx_le L (Subgroup.zpowers σ)).trans hL
    exact real_quadratic (hK.down h1) (h1.trans hR) (by rw [finrank_fx hLa, hz σ hσ])
      (OnlyAt.down' hK h1 ho)
  have : Nontrivial Gal(L/ℚ) := by rw [← Finite.one_lt_card_iff_nontrivial, hc]; norm_num
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L/ℚ))
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ Subgroup.zpowers σ := by
    by_contra! h
    have h1 := hz σ hσ
    rw [(Subgroup.eq_top_iff' _).2 h, Subgroup.index_top] at h1
    omega
  have hτ1 : τ ≠ 1 := fun h => hτ (h ▸ one_mem _)
  refine hτ (mem_of_fix hLa fun x hx => ?_)
  rw [hq σ hσ, ← hq τ hτ1] at hx
  exact mem_fx.1 hx τ (Subgroup.mem_zpowers τ)

/-- **Step 5**: the theorem for degree a power of `2` and only `2` ramified. -/
theorem step5 {K : IntermediateField ℚ ℂ} (hK : Ab K) (hd : ∃ m, Module.finrank ℚ K = 2 ^ m)
    (ho : OnlyAt 2 K) : IsCyc K := by
  have : NeZero 4 := ⟨by norm_num⟩
  have h4 : Ab (cyc 4) := ab_cyc 4
  have h4o : OnlyAt 2 (cyc 4) := onlyAt_cyc 2 2
  have h4d : Module.finrank ℚ (cyc 4) = 2 := by rw [finrank_cyc]; decide
  -- the field `K(i)` and its real part `K⁺`
  have hL := hK.sup h4
  have hLd := pow_sup hK h4 Nat.prime_two hd ⟨1, h4d⟩
  have hLo := OnlyAt.sup hK h4 ho h4o
  set L := K ⊔ cyc 4 with hLdef
  have hPa : Ab (L ⊓ Re) := hL.down inf_le_left
  have hPo : OnlyAt 2 (L ⊓ Re : IntermediateField ℚ ℂ) := OnlyAt.down' hL inf_le_left hLo
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank ℚ (L ⊓ Re : IntermediateField ℚ ℂ) = 2 ^ r := by
    obtain ⟨m, hm⟩ := hLd
    have h1 := finrank_dvd hL (inf_le_left : L ⊓ Re ≤ L)
    rw [hm] at h1
    exact ((Nat.dvd_prime_pow Nat.prime_two).1 h1).imp fun _ h => h.2
  -- the field `E = ℚ(ζ) ∩ ℝ` of degree `2^r`
  have : NeZero (2 ^ (r + 2)) := ⟨by positivity⟩
  have hC := ab_cyc (2 ^ (r + 2))
  have hCd : Module.finrank ℚ (cyc (2 ^ (r + 2))) = 2 ^ (r + 1) := by
    rw [finrank_cyc, Nat.totient_prime_pow_succ Nat.prime_two]; norm_num
  have h4C : cyc 4 ≤ cyc (2 ^ (r + 2)) := by
    have : NeZero (2 ^ r) := ⟨by positivity⟩
    have := cyc_le_mul 4 (2 ^ r)
    rwa [show 4 * 2 ^ r = 2 ^ (r + 2) by ring] at this
  have hEa : Ab (cyc (2 ^ (r + 2)) ⊓ Re) := hC.down inf_le_left
  have hEo : OnlyAt 2 (cyc (2 ^ (r + 2)) ⊓ Re : IntermediateField ℚ ℂ) :=
    OnlyAt.down' hC inf_le_left (onlyAt_cyc 2 _)
  have hEd : Module.finrank ℚ (cyc (2 ^ (r + 2)) ⊓ Re : IntermediateField ℚ ℂ) = 2 ^ r := by
    have h1 := finrank_dvd hC (inf_le_left : cyc (2 ^ (r + 2)) ⊓ Re ≤ _)
    rw [hCd] at h1
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    have h2 : 2 ^ (r + 1) ∣ 2 ^ (j + 1) := by
      have h3 := (finrank_dvd (hEa.sup h4) (le_real_sup hC (h4C I_mem))).trans
        (finrank_sup_dvd hEa h4)
      rwa [hCd, hj', h4d, ← pow_succ] at h3
    have h3 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h2
    have h5 : j ≠ r + 1 := by
      rintro rfl
      have := hC.fin
      have h6 := eq_of_le_of_finrank_eq (inf_le_left : cyc (2 ^ (r + 2)) ⊓ Re ≤ _)
        (hj'.trans hCd.symm)
      have h7 : Complex.I ∈ cyc (2 ^ (r + 2)) ⊓ Re := by rw [h6]; exact h4C I_mem
      obtain ⟨s, hs⟩ := mem_Re.1 h7.2
      have := congrArg Complex.im hs
      simp at this
    rw [hj', show j = r by omega]
  -- `K⁺E` is real, so its group is cyclic, and `K⁺ = E`
  obtain ⟨k, hk⟩ := pow_sup hPa hEa Nat.prime_two ⟨r, hr⟩ ⟨r, hEd⟩
  have hcyc := cyclic_real (hPa.sup hEa) (sup_le inf_le_right inf_le_right) hk
    (OnlyAt.sup hPa hEa hPo hEo)
  have hPE : L ⊓ Re = cyc (2 ^ (r + 2)) ⊓ Re :=
    cyclic_unique (hPa.sup hEa) le_sup_left le_sup_right (hr.trans hEd.symm)
  refine ⟨2 ^ (r + 2), Nat.one_le_two_pow, ?_⟩
  have hI : Complex.I ∈ L := (le_sup_right : cyc 4 ≤ L) I_mem
  calc K ≤ L := le_sup_left
    _ ≤ L ⊓ Re ⊔ cyc 4 := le_real_sup hL hI
    _ ≤ cyc (2 ^ (r + 2)) := by rw [hPE]; exact sup_le inf_le_left h4C

/-- `nt.kronecker-weber.theorem.proof`. **The theorem of Kronecker and Weber**: a finite Galois
extension `K ⊂ ℂ` of `ℚ` with a commutative group lies in some `ℚ(e^(2πi/n))`. -/
theorem kroneckerWeber (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hG : ∀ a b : Gal(K/ℚ), a * b = b * a) :
    ∃ n : ℕ, 1 ≤ n ∧ K ≤ adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / n)} := by
  have hK : Ab K := ⟨inferInstance, inferInstance, hG⟩
  refine step1 hK fun p hp L hL hd => step2 hp (fun M hM hMd hMo => ?_) (hK.down hL) hd
  rcases eq_or_ne p 2 with rfl | h2
  · exact step5 hM hMd hMo
  · exact step3 hM hp h2 hMd hMo

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
