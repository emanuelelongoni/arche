import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic

/-!
# The fundamental theorem of algebra by sums and products of two roots

Certifies `ana.complex.fundamental-algebra.proof-by-sums-of-roots`. The instance that says that `ℂ`
is algebraically closed is switched off.
-/

namespace Arche.Lessons.Next.N3Adjoin.SumsOfRoots

open Polynomial Module
open scoped ComplexConjugate

attribute [-instance] Complex.isAlgClosed

/-! ### Step 1 -/

/-- The number `r e^{iφ}` has the square root `√r e^{iφ/2}`. -/
theorem square_root (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  refine ⟨(√‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I / 2), ?_⟩
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), sq, ← Complex.exp_add,
    add_halves, Complex.norm_mul_exp_arg_mul_I]

/-- The formula for the roots of `X² - s X + q`: numbers `α`, `β` with `α + β = s`, `αβ = q`. -/
theorem quadratic (s q : ℂ) : ∃ α β : ℂ, α + β = s ∧ α * β = q := by
  obtain ⟨w, hw⟩ := square_root (s ^ 2 - 4 * q)
  exact ⟨(s + w) / 2, (s - w) / 2, by ring, by linear_combination -hw / 4⟩

/-- Step 1. Every polynomial of degree 2 over `ℂ` is a product of two factors of degree 1. -/
theorem step1 (p : ℂ[X]) (hp : p.natDegree = 2) :
    ∃ p₁ p₂ : ℂ[X], p₁.natDegree = 1 ∧ p₂.natDegree = 1 ∧ p = p₁ * p₂ := by
  have ha : p.coeff 2 ≠ 0 := by
    rw [← hp]; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  obtain ⟨α, β, hs, hq⟩ := quadratic (-p.coeff 1 / p.coeff 2) (p.coeff 0 / p.coeff 2)
  refine ⟨C (p.coeff 2) * (X - C α), X - C β, ?_, natDegree_X_sub_C β, ?_⟩
  · rw [natDegree_C_mul ha, natDegree_X_sub_C]
  · have h1 : p.coeff 1 = -(p.coeff 2 * (α + β)) := by rw [hs]; field_simp
    have h0 : p.coeff 0 = p.coeff 2 * (α * β) := by rw [hq]; field_simp
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, h0, map_neg, map_mul, map_add]
    ring

/-! ### Step 2 -/

section Pairs

variable {L : Type*} [Field L]

/-- The polynomial `g_t`: the product of `X - (x_j + x_k + t x_j x_k)` over the pairs `j < k`. The
pairs are the two-element sub-multisets of the multiset `s` of the roots, each as often as it
occurs. -/
noncomputable def pairs (s : Multiset L) (t : ℤ) : L[X] :=
  ((s.powersetCard 2).map fun p => X - C (p.sum + (t : L) * p.prod)).prod

theorem natDegree_pairs (s : Multiset L) (t : ℤ) :
    (pairs s t).natDegree = s.card * (s.card - 1) / 2 := by
  have e : pairs s t = (((s.powersetCard 2).map fun p => p.sum + (t : L) * p.prod).map
      fun a => X - C a).prod := by rw [Multiset.map_map]; rfl
  rw [e, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Multiset.card_powersetCard,
    Nat.choose_two_right]

/-- A homomorphism that permutes the list of the roots permutes the factors of `g_t`. -/
theorem map_pairs {s : Multiset L} (t : ℤ) (σ : L →+* L) (h : s.map σ = s) :
    (pairs s t).map σ = pairs s t := by
  conv_rhs => rw [pairs, ← h, Multiset.powersetCard_map, Multiset.map_map]
  rw [pairs, ← coe_mapRingHom, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Function.comp_apply, Function.comp_apply, coe_mapRingHom, Polynomial.map_sub, map_X, map_C,
    map_add, map_mul, map_intCast, map_multiset_sum, map_multiset_prod]

theorem eval_pairs {s : Multiset L} {t : ℤ} {y : L} (h : (pairs s t).eval y = 0) :
    ∃ p ∈ s.powersetCard 2, y = p.sum + t * p.prod := by
  rw [pairs, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
    Multiset.mem_map] at h
  obtain ⟨p, hp, h0⟩ := h
  exact ⟨p, hp, sub_eq_zero.mp (by simpa using h0)⟩

end Pairs

/-- The coefficients of `g_t` are real, because the automorphisms over `ℝ` permute the roots and
fix nothing but the real numbers. -/
theorem real_coefficients {L : Type*} [Field L] [Algebra ℝ L] [FiniteDimensional ℝ L]
    [IsGalois ℝ L] {f : ℝ[X]} (hs : (f.map (algebraMap ℝ L)).Splits) (t : ℤ) :
    ∃ g : ℝ[X], g.map (algebraMap ℝ L) = pairs (f.map (algebraMap ℝ L)).roots t := by
  refine (Polynomial.mem_map_range (algebraMap ℝ L)).mpr fun n => ?_
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => ?_
  have hσ : (f.map (algebraMap ℝ L)).roots.map (σ : L →+* L) = (f.map (algebraMap ℝ L)).roots := by
    rw [← hs.roots_map, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun c => σ.commutes c
  have := congrArg (fun q : L[X] => q.coeff n) (map_pairs t (σ : L →+* L) hσ)
  rwa [coeff_map] at this

/-- Step 2 for monic polynomials, by induction on the number `m` of factors 2 in the degree. -/
theorem step2_monic (m : ℕ) : ∀ (u : ℕ) (_ : Odd u) (f : ℝ[X]), f.Monic →
    f.natDegree = 2 ^ m * u → ∃ z : ℂ, aeval z f = 0 := by
  induction m with
  | zero =>
    intro u hu f _ hd
    rw [pow_zero, one_mul] at hd
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hd ▸ hu)
    refine ⟨algebraMap ℝ ℂ x, ?_⟩
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hx, map_zero]
  | succ m ih =>
    intro u hu f hm hd
    -- the splitting field `L` of `(X² + 1) f`, and `ℂ ⊆ L`
    let r : ℝ[X] := (X ^ 2 + C 1) * f
    let L := r.SplittingField
    have hq : (X ^ 2 + C 1 : ℝ[X]) ≠ 0 := X_pow_add_C_ne_zero two_pos 1
    have hr : r ≠ 0 := mul_ne_zero hq hm.ne_zero
    have : Normal ℝ L := Normal.of_isSplittingField r
    have : IsGalois ℝ L := {}
    have hrs : (r.map (algebraMap ℝ L)).Splits := SplittingField.splits r
    have hr0 : r.map (algebraMap ℝ L) ≠ 0 := Polynomial.map_ne_zero hr
    have hfs : (f.map (algebraMap ℝ L)).Splits :=
      hrs.of_dvd hr0 (Polynomial.map_dvd _ (dvd_mul_left _ _))
    have hqs : ((X ^ 2 + C 1 : ℝ[X]).map (algebraMap ℝ L)).Splits :=
      hrs.of_dvd hr0 (Polynomial.map_dvd _ (dvd_mul_right _ _))
    obtain ⟨i, hi⟩ := hqs.exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_add_C two_pos]; decide)
    have hi' : i * i = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa [sq] using hi
    let φ : ℂ →ₐ[ℝ] L := Complex.lift ⟨i, hi'⟩
    have hφ : Function.Injective φ := φ.toRingHom.injective
    -- the roots `x₁, …, x_d` of `f` in `L`
    set s := (f.map (algebraMap ℝ L)).roots with hsdef
    have hcard : s.card = 2 ^ (m + 1) * u := by
      rw [hsdef, ← hfs.natDegree_eq_card_roots, natDegree_map, hd]
    -- the degree of `g_t` is `2 ^ m * (u * (d - 1))`
    have hdeg : s.card * (s.card - 1) / 2 = 2 ^ m * (u * (s.card - 1)) := by
      conv_lhs => rw [show s.card * (s.card - 1) = 2 * (2 ^ m * (u * (s.card - 1))) by
        conv_lhs => enter [1]; rw [hcard]
        ring]
      exact Nat.mul_div_cancel_left _ two_pos
    have hodd : Odd (u * (s.card - 1)) := by
      refine hu.mul (Nat.Even.sub_odd ?_ ?_ odd_one)
      · rw [hcard]; exact Nat.mul_pos (by positivity) hu.pos
      · rw [hcard, pow_succ, mul_assoc]; exact (even_two_mul u).mul_left _
    -- for each integer `t` a pair with `x_j + x_k + t x_j x_k ∈ ℂ`
    have hpair (t : ℤ) : ∃ p : {p // p ∈ s.powersetCard 2}, ∃ z : ℂ,
        φ z = p.1.sum + t * p.1.prod := by
      obtain ⟨g, hg⟩ := real_coefficients hfs t
      have hgm : g.Monic := by
        refine Polynomial.monic_of_injective (algebraMap ℝ L).injective ?_
        rw [hg, pairs]
        exact monic_multiset_prod_of_monic _ _ fun p _ => monic_X_sub_C (p.sum + (t : L) * p.prod)
      obtain ⟨z, hz⟩ := ih _ hodd g hgm (by
        rw [← natDegree_map (algebraMap ℝ L), hg, natDegree_pairs, hdeg])
      obtain ⟨p, hp, e⟩ := eval_pairs (s := s) (t := t) (y := φ z) (by
        rw [← hg, eval_map, ← aeval_def, aeval_algHom_apply, hz, map_zero])
      exact ⟨⟨p, hp⟩, z, e⟩
    choose P z hz using hpair
    -- one pair serves two integers
    have : Finite {p // p ∈ s.powersetCard 2} := by
      classical
      exact Finite.of_equiv {p // p ∈ (s.powersetCard 2).toFinset}
        (Equiv.subtypeEquivRight fun p => Multiset.mem_toFinset)
    obtain ⟨t, t', htt, hP⟩ := Finite.exists_ne_map_eq_of_infinite P
    have h1 := hz t
    have h2 := hz t'
    rw [← hP] at h2
    obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.mp (P t).2
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    simp only [hab, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.prod_cons,
      Multiset.sum_singleton, Multiset.prod_singleton] at h1 h2
    have hne : ((t : ℂ) - t') ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne htt)
    have hneL : ((t : L) - t') ≠ 0 := by
      have := (map_ne_zero_iff φ hφ).mpr hne
      simpa using this
    -- the product and the sum of the two roots lie in `ℂ`
    have hprod : φ ((z t - z t') / (t - t')) = a * b := by
      rw [map_div₀, map_sub, map_sub, map_intCast, map_intCast, h1, h2, div_eq_iff hneL]
      ring
    have hsum : φ (z t - t * ((z t - z t') / (t - t'))) = a + b := by
      rw [map_sub, map_mul, hprod, map_intCast, h1]
      ring
    -- so `x_j` is a root of a polynomial of degree 2 over `ℂ`, and lies in `ℂ`
    obtain ⟨α, β, hs, hp⟩ := quadratic (z t - t * ((z t - z t') / (t - t')))
      ((z t - z t') / (t - t'))
    rw [← hs, map_add] at hsum
    rw [← hp, map_mul] at hprod
    have hmem : a ∈ s := Multiset.mem_of_le hle (by rw [hab]; simp)
    have hroot : aeval a f = 0 := by
      have := (mem_roots'.mp (hsdef ▸ hmem)).2
      rwa [IsRoot, eval_map, ← aeval_def] at this
    have h0 : (a - φ α) * (a - φ β) = 0 := by linear_combination a * (-hsum) + hprod
    rcases mul_eq_zero.mp h0 with h | h
    · refine ⟨α, hφ ?_⟩
      rw [map_zero, ← aeval_algHom_apply, ← sub_eq_zero.mp h, hroot]
    · refine ⟨β, hφ ?_⟩
      rw [map_zero, ← aeval_algHom_apply, ← sub_eq_zero.mp h, hroot]

/-- Step 2. Every polynomial of degree at least 1 with real coefficients has a root in `ℂ`. -/
theorem step2 (f : ℝ[X]) (hf : 0 < f.natDegree) : ∃ z : ℂ, aeval z f = 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hl : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)
  obtain ⟨m, u, hu, hd⟩ := Nat.exists_eq_two_pow_mul_odd hf.ne'
  obtain ⟨z, hz⟩ := step2_monic m u hu (f * C f.leadingCoeff⁻¹) (monic_mul_leadingCoeff_inv hf0)
    (by rw [natDegree_mul_C hl, hd])
  refine ⟨z, ?_⟩
  rw [map_mul, aeval_C, mul_eq_zero] at hz
  exact hz.resolve_right ((_root_.map_ne_zero _).mpr hl)

/-! ### Step 3 -/

/-- `ana.complex.fundamental-algebra.proof-by-sums-of-roots`. Every polynomial of degree at least 1
over `ℂ` has a root in `ℂ`. The real polynomial `p p̄` has a root `z`, and `z` or `z̄` is a root
of `p`. -/
theorem fundamental (p : ℂ[X]) (hp : 0 < p.natDegree) : ∃ z : ℂ, p.eval z = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  let c := starRingEnd ℂ
  let q := p.map c
  have hcc : c.comp c = RingHom.id ℂ := RingHom.ext Complex.conj_conj
  -- `p p̄` equals its conjugate, so its coefficients are real
  have hsym : (p * q).map c = p * q := by
    rw [Polynomial.map_mul, Polynomial.map_map, hcc, Polynomial.map_id, mul_comm]
  obtain ⟨f, hf⟩ : ∃ f : ℝ[X], f.map (algebraMap ℝ ℂ) = p * q := by
    refine (Polynomial.mem_map_range (algebraMap ℝ ℂ)).mpr fun n => ?_
    have := congrArg (fun r : ℂ[X] => r.coeff n) hsym
    rw [coeff_map] at this
    exact ⟨((p * q).coeff n).re, Complex.conj_eq_iff_re.mp this⟩
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  have hdeg : 0 < f.natDegree := by
    rw [← natDegree_map (algebraMap ℝ ℂ), hf, natDegree_mul hp0 hq0]; omega
  obtain ⟨z, hz⟩ := step2 f hdeg
  rw [aeval_def, ← eval_map, hf, eval_mul] at hz
  by_cases h : p.eval z = 0
  · exact ⟨z, h⟩
  · refine ⟨c z, ?_⟩
    have h1 : q.eval z = 0 := (mul_eq_zero.mp hz).resolve_left h
    have h2 : (q.map c).eval (c z) = c (q.eval z) := eval_map_apply c z
    rwa [h1, map_zero, Polynomial.map_map, hcc, Polynomial.map_id] at h2

/-- The remark that sums alone are not enough: `1 + i` and `-1 - i` are roots of `X⁴ + 4`, their sum
is the real number 0, and their product `-2i` is not real. -/
theorem sums_alone :
    (X ^ 4 + 4 : ℂ[X]).eval (1 + Complex.I) = 0 ∧ (X ^ 4 + 4 : ℂ[X]).eval (-1 - Complex.I) = 0 ∧
    (1 + Complex.I) + (-1 - Complex.I) = 0 ∧
    (1 + Complex.I) * (-1 - Complex.I) = -2 * Complex.I ∧
    ∀ x : ℝ, (x : ℂ) ≠ -2 * Complex.I := by
  have h2 := Complex.I_sq
  have h4 := Complex.I_pow_four
  refine ⟨?_, ?_, by ring, by linear_combination -h2, fun x hx => ?_⟩
  · simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    linear_combination h4 + (4 * Complex.I + 6) * h2
  · simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    linear_combination h4 + (4 * Complex.I + 6) * h2
  · have := congrArg Complex.im hx
    norm_num at this

end Arche.Lessons.Next.N3Adjoin.SumsOfRoots
