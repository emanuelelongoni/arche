import Arche.Lessons.DedekindZeta.FalseZetaRamified
import Arche.Lessons.DedekindZeta.FalseZetaGalois
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-! The fields `ℚ(⁸√3)` and `ℚ(⁸√48)`: `nt.dedekind-zeta.false-zeta.witness`. -/

namespace Arche.Lessons.DedekindZeta.FalseZeta
open NumberField Ideal IsDedekindDomain Module Polynomial
open Arche.Lessons.DedekindZeta.SharedPrimes Arche.Lessons.DedekindZeta.SharedOrder
open Arche.Lessons.DedekindZeta.FalseZetaRamified
open scoped IntermediateField
noncomputable section

/-- The criterion of Eisenstein for the prime `3`. -/
lemma irreducible {n : ℤ} (h3 : (3 : ℤ) ∣ n) (h9 : ¬ (9 : ℤ) ∣ n) :
    Irreducible (X ^ 8 - C n : ℤ[X]) := by
  have deg : (X ^ 8 - C n : ℤ[X]).natDegree = 8 := natDegree_X_pow_sub_C n
  have mon : (X ^ 8 - C n : ℤ[X]).Monic := monic_X_pow_sub_C n (by norm_num)
  have pr : (span {(3 : ℤ)}).IsPrime :=
    (span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_three)
  refine IsEisensteinAt.irreducible (𝓟 := span {(3 : ℤ)}) ⟨?_, ?_, ?_⟩ pr mon.isPrimitive
    (by rw [deg]; norm_num)
  · rw [mon.leadingCoeff, mem_span_singleton]; norm_num
  · intro i hi
    rw [deg] at hi
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by omega), mem_span_singleton]
    split_ifs
    · simpa using h3
    · simp
  · rw [span_singleton_pow, mem_span_singleton]
    simpa using h9

section Field
variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {n : ℤ}

lemma minpoly_eq (hθ : θ ^ 8 = n) (h3 : (3 : ℤ) ∣ n) (h9 : ¬ (9 : ℤ) ∣ n) :
    minpoly ℤ θ = X ^ 8 - C n := by
  have mon : (X ^ 8 - C n : ℤ[X]).Monic := monic_X_pow_sub_C n (by norm_num)
  have int : IsIntegral ℤ θ := θ.isIntegral
  have dvd : minpoly ℤ θ ∣ X ^ 8 - C n := minpoly.isIntegrallyClosed_dvd int (by simp [hθ])
  exact eq_of_monic_of_associated (minpoly.monic int) mon
    ((minpoly.irreducible int).associated_of_dvd (irreducible h3 h9) dvd)

/-- The index of `ℤ[θ]` is only divisible by prime numbers that divide `8n`. -/
lemma exponent {p : ℕ} (hm : minpoly ℤ θ = X ^ 8 - C n) (hθ : θ ^ 8 = n)
    (gen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (h : ¬ (p : ℤ) ∣ 8 * n) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ := by
  intro hd
  apply h
  have key := conductor_mul_differentIdeal ℤ ℚ K θ gen
  have mem : aeval θ (derivative (minpoly ℤ θ)) ∈ conductor ℤ θ := by
    have : aeval θ (derivative (minpoly ℤ θ)) ∈ conductor ℤ θ * differentIdeal ℤ (𝓞 K) := by
      rw [key]; exact mem_span_singleton_self _
    exact mul_le_left this
  have mem' : ((8 * n : ℤ) : 𝓞 K) ∈ conductor ℤ θ := by
    have := mul_mem_left _ θ mem
    rw [hm] at this
    convert this using 1
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_natCast,
      map_pow, aeval_X]
    push_cast
    rw [← hθ]; ring
  have : (8 * n : ℤ) ∈ under ℤ (conductor ℤ θ) := by
    rw [under_def, mem_comap]; simpa using mem'
  rw [← Int.ideal_span_absNorm_eq_self (under ℤ (conductor ℤ θ)), mem_span_singleton] at this
  exact (Int.natCast_dvd_natCast.mpr hd).trans this
end Field

/-- One of the numbers `-1`, `2`, `-2` is a square modulo `p`, so `16` is an eighth power. -/
lemma eighth_power {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) : ∃ c : ZMod p, c ^ 8 = 16 := by
  have char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) := by
    by_contra h
    push Not at h
    obtain ⟨a, b, c⟩ := h
    have a' := (quadraticChar_neg_one_iff_not_isSquare).mpr a
    have b' := (quadraticChar_neg_one_iff_not_isSquare).mpr b
    refine c ((quadraticChar_one_iff_isSquare (neg_ne_zero.mpr two)).mp ?_)
    rw [show (-2 : ZMod p) = -1 * 2 by ring, map_mul, a', b']; norm_num
  rcases this with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨1 + u, ?_⟩
    have e : (1 + u) ^ 2 = 2 * u := by linear_combination -hu
    rw [show (1 + u) ^ 8 = ((1 + u) ^ 2) ^ 4 by ring, e]
    linear_combination (-16 * (u ^ 2 - 1)) * hu
  · exact ⟨u, by linear_combination (-(u ^ 6) - 2 * u ^ 4 - 4 * u ^ 2 - 8) * hu⟩
  · exact ⟨u, by linear_combination (-(u ^ 6) + 2 * u ^ 4 - 4 * u ^ 2 + 8) * hu⟩

section Large
variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
  {θ : 𝓞 K} {θ' : 𝓞 K'} {n n' : ℤ} {p : ℕ} [Fact p.Prime]

lemma scale {c : ZMod p} {a b : ℤ} (h : (a : ZMod p) * c ^ 8 = b) :
    ((X ^ 8 - C a : ℤ[X]).map (Int.castRingHom (ZMod p))).scaleRoots c =
      (X ^ 8 - C b : ℤ[X]).map (Int.castRingHom (ZMod p)) := by
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_C, eq_intCast,
    eq_intCast]
  ext i
  rw [coeff_scaleRoots, natDegree_X_pow_sub_C, coeff_sub, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases h0 : i = 0
  · subst h0; simp [← h]
  · by_cases h8 : i = 8
    · subst h8; simp
    · simp [h0, h8]

omit [NumberField K] [NumberField K'] in
lemma factor_scale {c : ZMod p} (hc : c ≠ 0) (hm : minpoly ℤ θ = X ^ 8 - C n)
    (hm' : minpoly ℤ θ' = X ^ 8 - C n') (h : (n : ZMod p) * c ^ 8 = n') {F : (ZMod p)[X]}
    (hF : F ∈ NumberField.RingOfIntegers.monicFactorsMod θ p) :
    F.scaleRoots c ∈ NumberField.RingOfIntegers.monicFactorsMod θ' p := by
  rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff] at hF ⊢
  obtain ⟨a, b, d⟩ := hF
  refine ⟨a.scaleRoots hc.isUnit, (monic_scaleRoots_iff c).mpr b, ?_⟩
  rw [hm] at d
  rw [hm', ← scale h]
  exact scaleRoots_dvd _ _ d

/-- The irreducible factors modulo `p` correspond to each other. -/
def factors {c : ZMod p} (hc : c ≠ 0) (hm : minpoly ℤ θ = X ^ 8 - C n)
    (hm' : minpoly ℤ θ' = X ^ 8 - C n') (h : (n : ZMod p) * c ^ 8 = n') :
    NumberField.RingOfIntegers.monicFactorsMod θ p ≃ NumberField.RingOfIntegers.monicFactorsMod θ' p where
  toFun F := ⟨F.1.scaleRoots c, factor_scale hc hm hm' h F.2⟩
  invFun F := ⟨F.1.scaleRoots c⁻¹, factor_scale (inv_ne_zero hc) hm' hm
    (by rw [← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, mul_one]) F.2⟩
  left_inv F := by
    ext1; simp only [← scaleRoots_mul, mul_inv_cancel₀ hc, scaleRoots_one]
  right_inv F := by
    ext1; simp only [← scaleRoots_mul, inv_mul_cancel₀ hc, scaleRoots_one]

/-- The primes from `5` on. -/
theorem large (h5 : 5 ≤ p) (hθ : θ ^ 8 = (3 : ℤ)) (hθ' : θ' ^ 8 = (48 : ℤ))
    (gen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (gen' : Algebra.adjoin ℚ {(θ' : K')} = ⊤) :
    ∃ e : Over K p ≃ Over K' p, ∀ P, absNorm (e P).1 = absNorm P.1 := by
  have hp : p.Prime := Fact.out
  have hm := minpoly_eq hθ (by norm_num) (by norm_num)
  have hm' := minpoly_eq hθ' (by norm_num) (by norm_num)
  have small (k : ℤ) (a b : ℕ) (hk : k = 2 ^ a * 3 ^ b) : ¬ (p : ℤ) ∣ k := by
    rw [hk]
    intro h
    have h : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  have ex := exponent hm hθ gen (small _ 3 1 (by norm_num))
  have ex' := exponent hm' hθ' gen' (small _ 7 1 (by norm_num))
  obtain ⟨c, hc⟩ := eighth_power h5
  have c0 : c ≠ 0 := by
    rintro rfl
    have h : ((16 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [← hc]; norm_num
    exact small 16 4 0 (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  let E := factors c0 hm hm' (by rw [hc]; norm_num)
  let f := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod ex
  let f' := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod ex'
  refine ⟨f.trans (E.trans f'.symm), fun P => ?_⟩
  obtain ⟨F, rfl⟩ := f.symm.surjective P
  have a : absNorm (f.symm F).1 = p ^ F.1.natDegree := by
    have := (f.symm F).2.1
    have := (f.symm F).2.2
    rw [← pow_inertiaDeg p (f.symm F).1]
    congr 1
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' ex F.2
  have b (F' : NumberField.RingOfIntegers.monicFactorsMod θ' p) :
      absNorm (f'.symm F').1 = p ^ F'.1.natDegree := by
    have := (f'.symm F').2.1
    have := (f'.symm F').2.2
    rw [← pow_inertiaDeg p (f'.symm F').1]
    congr 1
    exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' ex' F'.2
  rw [a, Equiv.trans_apply, Equiv.trans_apply, f.apply_symm_apply, b]
  congr 1
  exact natDegree_scaleRoots _ _
end Large

/-- The two real numbers. -/
def α : ℝ := (3 : ℝ) ^ ((8 : ℕ) : ℝ)⁻¹
/-- The two real numbers. -/
def β : ℝ := (48 : ℝ) ^ ((8 : ℕ) : ℝ)⁻¹

lemma α_pow : 0 < α ∧ α ^ 8 = 3 :=
  ⟨by unfold α; positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
lemma β_pow : 0 < β ∧ β ^ 8 = 48 :=
  ⟨by unfold β; positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩

section Simple
variable {x : ℝ} {n : ℤ} (hx : x ^ 8 = n)
include hx

lemma integral : IsIntegral ℤ x := IsIntegral.of_pow (n := 8) (by norm_num) (by
  rw [hx]; exact isIntegral_algebraMap (R := ℤ) (x := n))

lemma degree (h3 : (3 : ℤ) ∣ n) (h9 : ¬ (9 : ℤ) ∣ n) : finrank ℚ ℚ⟮x⟯ = 8 := by
  have int := integral hx
  rw [IntermediateField.adjoin.finrank int.tower_top]
  have mon : (X ^ 8 - C n : ℤ[X]).Monic := monic_X_pow_sub_C n (by norm_num)
  have irr := (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp (irreducible h3 h9)
  rw [← minpoly.eq_of_irreducible_of_monic irr (by simp [hx]) (mon.map _),
    mon.natDegree_map, natDegree_X_pow_sub_C]

lemma numberField : NumberField ℚ⟮x⟯ where
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (integral hx).tower_top

lemma generator : ∃ θ : 𝓞 ℚ⟮x⟯, ((θ : ℚ⟮x⟯) : ℝ) = x ∧ θ ^ 8 = (n : 𝓞 ℚ⟮x⟯) ∧
    Algebra.adjoin ℚ {(θ : ℚ⟮x⟯)} = ⊤ := by
  let g : ℚ⟮x⟯ := IntermediateField.AdjoinSimple.gen ℚ x
  have g8 : g ^ 8 = (n : ℚ⟮x⟯) := by
    apply Subtype.ext
    simpa [g] using hx
  have int : IsIntegral ℤ g := IsIntegral.of_pow (n := 8) (by norm_num) (by
    rw [g8]; exact isIntegral_algebraMap (R := ℤ) (x := n))
  refine ⟨⟨g, int⟩, rfl, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    exact (map_pow _ _ _).trans (g8.trans (map_intCast _ _).symm)
  · have := (IntermediateField.adjoin.powerBasis (K := ℚ) (integral hx).tower_top).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
end Simple

instance : NumberField ℚ⟮α⟯ := numberField (n := 3) (by exact_mod_cast α_pow.2)
instance : NumberField ℚ⟮β⟯ := numberField (n := 48) (by exact_mod_cast β_pow.2)

/-- The prime ideals above a prime number have the same norms in both fields. -/
theorem same_norms {p : ℕ} (hp : p.Prime) :
    ∃ e : Over ℚ⟮α⟯ p ≃ Over ℚ⟮β⟯ p, ∀ P, absNorm (e P).1 = absNorm P.1 := by
  have hα : α ^ 8 = ((3 : ℤ) : ℝ) := by exact_mod_cast α_pow.2
  have hβ : β ^ 8 = ((48 : ℤ) : ℝ) := by exact_mod_cast β_pow.2
  obtain ⟨θ, -, hθ, gen⟩ := generator hα
  obtain ⟨θ', -, hθ', gen'⟩ := generator hβ
  have : Fact p.Prime := ⟨hp⟩
  by_cases h5 : 5 ≤ p
  · exact large h5 hθ hθ' gen gen'
  have d := degree hα (by norm_num) (by norm_num)
  have d' := degree hβ (by norm_num) (by norm_num)
  have : ((Over ℚ⟮α⟯ p).ncard = 1 ∧ ∀ P ∈ Over ℚ⟮α⟯ p, absNorm P = p) ∧
      ((Over ℚ⟮β⟯ p).ncard = 1 ∧ ∀ P ∈ Over ℚ⟮β⟯ p, absNorm P = p) := by
    have p23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    push_cast at hθ hθ'
    rcases p23 with rfl | rfl
    · exact ⟨totally_ramified d hp fun Q hQ => at_two hQ hθ,
        totally_ramified d' hp fun Q hQ => at_two' hQ hθ'⟩
    · exact ⟨totally_ramified d hp fun Q hQ => at_three hQ (k := 0) (by rw [hθ]; norm_num),
        totally_ramified d' hp fun Q hQ => at_three hQ (k := 4) (by rw [hθ']; norm_num)⟩
  obtain ⟨⟨c, n⟩, c', n'⟩ := this
  have := (over_finite ℚ⟮α⟯ hp).fintype
  have := (over_finite ℚ⟮β⟯ hp).fintype
  refine ⟨Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, c, c']),
    fun P => by rw [n _ P.2, n' _ (Subtype.property _)]⟩

/-- So the zeta functions are equal. -/
theorem same_zeta {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ⟮α⟯ s = dedekindZeta ℚ⟮β⟯ s := by
  refine (hasProd_primes _ hs).unique ((hasProd_primes _ hs).congr_fun fun p => ?_)
  obtain ⟨e, he⟩ := same_norms p.2
  rw [localFactor, localFactor, ← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem,
    ← finprod_comp_equiv e]
  exact finprod_congr fun P => by rw [he]

/-- `2` is not a square modulo `3`. -/
lemma two_not_square : ∀ t : ZMod 3, t ^ 2 ≠ 2 := by decide

/-- The fields are not isomorphic. -/
theorem not_isomorphic : IsEmpty (ℚ⟮α⟯ ≃+* ℚ⟮β⟯) := by
  refine ⟨fun e => ?_⟩
  have hα : α ^ 8 = ((3 : ℤ) : ℝ) := by exact_mod_cast α_pow.2
  have hβ : β ^ 8 = ((48 : ℤ) : ℝ) := by exact_mod_cast β_pow.2
  obtain ⟨θ, θα, hθ, -⟩ := generator hα
  obtain ⟨θ', -, hθ', -⟩ := generator hβ
  let γ : ℚ⟮α⟯ := e.symm θ'
  have γ8 : γ ^ 8 = 48 := by
    simp only [γ]
    rw [← map_pow, ← map_pow, hθ', map_intCast, map_intCast]; norm_num
  -- `γ = ± √2 α`
  let r : ℚ⟮α⟯ := γ / θ
  have r2 : r ^ 2 = 2 := by
    apply (algebraMap ℚ⟮α⟯ ℝ).injective
    rw [map_pow, map_ofNat]
    have h : ((r : ℝ) ^ 2) ^ 4 = 2 ^ 4 := by
      have : (r : ℝ) = (γ : ℝ) / α := by simp only [r]; push_cast; rw [θα]
      have h8 : (γ : ℝ) ^ 8 = 48 := by
        have := congrArg (algebraMap ℚ⟮α⟯ ℝ) γ8
        rw [map_pow, map_ofNat] at this
        exact this
      rw [this, ← pow_mul, div_pow, h8, hα]; norm_num
    have := (pow_left_inj₀ (sq_nonneg (r : ℝ)) (by norm_num) (by norm_num)).mp h
    exact this
  have int : IsIntegral ℤ r := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [r2]; exact isIntegral_algebraMap (R := ℤ) (x := 2))
  let ρ : 𝓞 ℚ⟮α⟯ := ⟨r, int⟩
  have ρ2 : ρ ^ 2 = 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_ofNat]; exact r2
  -- the residue field above `3` has three elements
  have h3 : Nat.Prime 3 := by norm_num
  have := maximal h3
  obtain ⟨⟨P, hP⟩⟩ := (span {((3 : ℕ) : ℤ)}).nonempty_primesOver (S := 𝓞 ℚ⟮α⟯)
  push_cast at hθ
  have N := (totally_ramified (degree hα (by norm_num) (by norm_num)) h3 fun Q hQ =>
    at_three hQ (k := 0) (by rw [hθ]; norm_num)).2 P hP
  have pr := hP.1
  have : Fact (Nat.Prime 3) := ⟨h3⟩
  have mem : ((3 : ℕ) : 𝓞 ℚ⟮α⟯) ∈ P := by have := absNorm_mem P; rwa [N] at this
  have : CharP (𝓞 ℚ⟮α⟯ ⧸ P) 3 := by
    refine (CharP.charP_iff_prime_eq_zero h3).mpr ?_
    rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr mem
  have card : Nat.card (𝓞 ℚ⟮α⟯ ⧸ P) = 3 := by rw [← N, absNorm_apply]; rfl
  have : Finite (𝓞 ℚ⟮α⟯ ⧸ P) := Nat.finite_of_card_ne_zero (by rw [card]; norm_num)
  have bij : Function.Surjective (ZMod.castHom (dvd_refl 3) (𝓞 ℚ⟮α⟯ ⧸ P)) :=
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨RingHom.injective _, by rw [card, Nat.card_zmod]⟩).2
  obtain ⟨t, ht⟩ := bij (Ideal.Quotient.mk P ρ)
  have : (ZMod.castHom (dvd_refl 3) (𝓞 ℚ⟮α⟯ ⧸ P)) (t ^ 2) = ZMod.castHom (dvd_refl 3) _ 2 := by
    rw [map_pow, ht, ← map_pow, ρ2, map_ofNat, map_ofNat]
  have := RingHom.injective _ this
  exact two_not_square t this

/-- nt.dedekind-zeta.false-zeta.witness. The two fields with their degrees, the norms of the
prime ideals, the zeta functions, and that the fields are not isomorphic. The last clause is the
paragraph "What is true". -/
theorem false_zeta :
    (0 < α ∧ α ^ 8 = 3) ∧ (0 < β ∧ β ^ 8 = 48) ∧
    finrank ℚ ℚ⟮α⟯ = 8 ∧ finrank ℚ ℚ⟮β⟯ = 8 ∧
    (∀ p : ℕ, p.Prime → ∃ e : Over ℚ⟮α⟯ p ≃ Over ℚ⟮β⟯ p, ∀ P, absNorm (e P).1 = absNorm P.1) ∧
    (∀ s : ℂ, 1 < s.re → dedekindZeta ℚ⟮α⟯ s = dedekindZeta ℚ⟮β⟯ s) ∧
    IsEmpty (ℚ⟮α⟯ ≃+* ℚ⟮β⟯) ∧
    ∀ (L M : Type*) [Field L] [NumberField L] [Field M] [NumberField M] [IsGalois ℚ L]
      [IsGalois ℚ M], (∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta M s) →
      Nonempty (L ≃+* M) :=
  ⟨α_pow, β_pow, degree (n := 3) (by exact_mod_cast α_pow.2) (by norm_num) (by norm_num),
    degree (n := 48) (by exact_mod_cast β_pow.2) (by norm_num) (by norm_num),
    fun _ hp => same_norms hp, fun _ hs => same_zeta hs, not_isomorphic,
    fun L M _ _ _ _ _ _ h => FalseZetaGalois.galois L M h⟩

end
end Arche.Lessons.DedekindZeta.FalseZeta
