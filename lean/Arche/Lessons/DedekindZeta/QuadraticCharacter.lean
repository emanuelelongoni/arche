import Arche.Lessons.DedekindZeta.SharedQuadratic
import Arche.Lessons.DedekindZeta.SharedCharacters
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant

/-! Steps 1 and 2 of `nt.dedekind-zeta.quadratic.proof`: the character of a quadratic field `K`,
read off from the action of the automorphisms `σ_a` of the cyclotomic field `ℚ(e^{2πi/|D|})` on
`K`, and its primitivity. The theorem on the zeta function is in `Quadratic.lean`. -/

namespace Arche.Lessons.DedekindZeta.QuadraticCharacter
open NumberField Ideal Module Polynomial
open Arche.Lessons.AnalyticPrimes Arche.Lessons.DedekindZeta.SharedCharacters
open Arche.Lessons.DedekindZeta.SharedPrimes Arche.Lessons.DedekindZeta.SharedQuadratic
noncomputable section

section Frobenius
variable {K : Type*} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]

/-- The automorphism `σ_a` of the cyclotomic field with `σ_a ζ = ζ ^ a`. -/
def σ (a : (ZMod m)ˣ) : Gal(L/ℚ) :=
  (IsCyclotomicExtension.autEquivPow L (cyclotomic.irreducible_rat (NeZero.pos m))).symm a

lemma σ_apply (a : (ZMod m)ˣ) {x : L} (hx : x ^ m = 1) : σ L a x = x ^ (a : ZMod m).val := by
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
    (cyclotomic.irreducible_rat (NeZero.pos m)) (σ L a) hx, σ, MulEquiv.apply_symm_apply]

/-- An automorphism that acts on the roots of unity as the power `n` is `σ_a` with `a = n`. -/
lemma eq_σ {τ : Gal(L/ℚ)} {ζ : L} (hζ : IsPrimitiveRoot ζ m) {n : ℕ} (a : (ZMod m)ˣ)
    (ha : (a : ZMod m) = n) (h : τ ζ = ζ ^ n) : τ = σ L a := by
  let e := IsCyclotomicExtension.autEquivPow L (cyclotomic.irreducible_rat (NeZero.pos m))
  have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
    (cyclotomic.irreducible_rat (NeZero.pos m)) τ hζ.pow_eq_one
  rw [h] at h1
  apply e.injective
  rw [σ, MulEquiv.apply_symm_apply]
  ext
  rw [ha]
  rw [pow_eq_pow_mod n hζ.pow_eq_one] at h1
  have := hζ.pow_inj (Nat.mod_lt _ (NeZero.pos m)) (ZMod.val_lt _) h1
  rw [← ZMod.natCast_mod n m, this]; simp [e]

variable [Algebra K L] [IsGalois ℚ K]

/-- The Frobenius element of `p` in `K` is the restriction of `σ_p`. -/
lemma frobenius {p : ℕ} (hp : p.Prime) (a : (ZMod m)ˣ) (ha : (a : ZMod m) = p) :
    ∃ P ∈ Over K p, IsArithFrobAt ℤ ((σ L a).restrictNormal K) P := by
  have := maximal hp
  obtain ⟨⟨Q, hQ, hQp⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 L)
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {m} ℚ L
  have Q0 : Q ≠ ⊥ := ne_bot_of_mem_primesOver (bot_ne hp) ⟨hQ, hQp⟩
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q Q0
  have card : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← hQp.over, ← Submodule.cardQuot_apply, ← absNorm_apply]; simp
  have F := IsArithFrobAt.arithFrobAt ℤ Gal(L/ℚ) Q
  set τ := arithFrobAt ℤ Gal(L/ℚ) Q
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ L
  have hm : ((m : ℕ) : 𝓞 L) ∉ Q := by
    intro h
    have : (m : ℤ) ∈ Q.under ℤ := by simpa [under_def, mem_comap] using h
    rw [← hQp.over, mem_span_singleton] at this
    have cop : IsUnit ((p : ℕ) : ZMod m) := ha ▸ a.isUnit
    exact (ZMod.isUnit_prime_iff_not_dvd hp).mp cop (by exact_mod_cast this)
  have h1 := F.apply_of_pow_eq_one (ζ := hζ.toInteger) (m := m)
    (hζ.toInteger_isPrimitiveRoot.pow_eq_one) hm
  rw [card] at h1
  have h2 : τ (IsCyclotomicExtension.zeta m ℚ L) = IsCyclotomicExtension.zeta m ℚ L ^ p := by
    have := congrArg (algebraMap (𝓞 L) L) h1
    simpa [← RingOfIntegers.coe_eq_algebraMap, hζ.coe_toInteger] using this
  have eq := eq_σ L hζ a ha h2
  refine ⟨Q.under (𝓞 K), ⟨inferInstance, ⟨?_⟩⟩, ?_⟩
  · rw [under_under]; exact hQp.over
  · intro x
    rw [under_under, card, under_def, mem_comap, map_sub, map_pow]
    have := F (algebraMap (𝓞 K) (𝓞 L) x)
    rw [card] at this
    convert this using 2
    apply RingOfIntegers.ext
    rw [eq]
    exact AlgEquiv.restrictNormal_commutes (σ L a) K (x : K)

omit [IsGalois ℚ K] in
/-- Part (d) of the theorem on Frobenius elements for a quadratic field. -/
lemma frobenius_eq_one_iff (h2 : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hD : ¬ (p : ℤ) ∣ discr K) {P : Ideal (𝓞 K)} (hP : P ∈ Over K p) {τ : Gal(K/ℚ)}
    (F : IsArithFrobAt ℤ τ P) : τ = 1 ↔ value K p = 1 := by
  have := maximal hp
  have hP1 := hP.1
  have hP2 := hP.2
  have P0 : P ≠ ⊥ := ne_bot_of_mem_primesOver (bot_ne hp) hP
  have mx : P.IsMaximal := hP1.isMaximal P0
  have : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P P0
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have card : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hP2.over, ← Submodule.cardQuot_apply, ← absNorm_apply]; simp
  have unram := (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hD
    P mx hP2
  constructor
  · rintro rfl
    have fix : ∀ x : 𝓞 K ⧸ P, x ^ p = x := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have := F x
      rw [card] at this
      rw [← map_pow, eq_comm, Ideal.Quotient.eq]
      simpa using this
    rcases cases h2 hp with ⟨N, -, v⟩ | ⟨N, -, v⟩ | ⟨N, -, v⟩
    · exact v
    · exfalso
      let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      have c : Fintype.card (𝓞 K ⧸ P) = p ^ 2 := by
        rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← absNorm_apply, N.norm P hP]
      have ne := Polynomial.X_pow_sub_X_ne_zero (R := 𝓞 K ⧸ P) hp.one_lt
      have := card_le_degree_of_subset_roots (p := (X ^ p - X : (𝓞 K ⧸ P)[X]))
        (Z := Finset.univ) (fun x _ => by rw [mem_roots ne]; simp [fix x])
      rw [Polynomial.natDegree_X_pow_sub_X hp.one_lt, Finset.card_univ, c] at this
      nlinarith [hp.one_lt]
    · exact absurd ((value_eq_zero_iff h2 hp).mp v) hD
  · intro v
    have norm : absNorm P = p := by
      rcases cases h2 hp with ⟨N, -, v'⟩ | ⟨N, -, v'⟩ | ⟨N, -, v'⟩
      · simpa using N.norm P hP
      · rw [v'] at v; norm_num at v
      · rw [v'] at v; norm_num at v
    have F1 : IsArithFrobAt ℤ (1 : Gal(K/ℚ)) P := by
      intro x
      rw [card]
      have : (Ideal.Quotient.mk P x) ^ p = Ideal.Quotient.mk P x := by
        let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
        have c : Fintype.card (𝓞 K ⧸ P) = p := by
          rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← absNorm_apply, norm]
        have := FiniteField.pow_card (Ideal.Quotient.mk P x)
        rwa [c] at this
      rw [← map_pow, eq_comm, Ideal.Quotient.eq] at this
      simpa using this
    have := F.eq_of_isUnramifiedAt F1 (le_nonZeroDivisors_of_noZeroDivisors (by simp))
    ext x
    obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    have e (y : 𝓞 K) : τ (algebraMap (𝓞 K) K y) = algebraMap (𝓞 K) K y := by
      have := congrArg (algebraMap (𝓞 K) K) (DFunLike.congr_fun this y)
      simpa using this
    simp [e]

end Frobenius

/-- `σ_{-1}` is the complex conjugation, in every embedding of the cyclotomic field. -/
lemma conj_σ {m : ℕ} [NeZero m] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {m} ℚ L] (φ : L →+* ℂ) (x : L) :
    φ (σ L (-1 : (ZMod m)ˣ) x) = starRingEnd ℂ (φ x) := by
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ L
  set ζ := IsCyclotomicExtension.zeta m ℚ L
  let f : L →ₐ[ℚ] ℂ := (φ.comp (σ L (-1 : (ZMod m)ˣ) : L →+* L)).toRatAlgHom
  let g : L →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  have : f = g := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [hζ.powerBasis_gen ℚ]
    change φ (σ L (-1 : (ZMod m)ˣ) ζ) = starRingEnd ℂ (φ ζ)
    have hφ : (φ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have n1 : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hφ (NeZero.ne m)
    rw [σ_apply L _ hζ.pow_eq_one, ← Complex.inv_eq_conj n1]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← pow_succ]
    have : m ∣ ((-1 : (ZMod m)ˣ) : ZMod m).val + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; simp
    rw [(hζ.pow_eq_one_iff_dvd _).mpr this, map_one]
  exact DFunLike.congr_fun this x

section Character
variable {K : Type*} [Field K] [NumberField K]

instance : NeZero (discr K).natAbs := ⟨by simpa using discr_ne_zero K⟩

lemma quadratic_isGalois (h2 : finrank ℚ K = 2) : IsGalois ℚ K :=
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  inferInstance

lemma exists_sqrt (h2 : finrank ℚ K = 2) : ∃ x : K, x ^ 2 = discr K :=
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  QuadraticField.exists_sq_eq_discr K

lemma fundamental (h2 : finrank ℚ K = 2) : Int.IsFundamentalDiscr (discr K) :=
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  QuadraticField.isFundamentalDiscr_discr K

lemma not_square (h2 : finrank ℚ K = 2) : ¬ IsSquare (discr K) :=
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  QuadraticField.not_isSquare_discr K

/-- `K` is contained in the cyclotomic field `ℚ(e^{2πi/|D|})`. -/
lemma embed (h2 : finrank ℚ K = 2) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {(discr K).natAbs} ℚ L] : Nonempty (K →ₐ[ℚ] L) := by
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  obtain ⟨e⟩ := QuadraticField.nonempty_algEquiv_quadraticAlgebra_discr K
  obtain ⟨y, -, hy⟩ := TauCeti.Multiquadratic.exists_mem_sq_eq_of_isFundamentalDiscr
    (F := (⊤ : IntermediateField ℚ L)) (NeZero.pos (discr K).natAbs)
    (IsCyclotomicExtension.zeta_spec (discr K).natAbs ℚ L) IntermediateField.mem_top
    (fundamental h2) dvd_rfl
  exact ⟨(QuadraticAlgebra.lift ⟨y, by rw [← sq, hy]; simp [Algebra.smul_def]⟩).comp e.toAlgHom⟩

/-- `K` has only two automorphisms. -/
lemma two_automorphisms (h2 : finrank ℚ K = 2) {s t : Gal(K/ℚ)} (hs : s ≠ 1) (ht : t ≠ 1) :
    s = t ∧ s * t = 1 := by
  have := quadratic_isGalois h2
  have c : Nat.card Gal(K/ℚ) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨u, hu, uniq⟩ := (Nat.card_eq_two_iff' (1 : Gal(K/ℚ))).mp c
  have e : s = t := (uniq s hs).trans (uniq t ht).symm
  refine ⟨e, ?_⟩
  by_contra h
  have := (uniq (s * t) h).trans (uniq s hs).symm
  exact ht (by simpa using this)

/-- An automorphism that fixes a square root of `D` is the identity. -/
lemma eq_one_iff (h2 : finrank ℚ K = 2) {x : K} (hx : x ^ 2 = discr K) (t : Gal(K/ℚ)) :
    t = 1 ↔ t x = x := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  by_contra ht
  have := quadratic_isGalois h2
  have fix : ∀ s : Gal(K/ℚ), s x = x := by
    intro s
    by_cases hs : s = 1
    · simp [hs]
    · rw [(two_automorphisms h2 hs ht).1, h]
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr fix
  apply not_square h2
  have : r ^ 2 = (discr K : ℚ) := by
    apply (algebraMap ℚ K).injective
    rw [map_pow, hr, hx]; simp
  exact Rat.isSquare_intCast_iff.mp ⟨r, by rw [← this, sq]⟩

open scoped Classical in
/-- The homomorphism that is `1` at the identity and `-1` at the other automorphism of `K`. -/
def sign (h2 : finrank ℚ K = 2) : Gal(K/ℚ) →* ℂˣ where
  toFun t := if t = 1 then 1 else -1
  map_one' := by simp
  map_mul' s t := by
    by_cases hs : s = 1
    · simp [hs]
    by_cases ht : t = 1
    · simp [ht]
    simp [hs, ht, (two_automorphisms h2 hs ht).2]

variable (h2 : finrank ℚ K = 2) (L : Type*) [Field L] [NumberField L]
  [IsCyclotomicExtension {(discr K).natAbs} ℚ L] [Algebra K L]

/-- Step 1. The character: `χ(a) = 1` if `σ_a` is the identity on `K`, and `-1` otherwise. -/
def char : DirichletCharacter ℂ (discr K).natAbs :=
  have := quadratic_isGalois h2
  MulChar.ofUnitHom ((sign h2).comp ((AlgEquiv.restrictNormalHom K).comp
    (IsCyclotomicExtension.autEquivPow L
      (cyclotomic.irreducible_rat (NeZero.pos (discr K).natAbs))).symm.toMonoidHom))

open scoped Classical in
lemma char_apply [IsGalois ℚ K] (a : (ZMod (discr K).natAbs)ˣ) :
    char h2 L a = if (σ L a).restrictNormal K = 1 then 1 else -1 := by
  rw [char, MulChar.ofUnitHom_coe]
  change ((if (σ L a).restrictNormal K = 1 then 1 else -1 : ℂˣ) : ℂ) = _
  split_ifs <;> simp

lemma char_prime {p : ℕ} (hp : p.Prime) : char h2 L p = value K p := by
  have := quadratic_isGalois h2
  by_cases hD : (p : ℤ) ∣ discr K
  · rw [(value_eq_zero_iff h2 hp).mpr hD, MulChar.map_nonunit, Int.cast_zero]
    rw [ZMod.isUnit_prime_iff_not_dvd hp, not_not]
    exact Int.natCast_dvd.mp hD
  · have u : IsUnit (p : ZMod (discr K).natAbs) :=
      (ZMod.isUnit_prime_iff_not_dvd hp).mpr (fun h => hD (Int.natCast_dvd.mpr h))
    obtain ⟨P, hP, F⟩ := frobenius (K := K) L hp u.unit (by simp)
    have key := frobenius_eq_one_iff h2 hp hD hP F
    have := char_apply h2 L u.unit
    rw [IsUnit.unit_spec] at this
    simp only [key] at this
    rw [this]
    rcases cases h2 hp with ⟨-, -, v⟩ | ⟨-, -, v⟩ | ⟨-, -, v⟩
    · simp [v]
    · simp [v]
    · exact absurd ((value_eq_zero_iff h2 hp).mp v) hD

/-- `χ(n) = χ_D(n)` for all `n ≥ 1`. -/
lemma char_eq {n : ℕ} (hn : 0 < n) : char h2 L n = chi K n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd hn (lt_irrefl 0)
  | one => simp [chi_one]
  | prime p hp => rw [char_prime h2 L hp, chi_prime K hp]
  | mul a b ha hb =>
    have ⟨a0, b0⟩ := Nat.mul_ne_zero_iff.mp hn.ne'
    rw [chi_mul K a0 b0, Nat.cast_mul, map_mul, ha (Nat.pos_of_ne_zero a0),
      hb (Nat.pos_of_ne_zero b0), Int.cast_mul]

/-- A character is given by its values at the positive integers. -/
lemma char_unique {m : ℕ} [NeZero m] {χ ψ : DirichletCharacter ℂ m}
    (h : ∀ n : ℕ, 0 < n → χ n = ψ n) : χ = ψ := by
  refine MulChar.ext fun a => ?_
  have := h ((a : ZMod m).val + m) (by have := NeZero.pos m; omega)
  simpa using this

/-- Step 1, last part. `σ_{-1}` fixes `K` if and only if `D > 0`. -/
lemma char_neg_one : char h2 L (-1) = if 0 < discr K then 1 else -1 := by
  have := quadratic_isGalois h2
  obtain ⟨x, hx⟩ := exists_sqrt h2
  let φ : L →+* ℂ := Classical.arbitrary _
  have a := char_apply h2 L (-1)
  rw [Units.val_neg, Units.val_one] at a
  have key : (σ L (-1 : (ZMod (discr K).natAbs)ˣ)).restrictNormal K = 1 ↔ 0 < discr K := by
    rw [eq_one_iff h2 hx]
    let y := φ (algebraMap K L x)
    have hy : y ^ 2 = (discr K : ℂ) := by
      simp only [y]; rw [← map_pow, ← map_pow, hx]; simp
    have e : (σ L (-1 : (ZMod (discr K).natAbs)ˣ)).restrictNormal K x = x ↔
        starRingEnd ℂ y = y := by
      rw [← conj_σ (m := (discr K).natAbs) L φ, ← AlgEquiv.restrictNormal_commutes]
      exact ⟨fun h => by rw [h], fun h => (algebraMap K L).injective (φ.injective h)⟩
    rw [e, Complex.conj_eq_iff_real]
    constructor
    · rintro ⟨r, hr⟩
      rw [hr] at hy
      have h : r ^ 2 = (discr K : ℝ) := by exact_mod_cast hy
      have h0 : (0 : ℝ) ≤ discr K := h ▸ sq_nonneg r
      exact lt_of_le_of_ne (by exact_mod_cast h0) (discr_ne_zero K).symm
    · intro hD
      have h0 : (0 : ℝ) ≤ discr K := by exact_mod_cast hD.le
      have : y ^ 2 = ((√(discr K : ℝ) : ℝ) : ℂ) ^ 2 := by
        rw [hy, ← Complex.ofReal_pow, Real.sq_sqrt h0]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
      · exact ⟨_, h⟩
      · exact ⟨-√(discr K : ℝ), by rw [h]; simp⟩
  simp only [key] at a
  exact a

lemma char_ne_one : char h2 L ≠ 1 := by
  have := quadratic_isGalois h2
  intro h
  -- otherwise all `σ_a` fix a square root of `D`, which would be rational
  obtain ⟨x, hx⟩ := exists_sqrt h2
  have L_gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {(discr K).natAbs} ℚ L
  have triv (a : (ZMod (discr K).natAbs)ˣ) : (σ L a).restrictNormal K = 1 := by
    by_contra ha
    have := char_apply h2 L a
    rw [ite_eq_right ha, h, MulChar.one_apply_coe] at this
    norm_num at this
  have fix : ∀ t : Gal(L/ℚ), t (algebraMap K L x) = algebraMap K L x := by
    intro t
    let e := IsCyclotomicExtension.autEquivPow L
      (cyclotomic.irreducible_rat (NeZero.pos (discr K).natAbs))
    have ht : t = σ L (e t) := (e.symm_apply_apply t).symm
    rw [ht, ← AlgEquiv.restrictNormal_commutes, triv]
    simp
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (algebraMap K L x)).mpr fix
  apply not_square h2
  have : r ^ 2 = (discr K : ℚ) := by
    apply (algebraMap ℚ L).injective
    rw [map_pow, hr, ← map_pow, hx]; simp
  exact Rat.isSquare_intCast_iff.mp ⟨r, by rw [← this, sq]⟩

/-- Ramification indices divide in a tower. -/
lemma index_dvd {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] (f : E →ₐ[ℚ] F)
    {p : ℕ} (hp : p.Prime) : ∃ P ∈ Over E p, ∃ Q ∈ Over F p,
      P.ramificationIdx ℤ ∣ Q.ramificationIdx ℤ := by
  let _ : Algebra E F := f.toRingHom.toAlgebra
  have := maximal hp
  obtain ⟨⟨Q, hQ, hQp⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 F)
  refine ⟨Q.under (𝓞 E), ⟨inferInstance, ⟨?_⟩⟩, Q, ⟨hQ, hQp⟩, ?_⟩
  · rw [under_under]; exact hQp.over
  · exact ramificationIdx_below_dvd (R := ℤ) (Q.under (𝓞 E)) Q

/-- The ramification index of `p` in the cyclotomic field of the `pᵏn`-th roots of unity. -/
lemma cyclotomic_index {F : Type*} [Field F] [NumberField F] {c k n p : ℕ}
    [NeZero c] [IsCyclotomicExtension {c} ℚ F] (hp : p.Prime) (hc : c = p ^ k * n) (hn : ¬ p ∣ n)
    {Q : Ideal (𝓞 F)} (hQ : Q ∈ Over F p) : Q.ramificationIdx ℤ = (p ^ k).totient := by
  have : Fact p.Prime := ⟨hp⟩
  have := hQ.1
  have := hQ.2
  rcases k with _ | k
  · obtain rfl : c = n := by simpa using hc
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p F Q hn]; simp
  · rw [IsCyclotomicExtension.Rat.ramificationIdx_eq c F Q hc hn, Nat.totient_prime_pow_succ hp]

open IntermediateField in
/-- Step 2, the field theory. If `c = m / ℓ` is admissible, then `K` is contained in the field
of the `c`-th roots of unity. -/
lemma contained {c l : ℕ} (hc : (discr K).natAbs = c * l) (adm : Admissible (char h2 L) c)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (discr K).natAbs) (x : K) : algebraMap K L x ∈ ℚ⟮ζ ^ l⟯ := by
  have := quadratic_isGalois h2
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {(discr K).natAbs} ℚ L
  have m0 := NeZero.pos (discr K).natAbs
  have l0 : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp [hc] at m0)
  rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮ζ ^ l⟯, mem_fixedField_iff]
  intro t ht
  let e := IsCyclotomicExtension.autEquivPow L
    (cyclotomic.irreducible_rat (NeZero.pos (discr K).natAbs))
  let a := e t
  have hta : t = σ L a := (e.symm_apply_apply t).symm
  have h1 : t (ζ ^ l) = ζ ^ l := (mem_fixingSubgroup_iff _ t).mp ht _ (mem_adjoin_simple_self ℚ _)
  -- so `a ≡ 1` modulo `c`
  have h3 : ζ ^ ((a : ZMod (discr K).natAbs).val * l) = ζ ^ l := by
    rwa [hta, map_pow, σ_apply L a hζ.pow_eq_one, ← pow_mul] at h1
  have h4 : ((a : ZMod (discr K).natAbs).val : ℤ) ≡ 1 [ZMOD c] := by
    have z : ζ ^ ((((a : ZMod (discr K).natAbs).val : ℤ) - 1) * l) = 1 := by
      rw [sub_mul, zpow_sub₀ (hζ.ne_zero m0.ne'), one_mul]
      have : ζ ^ (((a : ZMod (discr K).natAbs).val : ℤ) * l) = ζ ^ (l : ℤ) := by
        exact_mod_cast h3
      rw [this, div_self (zpow_ne_zero _ (hζ.ne_zero m0.ne'))]
    obtain ⟨k, hk⟩ := (hζ.zpow_eq_one_iff_dvd _).mp z
    have hl : (l : ℤ) ≠ 0 := by exact_mod_cast l0.ne'
    refine (Int.modEq_iff_dvd.mpr ⟨k, mul_right_cancel₀ hl ?_⟩).symm
    rw [hk, hc]; push_cast; ring
  have h5 := adm.2 _ ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp (by simp)).symm h4
  have h6 := char_apply h2 L a
  have h7 : (((a : ZMod (discr K).natAbs).val : ℤ) : ZMod (discr K).natAbs) = a := by simp
  rw [h7] at h5
  rw [h5] at h6
  have triv : (σ L a).restrictNormal K = 1 := by
    by_contra h
    rw [ite_eq_right h] at h6
    norm_num at h6
  rw [hta, ← AlgEquiv.restrictNormal_commutes, triv]
  simp

open IntermediateField in
/-- Step 2. The character is primitive. -/
lemma char_primitive : Primitive (char h2 L) := by
  intro c₀ lt adm₀
  have m0 := NeZero.pos (discr K).natAbs
  -- enlarge `c₀` to `c = m / ℓ`
  obtain ⟨t, ht⟩ := adm₀.1
  have t1 : t ≠ 1 := by rintro rfl; omega
  obtain ⟨l, hl, u, rfl⟩ := Nat.exists_prime_and_dvd t1
  let c := c₀ * u
  have hc : (discr K).natAbs = c * l := by rw [ht]; simp only [c]; ring
  have adm : Admissible (char h2 L) c := ⟨⟨l, hc⟩, fun n hn h1 => adm₀.2 n hn
    (h1.of_dvd (by simp only [c]; push_cast; exact dvd_mul_right _ _))⟩
  have c0 : c ≠ 0 := by intro h; rw [h] at hc; omega
  have : NeZero c := ⟨c0⟩
  have hζ := IsCyclotomicExtension.zeta_spec (discr K).natAbs ℚ L
  set ζ := IsCyclotomicExtension.zeta (discr K).natAbs ℚ L
  have hζc : IsPrimitiveRoot (ζ ^ l) c := hζ.pow m0 (by rw [hc, mul_comm])
  let F := ℚ⟮ζ ^ l⟯
  have cycF : IsCyclotomicExtension {c} ℚ F := hζc.intermediateField_adjoin_isCyclotomicExtension ℚ
  let f : K →ₐ[ℚ] F := (IsScalarTower.toAlgHom ℚ K L).codRestrict F.toSubalgebra
    (contained h2 L hc adm hζ)
  -- `ℓ` is ramified in `K`, so also in `F`
  obtain ⟨k, n, hn, hcn⟩ := Nat.exists_eq_pow_mul_and_not_dvd c0 l hl.ne_one
  have lD : (l : ℤ) ∣ discr K := Int.natCast_dvd.mpr ⟨c, by rw [hc, mul_comm]⟩
  have two_dvd : 2 ∣ (l ^ k).totient := by
    obtain ⟨P, hP, Q, hQ, d⟩ := index_dvd f hl
    rw [cyclotomic_index hl hcn hn hQ] at d
    rcases cases h2 hl with ⟨-, -, v⟩ | ⟨-, -, v⟩ | ⟨N, -, -⟩
    · rw [(value_eq_zero_iff h2 hl).mpr lD] at v; norm_num at v
    · rw [(value_eq_zero_iff h2 hl).mpr lD] at v; norm_num at v
    · rwa [N.ram P hP] at d
  have k0 : k ≠ 0 := by rintro rfl; norm_num at two_dvd
  have lc : l ∣ c := hcn ▸ dvd_mul_of_dvd_left (dvd_pow_self l k0) n
  obtain ⟨c14, four, odd⟩ := fundamental h2
  -- so `ℓ²` divides `m`, and `ℓ = 2`
  have l2 : l = 2 := by
    by_contra h
    refine odd l hl (hl.odd_of_ne_two h) (Int.natCast_dvd.mpr ?_ : ((l ^ 2 : ℕ) : ℤ) ∣ _) |>.elim
    rw [hc, sq]; exact Nat.mul_dvd_mul_right lc l
  subst l2
  have k1 : k ≠ 1 := by rintro rfl; norm_num at two_dvd
  have four_c : 4 ∣ c := by
    rw [hcn]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ k by omega)) n
  -- `D = 8b` with an odd number `b`, and `c = 4|b|`
  obtain ⟨b, hb⟩ : (8 : ℤ) ∣ discr K := by
    apply Int.natCast_dvd.mpr
    obtain ⟨r, hr⟩ := four_c
    exact ⟨r, by rw [hc, hr]; ring⟩
  have b_odd : b % 2 = 1 := by
    have := (four (2 * b) (by rw [hb]; ring)).1
    omega
  have cb : c = 4 * b.natAbs := by
    have : (discr K).natAbs = 8 * b.natAbs := by rw [hb, Int.natAbs_mul]; rfl
    omega
  have b0 : b ≠ 0 := by rintro rfl; norm_num at b_odd
  have b0' : (b : L) ≠ 0 := by exact_mod_cast b0
  have zF : ζ ^ 2 ∈ F := mem_adjoin_simple_self ℚ _
  -- `F` contains `i`
  let j := (ζ ^ 2) ^ b.natAbs
  have hj : IsPrimitiveRoot j 4 := hζc.pow (NeZero.pos c) (by rw [cb, mul_comm])
  have jF : j ∈ F := pow_mem zF _
  have j2 : j ^ 2 = -1 := (hj.pow (by norm_num) (show 4 = 2 * 2 by norm_num)).eq_neg_one_of_two_right
  -- `F` contains `√D` and `√b`, and so `√2`
  obtain ⟨x, hx⟩ := exists_sqrt h2
  let y := algebraMap K L x
  have yF : y ∈ F := contained h2 L hc adm hζ x
  have y2 : y ^ 2 = 8 * b := by
    simp only [y]; rw [← map_pow, hx, hb, map_intCast]; push_cast; ring
  have oddb (p : ℕ) (hp : p.Prime) (ho : Odd p) : ¬ (p : ℤ) ^ 2 ∣ b := fun h =>
    odd p hp ho (hb ▸ dvd_mul_of_dvd_right h 8)
  have rt : ∃ r ∈ F, r ^ 2 = 2 := by
    rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with h | h
    · have fd : Int.IsFundamentalDiscr b := ⟨.inr h, fun x hx => by omega, oddb⟩
      obtain ⟨w, wF, w2⟩ := TauCeti.Multiquadratic.exists_mem_sq_eq_of_isFundamentalDiscr
        (F := F) (NeZero.pos c) hζc zF fd (by rw [cb]; exact dvd_mul_left _ _)
      refine ⟨y / (2 * w), div_mem yF (mul_mem (ofNat_mem F 2) wF), ?_⟩
      rw [div_pow, mul_pow, w2, y2]; field_simp; norm_num
    · have fd : Int.IsFundamentalDiscr (4 * b) := by
        refine ⟨.inl (by omega), fun x hx => by omega, fun p hp ho hd => ?_⟩
        have cop : IsCoprime ((p : ℤ) ^ 2) 4 := by
          have : Nat.Coprime (p ^ 2) (2 ^ 2) := (ho.coprime_two_right).pow 2 2
          exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
        exact oddb p hp ho (cop.dvd_of_dvd_mul_left hd)
      obtain ⟨w, wF, w2⟩ := TauCeti.Multiquadratic.exists_mem_sq_eq_of_isFundamentalDiscr
        (F := F) (NeZero.pos c) hζc zF fd (by rw [cb, Int.natAbs_mul]; rfl)
      refine ⟨y / w, div_mem yF wF, ?_⟩
      rw [div_pow, w2, y2]; push_cast; field_simp; norm_num
  obtain ⟨r, rF, r2⟩ := rt
  have r0 : r ≠ 0 := by rintro rfl; norm_num at r2
  -- `F` contains the eighth root of unity `(1 + i) / √2`
  let η := (1 + j) / r
  have ηF : η ∈ F := div_mem (add_mem (one_mem F) jF) rF
  have η2 : η ^ 2 = j := by
    simp only [η]
    rw [div_pow, r2, div_eq_iff two_ne_zero]
    linear_combination j2
  have η4 : η ^ 4 = -1 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, η2, j2]
  have hη : IsPrimitiveRoot η 8 := by
    have := orderOf_eq_prime_pow (x := η) (p := 2) (n := 2)
      (by norm_num [η4]) (by rw [show 2 ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, η4]; norm_num)
    exact (show orderOf η = 8 from this) ▸ IsPrimitiveRoot.orderOf η
  let E := ℚ⟮η⟯
  have cycE : IsCyclotomicExtension {8} ℚ E := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  have EF : E ≤ F := adjoin_simple_le_iff.mpr ηF
  -- the ramification index of `2` is `4` in `ℚ(e^{2πi/8})` and `2` in `F`
  obtain ⟨P, hP, Q, hQ, d⟩ := index_dvd (inclusion EF) Nat.prime_two
  rw [cyclotomic_index (c := 8) (k := 3) (n := 1) Nat.prime_two (by norm_num) (by norm_num) hP,
    cyclotomic_index (c := c) (k := 2) (n := b.natAbs) Nat.prime_two (by omega) (by omega) hQ] at d
  have e1 : (2 ^ 3).totient = 4 := by decide
  have e2 : (2 ^ 2).totient = 2 := by decide
  rw [e1, e2] at d
  omega

end Character
end
end Arche.Lessons.DedekindZeta.QuadraticCharacter
