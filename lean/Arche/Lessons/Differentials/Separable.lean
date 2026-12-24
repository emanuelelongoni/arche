import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

namespace Arche.Lessons.Differentials.Separable
open Polynomial IntermediateField
open scoped KaehlerDifferential

/-! ### Step 1: separable elements -/

/-- A derivation is `0` on a separable element. -/
lemma derivation_zero {K L M : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup M]
    [Module L M] [Module K M] [IsScalarTower K L M] (D : Derivation K L M) {b : L}
    (hb : IsSeparable K b) : D b = 0 := by
  have h0 : aeval b (derivative (minpoly K b)) • D b = 0 := by
    rw [← Derivation.map_aeval, minpoly.aeval, map_zero]
  exact (smul_eq_zero.mp h0).resolve_left (hb.aeval_derivative_ne_zero (minpoly.aeval K b))

/-- Step 1. -/
theorem step1 {K L : Type*} [Field K] [Field L] [Algebra K L] (h : ∀ b : L, IsSeparable K b) :
    Subsingleton (Ω[L⁄K]) := by
  rw [← Submodule.subsingleton_iff L, ← subsingleton_iff_bot_eq_top,
    ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨b, rfl⟩
  exact derivation_zero _ (h b)

/-! ### Derivations on a quotient -/

/-- A linear map on `P` that obeys the product rule through `π` and is `0` on the kernel of `π`
is defined on the image of `π`. -/
lemma descend {K P L M : Type*} [CommRing K] [CommRing P] [CommRing L] [Algebra K P] [Algebra K L]
    [AddCommGroup M] [Module K M] [Module L M]
    (π : P →ₐ[K] L) (hπ : Function.Surjective π) (T : P →ₗ[K] M)
    (hT : ∀ p q, T (p * q) = π p • T q + π q • T p) (h0 : ∀ p, π p = 0 → T p = 0) :
    ∃ D : Derivation K L M, ∀ p, D (π p) = T p := by
  let s := Function.surjInv hπ
  have hs (z : L) : π (s z) = z := Function.surjInv_eq hπ z
  have key (p q : P) (h : π p = π q) : T p = T q := by
    rw [← sub_eq_zero, ← map_sub]
    exact h0 _ (by rw [map_sub, h, sub_self])
  let D : L →ₗ[K] M :=
    { toFun := fun z => T (s z)
      map_add' := fun x y => by rw [← map_add]; exact key _ _ (by simp [hs])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]; exact key _ _ (by simp [hs]) }
  refine ⟨Derivation.mk' D fun x y => ?_, fun p => key _ _ (hs _)⟩
  change T (s (x * y)) = x • T (s y) + y • T (s x)
  rw [key (s (x * y)) (s x * s y) (by simp [hs]), hT, hs, hs]

/-! ### Step 2: extension of a derivation -/

section Step2
variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L]

/-- `q ↦ q^D(b)`: the derivation is applied to the coefficients. -/
noncomputable def coeffs (D : Derivation K E L) (b : L) : E[X] →ₗ[K] L :=
  Polynomial.lsum fun i => (LinearMap.mulRight K (b ^ i)).comp (D : E →ₗ[K] L)

omit [IsScalarTower K E L] in
lemma coeffs_monomial (D : Derivation K E L) (b : L) (i : ℕ) (a : E) :
    coeffs D b (monomial i a) = D a * b ^ i := by
  simp [coeffs, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

omit [IsScalarTower K E L] in
lemma coeffs_mul (D : Derivation K E L) (b : L) (p q : E[X]) :
    coeffs D b (p * q) = aeval b p * coeffs D b q + aeval b q * coeffs D b p := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, hp, hp', map_add, map_add]; ring
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, hq, hq', map_add, map_add]; ring
    | monomial j c =>
      rw [monomial_mul_monomial, coeffs_monomial, coeffs_monomial, coeffs_monomial,
        aeval_monomial, aeval_monomial, D.leibniz, Algebra.smul_def, Algebra.smul_def]
      ring

/-- Step 2. -/
theorem step2 [FiniteDimensional E L] (hs : ∀ b : L, IsSeparable E b) (D : Derivation K E L) :
    ∃ D' : Derivation K L L, ∀ e : E, D' (algebraMap E L e) = D e := by
  have : Algebra.IsSeparable E L := ⟨hs⟩
  obtain ⟨b, hb⟩ := Field.exists_primitive_element E L
  let h := minpoly E b
  have hd : aeval b (derivative h) ≠ 0 :=
    (hs b).aeval_derivative_ne_zero (minpoly.aeval E b)
  let w : L := -coeffs D b h / aeval b (derivative h)
  let T : E[X] →ₗ[K] L := coeffs D b +
    (LinearMap.mulRight K w).comp
      (((aeval b : E[X] →ₐ[E] L).toLinearMap.comp derivative).restrictScalars K)
  have hTa (q : E[X]) : T q = coeffs D b q + aeval b (derivative q) * w := rfl
  have hT (p q : E[X]) : T (p * q) = aeval b p * T q + aeval b q * T p := by
    rw [hTa, hTa, hTa, coeffs_mul, derivative_mul, map_add, map_mul, map_mul]; ring
  have hTh : T h = 0 := by
    rw [hTa]; simp only [w]; field_simp; ring
  have sur : Function.Surjective (aeval b : E[X] →ₐ[E] L) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval,
      ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic b), hb,
      top_toSubalgebra]
  obtain ⟨D', hD'⟩ := descend ((aeval b : E[X] →ₐ[E] L).restrictScalars K) sur T hT (by
    intro q hq
    obtain ⟨r, rfl⟩ := minpoly.dvd E b hq
    rw [hT, hTh, minpoly.aeval]; ring)
  refine ⟨D', fun e => ?_⟩
  have := hD' (C e)
  rw [hTa, ← monomial_zero_left, coeffs_monomial] at this
  simpa using this

end Step2

/-! ### Step 3: an inseparable extension -/

/-- If `a ∉ M` and `c = a ^ p ∈ M` in characteristic `p`, then `x ^ p - c` is the minimal
polynomial of `a`: a monic factor of `(x - a) ^ p` is `(x - a) ^ i`, and its coefficient
`- i a` would lie in `M`. -/
lemma minpoly_pthRoot {M L : Type*} [Field M] [Field L] [Algebra M L] (p : ℕ) [Fact p.Prime]
    [CharP L p] {a : L} {c : M} (ha : ∀ m : M, algebraMap M L m ≠ a)
    (hc : algebraMap M L c = a ^ p) : minpoly M a = X ^ p - C c := by
  have hp : p.Prime := Fact.out
  have split : (X ^ p - C c : M[X]).map (algebraMap M L) = (X - C a) ^ p := by
    rw [sub_pow_char, ← C_pow, ← hc]; simp
  have mon : (X ^ p - C c : M[X]).Monic := monic_X_pow_sub_C c hp.ne_zero
  have root : aeval a (X ^ p - C c : M[X]) = 0 := by simp [hc]
  have int : IsIntegral M a := ⟨_, mon, root⟩
  have dv := (map_dvd_map' (algebraMap M L)).mpr (minpoly.dvd M a root)
  rw [split] at dv
  obtain ⟨i, hi, has⟩ := (dvd_prime_pow (prime_X_sub_C a) p).mp dv
  have eq : (minpoly M a).map (algebraMap M L) = (X - C a) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic int).map _) ((monic_X_sub_C a).pow i) has
  have hdeg : (minpoly M a).natDegree = i := by
    have := congrArg natDegree eq
    rwa [natDegree_map, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hi0 : 0 < i := hdeg ▸ minpoly.natDegree_pos int
  have hip : i = p := by
    by_contra hne
    have hlt : i < p := lt_of_le_of_ne hi hne
    have hnc := congrArg nextCoeff eq
    rw [nextCoeff_map (algebraMap M L).injective, (monic_X_sub_C a).nextCoeff_pow,
      nextCoeff_X_sub_C, nsmul_eq_mul] at hnc
    have hi1 : (i : L) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff L p]
      exact Nat.not_dvd_of_pos_of_lt hi0 hlt
    refine ha (-(minpoly M a).nextCoeff / i) ?_
    rw [map_div₀, map_neg, hnc, map_natCast]
    field_simp
  exact map_injective _ (algebraMap M L).injective (by rw [eq, hip, split])

/-- The elements that are separable over `E` form a field: a splitting field of the product `g`
of the different minimal polynomials of `u` and `v` is a Galois extension. -/
lemma separable_adjoin {E L : Type*} [Field E] [Field L] [Algebra E L] {u v : L}
    (hu : IsSeparable E u) (hv : IsSeparable E v) :
    ∀ z ∈ adjoin E ({u, v} : Set L), IsSeparable E z := by
  classical
  obtain ⟨g, hg, gu, gv⟩ : ∃ g : E[X], g.Separable ∧ aeval u g = 0 ∧ aeval v g = 0 := by
    by_cases h : minpoly E u = minpoly E v
    · exact ⟨_, hu, minpoly.aeval E u, h ▸ minpoly.aeval E v⟩
    · refine ⟨minpoly E u * minpoly E v, hu.mul hv ?_, by simp, by simp⟩
      refine ((minpoly.irreducible hu.isIntegral).coprime_iff_not_dvd).mpr fun hd => h ?_
      exact eq_of_monic_of_associated (minpoly.monic hu.isIntegral) (minpoly.monic hv.isIntegral)
        ((minpoly.irreducible hu.isIntegral).associated_of_dvd (minpoly.irreducible hv.isIntegral) hd)
  let F := adjoin E ({u, v} : Set L)
  let N := (g.map (algebraMap E F)).SplittingField
  have hsp : ((g.map (algebraMap E F)).map (algebraMap F N)).Splits :=
    SplittingField.splits _
  have hsp' : (g.map (algebraMap E N)).Splits := by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq E F N] at hsp
  -- the splitting field over `E` inside `N`
  let G : IntermediateField E N := adjoin E (g.rootSet N)
  have : IsSplittingField E G g := adjoin_rootSet_isSplittingField hsp'
  have : IsGalois E G := IsGalois.of_separable_splitting_field hg
  intro z hz
  have g0 : g ≠ 0 := hg.ne_zero
  have mem : (algebraMap F N ⟨z, hz⟩) ∈ G := by
    have hle : F ≤ (G.comap (IsScalarTower.toAlgHom E F N)).map F.val := by
      refine adjoin_le_iff.mpr ?_
      have aux (y : L) (hy : y ∈ F) (gy : aeval y g = 0) :
          y ∈ (G.comap (IsScalarTower.toAlgHom E F N)).map F.val := by
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        refine subset_adjoin E _ ((mem_rootSet_of_ne g0).mpr ?_)
        have h1 : aeval (⟨y, hy⟩ : F) g = 0 := (algebraMap F L).injective (by
          rw [← aeval_algebraMap_apply, map_zero]; exact gy)
        have := aeval_algebraMap_apply N (⟨y, hy⟩ : F) g
        rw [h1, map_zero] at this
        exact this
      rintro y (rfl | rfl)
      · exact aux _ (subset_adjoin E _ (by simp)) gu
      · exact aux _ (subset_adjoin E _ (by simp)) gv
    obtain ⟨y, hy, hyz⟩ := hle hz
    have : y = ⟨z, hz⟩ := Subtype.ext hyz
    exact this ▸ hy
  have hsz : IsSeparable E (⟨_, mem⟩ : G) := Algebra.IsSeparable.isSeparable E _
  have h2 : minpoly E (⟨_, mem⟩ : G) = minpoly E z := by
    rw [← minpoly.algebraMap_eq (algebraMap G N).injective (⟨_, mem⟩ : G)]
    change minpoly E (algebraMap F N ⟨z, hz⟩) = _
    rw [minpoly.algebraMap_eq (algebraMap F N).injective,
      ← minpoly.algebraMap_eq (algebraMap F L).injective]
    rfl
  exact (h2 ▸ hsz : (minpoly E z).Separable)

/-- The field `S` of the separable elements. -/
def sepField (E L : Type*) [Field E] [Field L] [Algebra E L] : IntermediateField E L where
  carrier := {z | IsSeparable E z}
  mul_mem' {a b} ha hb := separable_adjoin ha hb _
    (mul_mem (subset_adjoin E _ (by simp)) (subset_adjoin E _ (by simp)))
  add_mem' {a b} ha hb := separable_adjoin ha hb _
    (add_mem (subset_adjoin E _ (by simp)) (subset_adjoin E _ (by simp)))
  algebraMap_mem' r := isSeparable_algebraMap r
  inv_mem' a ha := separable_adjoin ha ha _ (inv_mem (subset_adjoin E _ (by simp)))

/-- Step 3. -/
theorem step3 {E L : Type*} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hs : ¬ ∀ b : L, IsSeparable E b) : ∃ D : Derivation E L L, D ≠ 0 := by
  push Not at hs
  obtain ⟨z, hz⟩ := hs
  -- the characteristic is a prime `p`
  obtain ⟨p, hchar⟩ := CharP.exists E
  have irr (b : L) : Irreducible (minpoly E b) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral b)
  have hp : p.Prime := by
    refine (CharP.char_is_prime_or_zero E p).resolve_right fun h0 => hz ?_
    subst h0
    have : CharZero E := CharP.charP_to_charZero E
    refine (separable_iff_derivative_ne_zero (irr z)).mpr fun hd => ?_
    exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)).ne'
      (derivative_eq_zero.mp hd)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap E L).injective p
  -- a largest proper field `M` that contains `S`
  have hS : sepField E L ≠ ⊤ := fun h => hz (by
    have : z ∈ sepField E L := h ▸ mem_top
    exact this)
  have : WellFoundedGT (IntermediateField E L) := by
    have mono : StrictMono (fun F : IntermediateField E L => F.toSubalgebra.toSubmodule) :=
      fun _ _ h => h
    exact mono.wellFoundedGT
  obtain ⟨M, hM, hSM⟩ := (eq_top_or_exists_le_coatom (sepField E L)).resolve_left hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ M := by
    by_contra! h
    exact hM.1 (eq_top_iff.mpr fun x _ => h x)
  -- a power of `b` is separable
  have hpow : ∃ k, b ^ p ^ k ∈ M := by
    obtain ⟨k, g, hg, hgb⟩ := exists_separable_of_irreducible p (irr b) hp.ne_zero
    refine ⟨k, hSM ?_⟩
    have : aeval (b ^ p ^ k) g = 0 := by
      rw [← expand_aeval, hgb, minpoly.aeval]
    exact hg.of_dvd (minpoly.dvd E _ this)
  classical
  have hk0 : Nat.find hpow ≠ 0 := fun h => hb (by simpa [h] using Nat.find_spec hpow)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  let a := b ^ p ^ j
  have ha : a ∉ M := Nat.find_min hpow (by omega)
  have hac : a ^ p ∈ M := by
    have := Nat.find_spec hpow
    rwa [hj, pow_succ, pow_mul] at this
  let c : M := ⟨a ^ p, hac⟩
  have hmin : minpoly M a = X ^ p - C c :=
    minpoly_pthRoot p (fun m hm => ha (hm ▸ m.2)) rfl
  -- `L = M(a)`
  have gen : (adjoin M ({a} : Set L)) = ⊤ := by
    have h1 : M < (adjoin M ({a} : Set L)).restrictScalars E := by
      refine lt_of_le_of_ne (fun x hx => (adjoin M {a}).algebraMap_mem ⟨x, hx⟩) fun h => ha ?_
      rw [h]
      exact mem_adjoin_simple_self M a
    have h2 := hM.2 _ h1
    exact restrictScalars_eq_top_iff.mp h2
  have sur : Function.Surjective (aeval a : M[X] →ₐ[M] L) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval,
      ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen,
      top_toSubalgebra]
  let T : M[X] →ₗ[M] L := (aeval a : M[X] →ₐ[M] L).toLinearMap.comp derivative
  have hTa (q : M[X]) : T q = aeval a (derivative q) := rfl
  obtain ⟨D, hD⟩ := descend (aeval a : M[X] →ₐ[M] L) sur T
    (fun p q => by rw [hTa, hTa, hTa, derivative_mul, map_add, map_mul, map_mul]; ring) (by
      intro q hq
      obtain ⟨r, rfl⟩ := minpoly.dvd M a hq
      have : CharP M p := charP_of_injective_algebraMap (algebraMap E M).injective p
      have hd : derivative (minpoly M a) = 0 := by
        rw [hmin, derivative_sub, derivative_X_pow, CharP.cast_eq_zero]; simp
      rw [hTa, derivative_mul, hd, map_add, map_mul, map_mul, minpoly.aeval]; simp)
  refine ⟨D.restrictScalars E, fun h => ?_⟩
  have h1 : D a = 1 := by simpa [hTa] using hD X
  have h2 : D a = 0 := congrArg (fun F : Derivation E L L => F a) h
  exact one_ne_zero (h1.symm.trans h2)

/-! ### Step 4: the general case -/

/-- A derivation passes to fractions, by the homomorphism `b ↦ b + ε D(b)` to the dual numbers. -/
lemma fractions {K P F : Type*} [Field K] [CommRing P] [IsDomain P] [Field F] [Algebra K P]
    [Algebra K F] [Algebra P F] [IsScalarTower K P F] [IsFractionRing P F]
    (d : Derivation K P P) :
    ∃ D : Derivation K F F, ∀ x : P, D (algebraMap P F x) = algebraMap P F (d x) := by
  let φ : P →+* DualNumber F :=
    { toFun := fun x => TrivSqZeroExt.inl (algebraMap P F x) + TrivSqZeroExt.inr (algebraMap P F (d x))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp [Algebra.smul_def]
      map_mul' := fun x y => by ext <;> simp [Algebra.smul_def, mul_comm] }
  have hu (y : nonZeroDivisors P) : IsUnit (φ y) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [φ]
  let ψ : F →+* DualNumber F := IsLocalization.lift hu
  have hψ (x : P) : ψ (algebraMap P F x) = φ x := IsLocalization.lift_eq hu x
  have hf (z : F) : (ψ z).fst = z := by
    have : ((TrivSqZeroExt.fstHom F F F).toRingHom.comp ψ) = RingHom.id F := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors P) (RingHom.ext fun x => ?_)
      simp [hψ, φ]
    exact congrArg (fun f : F →+* F => f z) this
  have hK (k : K) : (ψ (algebraMap K F k)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply K P F, hψ]; simp [φ]
  let D : F →ₗ[K] F :=
    { toFun := fun z => (ψ z).snd
      map_add' := fun x y => by simp
      map_smul' := fun k x => by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hK, hf]; simp [Algebra.smul_def] }
  refine ⟨Derivation.mk' D fun x y => ?_, fun x => ?_⟩
  · change (ψ (x * y)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf]; simp [D, mul_comm]
  · change (ψ _).snd = _
    rw [hψ]; simp [φ, Algebra.smul_def]

/-- Step 4. -/
theorem step4 {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfg : ∃ s : Finset L, adjoin K (s : Set L) = ⊤) (h : Subsingleton (Ω[L⁄K])) :
    FiniteDimensional K L ∧ ∀ b : L, IsSeparable K b := by
  obtain ⟨s, hs⟩ := hfg
  have dz (D : Derivation K L L) : D = 0 := by
    ext x
    rw [← D.liftKaehlerDifferential_comp_D x, Subsingleton.elim (KaehlerDifferential.D K L x) 0]
    simp
  have : Algebra.IsAlgebraic (Algebra.adjoin K (s : Set L)) L := by
    rw [← isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (s : Set L)
  let E := adjoin K (Set.range ((↑) : t → L))
  have : Algebra.IsAlgebraic E L := ht.isAlgebraic_field
  have fin : FiniteDimensional E L := by
    have top : adjoin E (s : Set L) = ⊤ := by
      rw [← restrictScalars_eq_top_iff (K := K), eq_top_iff, ← hs, adjoin_le_iff]
      exact subset_adjoin E _
    have := finiteDimensional_adjoin (K := E) (S := (s : Set L))
      fun x _ => Algebra.IsIntegral.isIntegral x
    rw [top] at this
    exact Module.Finite.equiv (topEquiv (F := E) (E := L)).toLinearEquiv
  have sep : ∀ b : L, IsSeparable E b := by
    by_contra hn
    obtain ⟨D, hD⟩ := step3 hn
    refine hD (Derivation.ext fun x => ?_)
    exact congrArg (fun F : Derivation K L L => F x) (dz (D.restrictScalars K))
  -- a variable would give a derivation that is not `0`
  have emp : IsEmpty t := by
    refine ⟨fun i => ?_⟩
    classical
    let P := MvPolynomial t K
    obtain ⟨D₀, hD₀⟩ := fractions (F := FractionRing P) (MvPolynomial.pderiv (R := K) i)
    let e := ht.1.aevalEquivField
    let D₁ : Derivation K E L := Derivation.mk'
      ((E.val.toLinearMap.comp e.toLinearMap).comp ((D₀ : _ →ₗ[K] _).comp e.symm.toLinearMap))
      (fun x y => by simp [Algebra.smul_def, IntermediateField.algebraMap_apply])
    obtain ⟨D, hD⟩ := step2 sep D₁
    have h1 : D₁ (e (algebraMap P _ (MvPolynomial.X i))) = 1 := by
      change ((e (D₀ (e.symm (e _))) : E) : L) = 1
      rw [e.symm_apply_apply, hD₀]
      simp
    rw [← hD, dz D] at h1
    exact zero_ne_one h1
  have bot : E = ⊥ := by
    simp only [E, Set.range_eq_empty, adjoin_empty]
  have tr : IsScalarTower K E L := inferInstance
  have surE (e : E) : ∃ k : K, algebraMap K E k = e := by
    have : (e : L) ∈ (⊥ : IntermediateField K L) := bot ▸ e.2
    obtain ⟨k, hk⟩ := mem_bot.mp this
    exact ⟨k, Subtype.ext hk⟩
  constructor
  · have : Module.Finite K E :=
      Module.Finite.of_surjective (Algebra.linearMap K E) surE
    exact Module.Finite.trans E L
  · intro b
    obtain ⟨q, hq⟩ : ∃ q : K[X], q.map (algebraMap K E) = minpoly E b :=
      Polynomial.map_surjective _ surE _
    have hsq : q.Separable := by
      rw [← separable_map (algebraMap K E), hq]; exact sep b
    refine hsq.of_dvd (minpoly.dvd K b ?_)
    rw [← aeval_map_algebraMap E, hq, minpoly.aeval]

/-- ring.differentials.separable.proof -/
theorem certificate (K L : Type*) [Field K] [Field L] [Algebra K L]
    (hfg : ∃ s : Finset L, adjoin K (s : Set L) = ⊤) :
    Subsingleton (Ω[L⁄K]) ↔ FiniteDimensional K L ∧ ∀ b : L, IsSeparable K b :=
  ⟨step4 hfg, fun h => step1 h.2⟩

end Arche.Lessons.Differentials.Separable
