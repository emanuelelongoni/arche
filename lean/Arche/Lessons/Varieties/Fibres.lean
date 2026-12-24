import Arche.Lessons.Varieties.Shared
import Arche.Lessons.CommutativeRings.Normalisation
import Arche.Lessons.CommutativeRings.Dimension

/-! The dimension of most fibres of a polynomial map. -/

namespace Arche.Lessons.Varieties.Fibres

open MvPolynomial Arche.Lessons.Varieties.Shared

universe u

section Algebra

/-- The dimension of a finitely generated domain is its transcendence degree
(ring.dimension.transcendence, cited): normalise and count. -/
theorem dim_eq_trdeg (K A : Type u) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] : ∃ d : ℕ, ringKrullDim A = d ∧ Algebra.trdeg K A = d := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType K A›
  have gen : Algebra.adjoin K (Set.range fun i => f (X i)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have : aeval (fun i => f (X i)) = f := by ext i; simp
    rw [this]; exact (AlgHom.range_eq_top f).2 hf
  obtain ⟨d, y, -, -, hy, hi⟩ := CommutativeRings.Normalisation.normalise _ gen
  refine ⟨d, ?_, ?_⟩
  · have := CommutativeRings.Dimension.integralDim
      (A := Algebra.adjoin K (Set.range y)) (B := A) Subtype.val_injective
    rw [this, ← ringKrullDim_eq_of_ringEquiv hy.aevalEquiv.toRingEquiv]
    exact CommutativeRings.Dimension.polynomialDim K d
  · have tb := hy.isTranscendenceBasis_iff_isAlgebraic.2 inferInstance
    have := tb.lift_cardinalMk_eq_trdeg
    simpa using this.symm

variable {K A B : Type u} [Field K] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

/-- `t ↦ (a₁ t₁, …)` preserves independence. -/
theorem scale {F E : Type u} [Field F] [Field E] [Algebra F E] {e : ℕ} {y : Fin e → E}
    (hy : AlgebraicIndependent F y) {a : Fin e → F} (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent F fun i => a i • y i := by
  let φ : MvPolynomial (Fin e) F →ₐ[F] MvPolynomial (Fin e) F := aeval fun i => a i • X i
  let ψ : MvPolynomial (Fin e) F →ₐ[F] MvPolynomial (Fin e) F := aeval fun i => (a i)⁻¹ • X i
  have inv : ψ.comp φ = AlgHom.id F _ := by
    ext1 i; simp [φ, ψ, smul_smul, ha i]
  have hφ : Function.Injective φ := fun p q h => by
    have := congrArg ψ h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, inv] at this
  have : aeval (fun i => a i • y i) = (aeval y).comp φ := by ext1 i; simp [φ]
  rw [AlgebraicIndependent, this, AlgHom.coe_comp]
  exact Function.Injective.comp hy hφ

/-- The equations over the polynomials with coefficients in the field of fractions have a common
denominator. -/
theorem clear {F E : Type u} [Field F] [Field E] [Algebra A F] [IsFractionRing A F] [Algebra F E]
    [Algebra A E] [IsScalarTower A F E] {e : ℕ} (t : Fin e → E) (z : E)
    (hz : (aeval t : MvPolynomial (Fin e) F →ₐ[F] E).toRingHom.IsIntegralElem z) :
    ∃ a : A, a ≠ 0 ∧ (aeval t : MvPolynomial (Fin e) A →ₐ[A] E).toRingHom.IsIntegralElem
      (algebraMap A E a * z) := by
  let : Algebra (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) F) := algebraMvPolynomial
  let : Algebra (MvPolynomial (Fin e) F) E := (aeval t : _ →ₐ[F] E).toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin e) A) E := (aeval t : _ →ₐ[A] E).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) F) E := by
    refine .of_algebraMap_eq fun p => ?_
    change aeval t p = aeval t (map (algebraMap A F) p)
    rw [aeval_map_algebraMap]
  obtain ⟨⟨_, a, ha, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors A).map (C (σ := Fin e))) (Rₘ := MvPolynomial (Fin e) F) z hz
  refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
  have e1 : ((⟨C a, a, ha, rfl⟩ : (nonZeroDivisors A).map (C (σ := Fin e))) • z : E) =
      algebraMap A E a * z := by
    change (C a : MvPolynomial (Fin e) A) • z = _
    rw [Algebra.smul_def]
    change aeval t (C a) * z = _
    rw [aeval_C]
  rw [← e1]; exact hm

/-- Step 1. One denominator `s`, independent elements `t`, and `B_s` is integral over `A_s[t]`:
for every `b` some `s ^ k b` is integral over `A[t]`. -/
theorem normal [Algebra.FiniteType K B] (inj : Function.Injective (algebraMap A B)) :
    ∃ (s : A) (e : ℕ) (t : Fin e → B), s ≠ 0 ∧ AlgebraicIndependent A t ∧
      (∀ b, ∃ k : ℕ, (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom.IsIntegralElem
        (algebraMap A B s ^ k * b)) := by
  classical
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 inj
  let F := FractionRing A
  let E := FractionRing B
  let : Algebra F E := FractionRing.liftAlgebra A E
  have : IsScalarTower A F E := FractionRing.isScalarTower_liftAlgebra A E
  have injE : Function.Injective (algebraMap B E) := IsFractionRing.injective B E
  have injF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have tw : ∀ a : A, algebraMap F E (algebraMap A F a) = algebraMap B E (algebraMap A B a) :=
    fun a => by rw [← IsScalarTower.algebraMap_apply A F E, IsScalarTower.algebraMap_apply A B E]
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType K B›
  let x : Fin n → B := fun i => f (X i)
  -- the ring `B_F` of the fractions `b / a`
  let S : Subalgebra F E := Algebra.adjoin F (Set.range fun i => algebraMap B E (x i))
  have frac : ∀ z ∈ S, ∃ a : A, a ≠ 0 ∧ ∃ b : B,
      algebraMap F E (algebraMap A F a) * z = algebraMap B E b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact ⟨1, one_ne_zero, x i, by simp⟩
    | algebraMap r =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) r
      have hb0 := nonZeroDivisors.ne_zero hb
      refine ⟨b, hb0, algebraMap A B a, ?_⟩
      rw [← map_mul, mul_div_cancel₀ _ (fun h => hb0 (injF (h.trans (map_zero _).symm))), tw]
    | add z w _ _ h1 h2 =>
      obtain ⟨a, ha, b, e1⟩ := h1
      obtain ⟨c, hc, d, e2⟩ := h2
      refine ⟨a * c, mul_ne_zero ha hc, algebraMap A B c * b + algebraMap A B a * d, ?_⟩
      rw [map_add, map_mul (algebraMap B E), map_mul (algebraMap B E), ← e1, ← e2, ← tw, ← tw,
        map_mul, map_mul]
      ring
    | mul z w _ _ h1 h2 =>
      obtain ⟨a, ha, b, e1⟩ := h1
      obtain ⟨c, hc, d, e2⟩ := h2
      refine ⟨a * c, mul_ne_zero ha hc, b * d, ?_⟩
      rw [map_mul (algebraMap B E), ← e1, ← e2, map_mul, map_mul]
      ring
  -- the normalisation lemma over `F`
  let xS : Fin n → S := fun i => ⟨algebraMap B E (x i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have genS : Algebra.adjoin F (Set.range xS) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  obtain ⟨e, y, -, -, hy, hi⟩ := CommutativeRings.Normalisation.normalise xS genS
  -- after multiplication by elements of `A` the independent elements lie in `B`
  choose a ha t ht using fun i => frac (y i) (y i).2
  have ha' : ∀ i, algebraMap A F (a i) ≠ 0 := fun i h => ha i (injF (h.trans (map_zero _).symm))
  have indE : AlgebraicIndependent F fun i => algebraMap B E (t i) := by
    have h1 : AlgebraicIndependent F fun i => (y i : E) := hy.map' (f := S.val) Subtype.val_injective
    have := scale h1 ha'
    convert this using 2 with i
    rw [← ht, Algebra.smul_def]
  have indA : AlgebraicIndependent A t := by
    have h1 : AlgebraicIndependent A fun i => algebraMap B E (t i) :=
      indE.restrictScalars injF
    exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom A B E) h1
  -- the generators are integral over `F[t]`
  have int : ∀ i, (aeval (fun i => algebraMap B E (t i)) :
      MvPolynomial (Fin e) F →ₐ[F] E).toRingHom.IsIntegralElem (algebraMap B E (x i)) := by
    intro i
    obtain ⟨P, mon, hP⟩ := hi.isIntegral (xS i)
    let ψ : MvPolynomial (Fin e) F →ₐ[F] MvPolynomial (Fin e) F :=
      aeval fun i => (algebraMap A F (a i))⁻¹ • X i
    let T : MvPolynomial (Fin e) F →ₐ[F] E := aeval fun i => algebraMap B E (t i)
    let χ := ψ.comp hy.aevalEquiv.symm.toAlgHom
    have back : T.comp ψ = S.val.comp (aeval y) := by
      ext1 i
      simp only [T, ψ, AlgHom.comp_apply, aeval_X, map_smul, ← ht]
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha' i), map_one, one_mul]
      rfl
    have eq : T.toRingHom.comp χ.toRingHom =
        S.val.toRingHom.comp (algebraMap (Algebra.adjoin F (Set.range y)) S) := by
      ext1 u
      obtain ⟨p, rfl⟩ := hy.aevalEquiv.surjective u
      have : χ (hy.aevalEquiv p) = ψ p := congrArg ψ (hy.aevalEquiv.symm_apply_apply p)
      change T (χ (hy.aevalEquiv p)) = S.val (aeval y p)
      rw [this]; exact DFunLike.congr_fun back p
    refine ⟨P.map χ.toRingHom, mon.map _, ?_⟩
    change Polynomial.eval₂ T.toRingHom _ _ = 0
    rw [Polynomial.eval₂_map, eq]
    have := congrArg S.val.toRingHom hP
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  choose d hd hd' using fun i => clear (A := A) (F := F) _ _ (int i)
  let s := ∏ i, d i
  let g : MvPolynomial (Fin e) A →+* B := (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom
  have gC : ∀ c : A, g (C c) = algebraMap A B c := fun c => aeval_C t c
  have cst : ∀ c : A, g.IsIntegralElem (algebraMap A B c) := fun c => by
    rw [← gC]; exact g.isIntegralElem_map
  have intB : ∀ i, g.IsIntegralElem (algebraMap A B (d i) * x i) := by
    intro i
    have h := hd' i
    have e1 : (aeval (fun i => algebraMap B E (t i)) : MvPolynomial (Fin e) A →ₐ[A] E).toRingHom =
        (algebraMap B E).comp g := by
      have : (aeval (fun i => algebraMap B E (t i)) : MvPolynomial (Fin e) A →ₐ[A] E) =
          (IsScalarTower.toAlgHom A B E).comp (aeval t) := by ext1 i; simp
      rw [this]; rfl
    rw [e1, IsScalarTower.algebraMap_apply A B E, ← map_mul] at h
    exact (RingHom.IsIntegralElem.map_iff injE).1 h
  refine ⟨s, e, t, Finset.prod_ne_zero_iff.2 fun i _ => hd i, indA, fun b => ?_⟩
  change ∃ k, g.IsIntegralElem _
  obtain ⟨p, rfl⟩ := hf b
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    have : f (C c) = algebraMap A B (algebraMap K A c) := by
      rw [← IsScalarTower.algebraMap_apply]; exact f.commutes c
    rw [this, pow_zero, one_mul]; exact cst _
  | add p q h1 h2 =>
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    have := ((cst (s ^ l)).mul g hk).add g ((cst (s ^ k)).mul g hl)
    convert this using 1
    rw [map_add, map_pow, map_pow]; ring
  | mul_X p i h1 =>
    obtain ⟨k, hk⟩ := h1
    refine ⟨k + 1, ?_⟩
    have := (hk.mul g (intB i)).mul g (cst (∏ j ∈ Finset.univ.erase i, d j))
    convert this using 1
    have : s = d i * ∏ j ∈ Finset.univ.erase i, d j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    conv_lhs => rw [pow_succ]
    nth_rewrite 2 [this]
    simp only [map_mul, x]; ring

/-- Step 1, the dimensions. -/
theorem dimensions [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (inj : Function.Injective (algebraMap A B)) {s : A} {e : ℕ} {t : Fin e → B} (hs : s ≠ 0)
    (ht : AlgebraicIndependent A t)
    (hi : ∀ b, ∃ k : ℕ, (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom.IsIntegralElem
        (algebraMap A B s ^ k * b)) :
    ∃ m : ℕ, ringKrullDim A = m ∧ ringKrullDim B = (m + e : ℕ) := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 inj
  have : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective K A).2
    (algebraMap K A).injective
  obtain ⟨m, h1, h2⟩ := dim_eq_trdeg K A
  obtain ⟨m', h3, h4⟩ := dim_eq_trdeg K B
  have alg : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range t)) B := by
    refine ⟨fun b => ?_⟩
    obtain ⟨k, P, mon, hP⟩ := hi b
    have int : IsIntegral (Algebra.adjoin A (Set.range t))
        ((algebraMap A (Algebra.adjoin A (Set.range t)) s ^ k) • b) := by
      refine ⟨P.map (ht.aevalEquiv : _ →ₐ[A] Algebra.adjoin A (Set.range t)).toRingHom,
        mon.map _, ?_⟩
      rw [Polynomial.eval₂_map, Algebra.smul_def, map_pow]
      exact hP
    refine IsAlgebraic.of_smul_isIntegral ?_ int
    rw [isNilpotent_iff_eq_zero]
    refine pow_ne_zero k fun h => hs (inj ?_)
    rw [map_zero]; exact congrArg Subtype.val h
  have tb := ht.isTranscendenceBasis_iff_isAlgebraic.2 alg
  have h5 : Algebra.trdeg A B = e := by simpa using tb.lift_cardinalMk_eq_trdeg.symm
  have := trdeg_add_eq K A (A := B)
  rw [h2, h4, h5] at this
  refine ⟨m, h1, ?_⟩
  rw [h3]
  have : m + e = m' := by exact_mod_cast this
  rw [this]

omit [IsDomain A] [IsDomain B] in
/-- Step 2. Over a point of `A` where `s` is not `0` there is a point of `B` at which `t` has given
values. -/
theorem points [IsAlgClosed K] [Algebra.FiniteType K B] {s : A} {e : ℕ} {t : Fin e → B}
    (ht : AlgebraicIndependent A t)
    (hi : ∀ b, ∃ k : ℕ, (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom.IsIntegralElem
        (algebraMap A B s ^ k * b)) (η : A →ₐ[K] K) (hη : η s ≠ 0) (c : Fin e → K) :
    ∃ ξ : B →ₐ[K] K, (∀ a, ξ (algebraMap A B a) = η a) ∧ ∀ i, ξ (t i) = c i := by
  let R := MvPolynomial (Fin e) A
  let g : R →+* B := (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom
  have gC : ∀ c : A, g (C c) = algebraMap A B c := fun c => aeval_C t c
  let ρ : R →+* K := eval₂Hom η.toRingHom c
  have ρC : ∀ a : A, ρ (C a) = η a := fun a => eval₂Hom_C _ _ a
  -- the maximal ideal of the point `(y, c)`, and a prime ideal over it in the integral closure
  let m : Ideal R := RingHom.ker ρ
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ fun a =>
    ⟨C (algebraMap K A a), by rw [ρC]; exact η.commutes a⟩
  let : Algebra R B := g.toAlgebra
  let D := integralClosure R B
  have low : (⊥ : Ideal D).under R ≤ m := by
    intro r hr
    have h0 : algebraMap R D r = 0 := hr
    have h1 : g r = 0 := congrArg (algebraMap D B) h0 |>.trans (map_zero _)
    rw [ht (h1.trans (map_zero (aeval t)).symm)]
    exact zero_mem _
  obtain ⟨Q, -, hQ, hQm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m (⊥ : Ideal D) low
  have ovr : ∀ r : R, algebraMap R D r ∈ Q ↔ ρ r = 0 := fun r => by
    rw [← RingHom.mem_ker, show RingHom.ker ρ = m from rfl, ← hQm]; rfl
  -- the corresponding ideal of `B`: fractions with the numerator in `Q`
  let sD : D := algebraMap R D (C s)
  have sDB : (sD : B) = algebraMap A B s := gC s
  let P : Ideal B :=
    { carrier := {b | ∃ (k : ℕ) (q : D), q ∈ Q ∧ (q : B) = algebraMap A B s ^ k * b}
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨k, q, hq, h1⟩ ⟨l, r, hr, h2⟩
        refine ⟨k + l, sD ^ l * q + sD ^ k * r,
          add_mem (Q.mul_mem_left _ hq) (Q.mul_mem_left _ hr), ?_⟩
        push_cast
        rw [h1, h2, sDB]; ring
      smul_mem' := by
        rintro a b ⟨k, q, hq, h1⟩
        obtain ⟨l, hl⟩ := hi a
        refine ⟨l + k, ⟨_, hl⟩ * q, Q.mul_mem_left _ hq, ?_⟩
        push_cast
        rw [h1, smul_eq_mul]; ring }
  have proper : P ≠ ⊤ := by
    intro h
    obtain ⟨k, q, hq, h1⟩ : (1 : B) ∈ P := by rw [h]; trivial
    have : q = algebraMap R D (C (s ^ k)) := by
      apply Subtype.val_injective
      rw [h1, mul_one, ← map_pow]; exact (gC _).symm
    rw [this, ovr, ρC, map_pow] at hq
    exact pow_ne_zero k hη hq
  -- a maximal ideal gives a point
  obtain ⟨N, hN, le⟩ := Ideal.exists_le_maximal P proper
  let : Field (B ⧸ N) := Ideal.Quotient.field N
  have : Module.Finite K (B ⧸ N) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ N)
  let ε := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ N))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ξ : B →ₐ[K] K := (ε.symm : (B ⧸ N) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K N)
  have zero : ∀ r, ρ r = 0 → ξ (g r) = 0 := by
    intro r hr
    have : g r ∈ N := le ⟨0, algebraMap R D r, (ovr r).2 hr, by rw [pow_zero, one_mul]; rfl⟩
    have : Ideal.Quotient.mkₐ K N (g r) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 this
    simp only [ξ, AlgHom.comp_apply, this, map_zero]
  have ξK : ∀ a : K, ξ (g (C (algebraMap K A a))) = a := fun a => by
    rw [gC, ← IsScalarTower.algebraMap_apply]; exact ξ.commutes a
  refine ⟨ξ, fun a => ?_, fun i => ?_⟩
  · have := zero (C a - C (algebraMap K A (η a))) (by
      rw [map_sub, ρC, ρC, sub_eq_zero]; exact (η.commutes (η a)).symm)
    rw [map_sub, map_sub, ξK, gC, sub_eq_zero] at this
    exact this
  · have := zero (X i - C (algebraMap K A (c i))) (by
      rw [map_sub, ρC, sub_eq_zero]
      exact (eval₂Hom_X' _ _ i).trans (η.commutes (c i)).symm)
    rw [map_sub, map_sub, ξK, sub_eq_zero] at this
    rw [← this]; exact congrArg ξ (aeval_X t i).symm

omit [IsDomain A] [IsDomain B] [IsScalarTower K A B] in
/-- Step 3. The dimension of a quotient `C` of `B` in which the elements of `A` become constants and
on which `t` takes all values. -/
theorem fibre [Infinite K] {s : A} {e : ℕ} {t : Fin e → B}
    (hi : ∀ b, ∃ k : ℕ, (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom.IsIntegralElem
        (algebraMap A B s ^ k * b)) (η : A →ₐ[K] K) (hη : η s ≠ 0)
    {Q : Type u} [CommRing Q] [Algebra K Q] (q : B →ₐ[K] Q) (hq : Function.Surjective q)
    (const : ∀ a, q (algebraMap A B a) = algebraMap K Q (η a))
    (val : ∀ c : Fin e → K, ∃ ξ : Q →ₐ[K] K, ∀ i, ξ (q (t i)) = c i) : ringKrullDim Q = e := by
  let h : MvPolynomial (Fin e) K →ₐ[K] Q := aeval fun i => q (t i)
  refine CommutativeRings.Dimension.normalizedDim K h.toRingHom ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro p hp
    refine MvPolynomial.funext fun c => ?_
    obtain ⟨ξ, hξ⟩ := val c
    have e1 : ξ.comp h = aeval c := by ext1 i; simp [h, hξ]
    have := DFunLike.congr_fun e1 p
    rw [AlgHom.comp_apply, show h p = 0 from hp, map_zero] at this
    rw [map_zero]; exact this.symm
  · intro z
    obtain ⟨b, rfl⟩ := hq z
    obtain ⟨k, P, mon, hP⟩ := hi b
    let g : MvPolynomial (Fin e) A →+* B := (aeval t : MvPolynomial (Fin e) A →ₐ[A] B).toRingHom
    have comm : q.toRingHom.comp g = h.toRingHom.comp (map η.toRingHom) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · change q (aeval t (C a)) = h (map η.toRingHom (C a))
        rw [aeval_C, const, map_C]; exact (aeval_C _ _).symm
      · change q (aeval t (X i)) = h (map η.toRingHom (X i))
        rw [aeval_X, map_X]; exact (aeval_X (fun i => q (t i)) i).symm
    have int : h.toRingHom.IsIntegralElem (q (algebraMap A B s ^ k * b)) := by
      refine ⟨P.map (map η.toRingHom), mon.map _, ?_⟩
      rw [Polynomial.eval₂_map, ← comm]
      have := congrArg q.toRingHom hP
      rw [Polynomial.hom_eval₂, map_zero] at this
      exact this
    have cst : ∀ a : K, h.toRingHom.IsIntegralElem (algebraMap K Q a) := fun a => by
      have : algebraMap K Q a = h.toRingHom (C a) := (h.commutes a).symm
      rw [this]; exact h.toRingHom.isIntegralElem_map
    have := (cst ((η s ^ k)⁻¹)).mul _ int
    convert this using 1
    rw [map_mul, map_pow, const, ← map_pow (algebraMap K Q), ← mul_assoc, ← map_mul (algebraMap K Q),
      inv_mul_cancel₀ (pow_ne_zero k hη), map_one, one_mul]

end Algebra

variable {K : Type u} [Field K] {n m : ℕ}

/-- The coordinate ring of a set in affine space. -/
abbrev Coord (X : Set (Fin n → K)) : Type u := MvPolynomial (Fin n) K ⧸ vanishingIdeal K X

/-- The dimension of a closed set. -/
noncomputable def dim (X : Set (Fin n → K)) : WithBot ℕ∞ := ringKrullDim (Coord X)

/-- An irreducible set: nonempty, and not the union of two closed proper subsets. -/
def Irreducible (X : Set (Fin n → K)) : Prop :=
  X.Nonempty ∧ ∀ A B, Closed A → Closed B → A ⊆ X → B ⊆ X → X = A ∪ B → A = X ∨ B = X

/-- The polynomial map given by `m` polynomials. -/
def polyMap (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K) : Fin m → K :=
  fun j => eval x (f j)

/-- `D` is dense in `Y`. -/
def DenseIn (D Y : Set (Fin m → K)) : Prop := ∀ Z, Closed Z → D ⊆ Z → Y ⊆ Z

/-- `U` is an open subset of `Y`. -/
def OpenIn (U Y : Set (Fin m → K)) : Prop := ∃ Z, Closed Z ∧ U = Y \ Z

theorem mem_I {X : Set (Fin n → K)} {p : MvPolynomial (Fin n) K} :
    p ∈ vanishingIdeal K X ↔ ∀ x ∈ X, eval x p = 0 := Iff.rfl

theorem mem_of_closed {X : Set (Fin n → K)} (hX : Closed X) {x : Fin n → K}
    (h : ∀ p ∈ vanishingIdeal K X, eval x p = 0) : x ∈ X := by
  obtain ⟨J, rfl⟩ := hX
  exact fun p hp => h p fun _ hy => hy p hp

theorem isPrime {X : Set (Fin n → K)} (hX : Closed X) (h : Irreducible X) :
    (vanishingIdeal K X).IsPrime := by
  obtain ⟨⟨x, hx⟩, h⟩ := h
  refine ⟨fun e => ?_, fun {p q} hpq => ?_⟩
  · have : (1 : MvPolynomial (Fin n) K) ∈ vanishingIdeal K X := by rw [e]; trivial
    simpa using mem_I.1 this x hx
  · have cl : ∀ r : MvPolynomial (Fin n) K, Closed (X ∩ {x | eval x r = 0}) := by
      intro r
      obtain ⟨J, rfl⟩ := hX
      refine ⟨insert r J, ?_⟩
      ext y; simp [zeros, and_comm]
    rcases h _ _ (cl p) (cl q) Set.inter_subset_left Set.inter_subset_left (by
      ext y
      constructor
      · intro hy
        have := mem_I.1 hpq y hy
        rw [map_mul] at this
        exact (mul_eq_zero.1 this).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩
      · rintro (h | h) <;> exact h.1) with e | e
    · exact .inl fun y hy => (e.symm ▸ hy : y ∈ X ∩ _).2
    · exact .inr fun y hy => (e.symm ▸ hy : y ∈ X ∩ _).2

/-- The value of a polynomial function at a point. -/
noncomputable def evalAt {X : Set (Fin n → K)} {x : Fin n → K} (hx : x ∈ X) : Coord X →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) fun _ hp => hp x hx

theorem evalAt_mk {X : Set (Fin n → K)} {x : Fin n → K} (hx : x ∈ X)
    (p : MvPolynomial (Fin n) K) : evalAt hx (Ideal.Quotient.mk _ p) = eval x p := rfl

theorem eval_comp (f : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K)
    (g : MvPolynomial (Fin m) K) : eval x (aeval f g) = eval (polyMap f x) g := by
  have : (aeval x : _ →ₐ[K] K).comp (aeval f) = aeval (polyMap f x) := by
    ext1 j; simp [polyMap, aeval_eq_eval]
  exact DFunLike.congr_fun this g

/-- The homomorphism `φ* : K[Y] → K[X]`. -/
noncomputable def pull {X : Set (Fin n → K)} {Y : Set (Fin m → K)}
    (f : Fin m → MvPolynomial (Fin n) K) (h : Set.MapsTo (polyMap f) X Y) : Coord Y →ₐ[K] Coord X :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (aeval f)) fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 fun x hx => by
      change eval x (aeval f g) = 0
      rw [eval_comp]; exact hg _ (h hx)

theorem pull_mk {X : Set (Fin n → K)} {Y : Set (Fin m → K)}
    (f : Fin m → MvPolynomial (Fin n) K) (h : Set.MapsTo (polyMap f) X Y)
    (g : MvPolynomial (Fin m) K) :
    pull f h (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (aeval f g) := rfl

/-- As the image is dense, `φ*` is injective. -/
theorem pull_injective {X : Set (Fin n → K)} {Y : Set (Fin m → K)}
    (f : Fin m → MvPolynomial (Fin n) K) (h : Set.MapsTo (polyMap f) X Y)
    (hd : DenseIn (polyMap f '' X) Y) : Function.Injective (pull f h) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [pull_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
  refine Ideal.Quotient.eq_zero_iff_mem.2 fun y hy => ?_
  refine hd (zeros {g}) ⟨_, rfl⟩ ?_ hy g rfl
  rintro _ ⟨x, hx, rfl⟩ g rfl
  rw [← eval_comp]; exact ha x hx

/-- The first part of the statement. -/
theorem main [IsAlgClosed K] {X : Set (Fin n → K)} {Y : Set (Fin m → K)} (hX : Closed X)
    (hY : Closed Y) (iX : Irreducible X) (iY : Irreducible Y)
    (f : Fin m → MvPolynomial (Fin n) K) (h : Set.MapsTo (polyMap f) X Y)
    (hd : DenseIn (polyMap f '' X) Y) :
    ∃ a b : ℕ, dim X = a ∧ dim Y = b ∧ b ≤ a ∧ ∃ U, OpenIn U Y ∧ U.Nonempty ∧
      U ⊆ polyMap f '' X ∧ ∀ y ∈ U, dim (X ∩ polyMap f ⁻¹' {y}) = (a - b : ℕ) := by
  have := isPrime hX iX
  have := isPrime hY iY
  let : Algebra (Coord Y) (Coord X) := (pull f h).toAlgebra
  have : IsScalarTower K (Coord Y) (Coord X) :=
    .of_algebraMap_eq fun c => ((pull f h).commutes c).symm
  have inj : Function.Injective (algebraMap (Coord Y) (Coord X)) := pull_injective f h hd
  obtain ⟨s, e, t, hs, ht, hi⟩ := normal (K := K) (A := Coord Y) (B := Coord X) inj
  obtain ⟨b, dY, dX⟩ := dimensions (K := K) inj hs ht hi
  refine ⟨b + e, b, dX, dY, Nat.le_add_right _ _, ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
  -- a point of `X` over `y` with given values of `t`
  have pts : ∀ y (hy : y ∈ Y), eval y g ≠ 0 → ∀ c : Fin e → K,
      ∃ x, ∃ hx : x ∈ X, polyMap f x = y ∧ ∀ i, evalAt hx (t i) = c i := by
    intro y hy hg c
    obtain ⟨ξ, h1, h2⟩ := points (K := K) ht hi (evalAt hy) hg c
    let x : Fin n → K := fun i => ξ (Ideal.Quotient.mk _ (MvPolynomial.X i))
    have val : ∀ p, ξ (Ideal.Quotient.mk _ p) = eval x p := by
      have : ξ.comp (Ideal.Quotient.mkₐ K (vanishingIdeal K X)) = aeval x := by
        ext1 i; simp [x]
      exact DFunLike.congr_fun this
    have hx : x ∈ X := mem_of_closed hX fun p hp => by
      rw [← val, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
    refine ⟨x, hx, funext fun j => ?_, fun i => ?_⟩
    · have := h1 (Ideal.Quotient.mk _ (MvPolynomial.X j))
      rw [evalAt_mk, eval_X] at this
      rw [← this]
      change _ = ξ (pull f h _)
      rw [pull_mk, aeval_X, val]; rfl
    · rw [← h2 i]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (t i)
      rw [← hp, evalAt_mk, val]
  refine ⟨Y \ zeros {g}, ⟨_, ⟨_, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · by_contra hn
    refine hs (Ideal.Quotient.eq_zero_iff_mem.2 fun y hy => ?_)
    by_contra h0
    exact hn ⟨y, hy, fun hz => h0 (hz g rfl)⟩
  · rintro y ⟨hy, hz⟩
    obtain ⟨x, hx, e, -⟩ := pts y hy (fun h => hz (by rintro _ rfl; exact h)) 0
    exact ⟨x, hx, e⟩
  · rintro y ⟨hy, hz⟩
    have hg : eval y g ≠ 0 := fun h => hz (by rintro _ rfl; exact h)
    rw [Nat.add_sub_cancel_left]
    let Z := X ∩ polyMap f ⁻¹' {y}
    have le : vanishingIdeal K X ≤ vanishingIdeal K Z :=
      vanishingIdeal_anti_mono Set.inter_subset_left
    let q : Coord X →ₐ[K] Coord Z :=
      Ideal.Quotient.factorₐ K le
    refine fibre (K := K) hi (evalAt hy) hg q (Ideal.Quotient.factor_surjective le) ?_ ?_
    · intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [evalAt_mk]
      change Ideal.Quotient.mk _ (aeval f p) = Ideal.Quotient.mk _ (C (eval y p))
      rw [Ideal.Quotient.eq]
      rintro x ⟨-, hx⟩
      change eval x (aeval f p - C (eval y p)) = 0
      rw [map_sub, eval_comp, show polyMap f x = y from hx, eval_C, sub_self]
    · intro c
      obtain ⟨x, hx, e, hc⟩ := pts y hy hg c
      refine ⟨evalAt (X := Z) ⟨hx, e⟩, fun i => ?_⟩
      rw [← hc i]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (t i)
      rw [← hp]; rfl

/-- The map `(x, y) ↦ (x, x y)`. -/
noncomputable def example₁ : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 0 * X 1]

theorem dim_univ [Infinite K] : dim (Set.univ : Set (Fin n → K)) = n := by
  refine CommutativeRings.Dimension.normalizedDim K (Ideal.Quotient.mk _) ?_
    (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact MvPolynomial.funext fun x => by
    rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.1 hp x trivial

/-- The line `x = 0` in the plane has dimension one. -/
theorem dim_line [Infinite K] : dim {p : Fin 2 → K | p 0 = 0} = 1 := by
  let L := {p : Fin 2 → K | p 0 = 0}
  let h : MvPolynomial (Fin 1) K →ₐ[K] Coord L :=
    (Ideal.Quotient.mkₐ K (vanishingIdeal K L)).comp (aeval fun _ => X 1)
  have key : ∀ (p : MvPolynomial (Fin 1) K) (x : Fin 2 → K),
      eval x (aeval (fun _ => X 1) p : MvPolynomial (Fin 2) K) = eval (fun _ => x 1) p := by
    intro p x
    rw [eval_comp]; congr 2; funext j; simp [polyMap]
  refine (CommutativeRings.Dimension.normalizedDim K h.toRingHom ?_
    (RingHom.isIntegral_of_surjective _ ?_)).trans (by simp)
  · rw [injective_iff_map_eq_zero]
    intro p hp
    refine MvPolynomial.funext fun x => ?_
    have := (Ideal.Quotient.eq_zero_iff_mem.1 hp : _ ∈ vanishingIdeal K L) ![0, x 0] rfl
    have := (key p ![0, x 0]).symm.trans this
    rw [map_zero, ← this]; congr 2; funext j; fin_cases j; rfl
  · intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨aeval ![0, X 0] p, (Ideal.Quotient.eq).2 fun x hx => ?_⟩
    change eval x (aeval (fun _ => X 1) (aeval ![0, X 0] p) - p) = 0
    rw [map_sub, key, eval_comp, sub_eq_zero]
    congr 2; funext j
    fin_cases j
    · simpa [polyMap] using (show x 0 = 0 from hx).symm
    · simp [polyMap]

theorem example_dense [Infinite K] :
    DenseIn (polyMap (example₁ (K := K)) '' Set.univ) Set.univ := by
  rintro _ ⟨J, rfl⟩ h y - g hg
  have z : X 0 * g = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, eval_X, map_zero]
    by_cases h0 : x 0 = 0
    · rw [h0, zero_mul]
    · have := h ⟨![x 0, x 1 / x 0], trivial, rfl⟩ g hg
      have e : polyMap example₁ ![x 0, x 1 / x 0] = x := by
        funext j; fin_cases j <;> simp [polyMap, example₁, mul_div_cancel₀ _ h0]
      rw [e] at this
      rw [this, mul_zero]
  rw [(mul_eq_zero.1 z).resolve_left (X_ne_zero 0), map_zero]

/-- geo.varieties.fibres.proof. For a map of irreducible closed sets with dense image almost all
fibres have the dimension `dim X - dim Y`. For `(x, y) ↦ (x, x y)` on the plane, whose image is
dense, the fibre over `(0, 0)` is the line `x = 0`, of dimension one, and the fibre over `(0, 1)` is
empty. -/
theorem fibres (K : Type u) [Field K] [IsAlgClosed K] :
    (∀ (n m : ℕ) (X : Set (Fin n → K)) (Y : Set (Fin m → K)), Closed X → Closed Y →
      Irreducible X → Irreducible Y → ∀ f : Fin m → MvPolynomial (Fin n) K,
      Set.MapsTo (polyMap f) X Y → DenseIn (polyMap f '' X) Y →
      ∃ a b : ℕ, dim X = a ∧ dim Y = b ∧ b ≤ a ∧ ∃ U, OpenIn U Y ∧ U.Nonempty ∧
        U ⊆ polyMap f '' X ∧ ∀ y ∈ U, dim (X ∩ polyMap f ⁻¹' {y}) = (a - b : ℕ)) ∧
    (DenseIn (polyMap (example₁ (K := K)) '' Set.univ) Set.univ ∧
      dim (Set.univ : Set (Fin 2 → K)) = 2 ∧
      polyMap (example₁ (K := K)) ⁻¹' {![0, 0]} = {p | p 0 = 0} ∧
      dim {p : Fin 2 → K | p 0 = 0} = 1 ∧
      polyMap (example₁ (K := K)) ⁻¹' {![0, 1]} = ∅) := by
  refine ⟨fun n m X Y hX hY iX iY f h hd => main hX hY iX iY f h hd, example_dense,
    dim_univ, ?_, dim_line, ?_⟩
  · ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; simpa [polyMap, example₁] using congrFun h 0
    · intro h; funext j; fin_cases j <;> simp [polyMap, example₁, h]
  · ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : p 0 = 0 := by simpa [polyMap, example₁] using congrFun h 0
    have h1 : p 0 * p 1 = 1 := by simpa [polyMap, example₁] using congrFun h 1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1

end Arche.Lessons.Varieties.Fibres
