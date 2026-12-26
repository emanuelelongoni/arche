import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Help between two equations is mutual

`f` and `g` are monic irreducible polynomials over a field `K`, `a` is a root of `f` and `b` a root of
`g`, in two extensions of `K` that need not be related. The ring `R = K[X, Y] / (f(X), g(Y))` is read
over `K(a)` and over `K(b)`, as in the text.
-/

namespace Arche.Lessons.Next.N3Adjoin.Reciprocity

open Polynomial IntermediateField

/-- `F` is the product of the powers `p i ^ e i` of different monic irreducible polynomials,
with positive exponents. -/
structure IsFactorisation {E : Type*} [Field E] (F : E[X]) {r : ℕ} (p : Fin r → E[X])
    (e : Fin r → ℕ) : Prop where
  monic : ∀ i, (p i).Monic
  irreducible : ∀ i, Irreducible (p i)
  injective : Function.Injective p
  pos : ∀ i, 0 < e i
  prod_eq : F = ∏ i, p i ^ e i

/-! ### Step 1. The ring `R` and its two readings -/

section Ring

variable {K : Type*} [Field K]

/-- The ideal `(f(X), g(Y))` of `K[X, Y]`. The inner variable is `X`, the outer one is `Y`. -/
noncomputable def relations (f g : K[X]) : Ideal K[X][X] := Ideal.span {C f, g.map C}

/-- The ring in which there is a root of `f` and a root of `g`, and nothing else is assumed. -/
abbrev TwoRoots (f g : K[X]) : Type _ := K[X][X] ⧸ relations f g

variable {L : Type*} [Field L] [Algebra K L]

/-- The class of `X` goes to `a`: `K[X] → K(a)`. -/
noncomputable def toAdjoin (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] (a : L) :
    K[X] →ₐ[K] K⟮a⟯ := aeval (AdjoinSimple.gen K a)

variable {f g : K[X]} {a : L}

lemma minpoly_eq (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) : minpoly K a = f :=
  (minpoly.eq_of_irreducible_of_monic hfi ha hf).symm

lemma isIntegral_root (hf : f.Monic) (ha : aeval a f = 0) : IsIntegral K a :=
  ⟨f, hf, by rwa [← aeval_def]⟩

lemma toAdjoin_surjective (hf : f.Monic) (ha : aeval a f = 0) :
    Function.Surjective (toAdjoin K a) := by
  intro x
  obtain ⟨q, hq⟩ := (adjoin.powerBasis (isIntegral_root hf ha)).exists_eq_aeval' x
  exact ⟨q, by rw [hq, adjoin.powerBasis_gen]; rfl⟩

lemma ker_toAdjoin (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) :
    RingHom.ker (toAdjoin K a).toRingHom = Ideal.span {f} := by
  ext q
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, ← minpoly_eq hf hfi ha, ← minpoly_gen K a]
  exact (minpoly.dvd_iff (A := K) (x := AdjoinSimple.gen K a) (p := q)).symm

/-- Dividing first by `f(X)`: `K[X][Y] → K(a)[Y]`. -/
noncomputable def firstReading (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] (a : L) :
    K[X][X] →ₐ[K] K⟮a⟯[X] := mapAlgHom (toAdjoin K a)

lemma firstReading_surjective (hf : f.Monic) (ha : aeval a f = 0) :
    Function.Surjective (firstReading K a) :=
  Polynomial.map_surjective (toAdjoin K a).toRingHom (toAdjoin_surjective hf ha)

lemma firstReading_map_C (g : K[X]) :
    (firstReading K a).toRingHom (g.map C) = g.map (algebraMap K K⟮a⟯) := by
  change (g.map C).map (toAdjoin K a).toRingHom = _
  rw [Polynomial.map_map]
  congr 1
  ext x
  exact congrArg _ ((toAdjoin K a).commutes x)

lemma ker_firstReading (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) :
    RingHom.ker (firstReading K a).toRingHom = Ideal.span {C f} := by
  have h : (firstReading K a).toRingHom = mapRingHom (toAdjoin K a).toRingHom := rfl
  rw [h, Polynomial.ker_mapRingHom, ker_toAdjoin hf hfi ha, Ideal.map_span, Set.image_singleton]

/-- What becomes `0` when one divides first by `f(X)` and then by `g(Y)`. -/
lemma comap_firstReading (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) (g : K[X]) :
    (Ideal.span {g.map (algebraMap K K⟮a⟯)}).comap (firstReading K a).toRingHom
      = relations f g := by
  have h : Ideal.span {g.map (algebraMap K K⟮a⟯)}
      = (Ideal.span {g.map C}).map (firstReading K a).toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, firstReading_map_C]
  have hs : Function.Surjective (firstReading K a).toRingHom :=
    Polynomial.map_surjective (toAdjoin K a).toRingHom (toAdjoin_surjective hf ha)
  rw [h, Ideal.comap_map_of_surjective _ hs]
  change _ ⊔ RingHom.ker (firstReading K a).toRingHom = _
  rw [ker_firstReading hf hfi ha, ← Ideal.span_union, relations, Set.union_comm]
  rfl

/-- **Step 1, first reading.** `R` is `K(a)[Y] / (g)`. -/
noncomputable def equivFirst (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) (g : K[X]) :
    TwoRoots f g ≃ₐ[K] K⟮a⟯[X] ⧸ Ideal.span {g.map (algebraMap K K⟮a⟯)} :=
  (Ideal.quotientEquivAlgOfEq K (by
    rw [← comap_firstReading hf hfi ha g]
    ext q
    rw [Ideal.mem_comap, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm)).trans
  (Ideal.quotientKerAlgEquivOfSurjective
    (f := (Ideal.Quotient.mkₐ K (Ideal.span {g.map (algebraMap K K⟮a⟯)})).comp (firstReading K a))
    ((Ideal.Quotient.mkₐ_surjective K _).comp (firstReading_surjective hf ha)))

/-- The order of the two variables does not matter: `K[X, Y] / (f(X), g(Y))` is
`K[Y, X] / (g(Y), f(X))`. -/
noncomputable def equivSwap (f g : K[X]) : TwoRoots f g ≃ₐ[K] TwoRoots g f :=
  Ideal.quotientEquivAlg _ _ (Bivariate.swap (R := K)) (by
    have h1 : ((Bivariate.swap (R := K) : _ ≃ₐ[K] _) : K[X][X] →+* K[X][X]) (C f) = f.map C :=
      Bivariate.swap_C f
    have h2 : ((Bivariate.swap (R := K) : _ ≃ₐ[K] _) : K[X][X] →+* K[X][X]) (g.map C) = C g :=
      Bivariate.swap_map_C g
    rw [relations, relations, Ideal.map_span, Set.image_pair, h1, h2, Set.pair_comm])

end Ring

/-! ### Steps 2 to 4 for one reading

`E` is `K(a)` or `K(b)`, and `ψ` divides by the polynomial `F`. -/

section Reading

variable {K E R : Type*} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
  {ψ : E[X] →ₐ[K] R} {F : E[X]} {r : ℕ} {p : Fin r → E[X]} {e : Fin r → ℕ}

lemma IsFactorisation.dvd (h : IsFactorisation F p e) (i : Fin r) : p i ^ e i ∣ F :=
  h.prod_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- An irreducible divisor of `F` is a multiple of one of the `p i`. -/
lemma IsFactorisation.exists_dvd (h : IsFactorisation F p e) {q : E[X]} (hq : Irreducible q)
    (hd : q ∣ F) : ∃ i, p i ∣ q := by
  rw [h.prod_eq] at hd
  obtain ⟨i, -, hi⟩ := hq.prime.exists_mem_finset_dvd hd
  exact ⟨i, (hq.associated_of_dvd (h.irreducible i) (hq.prime.dvd_of_dvd_pow hi)).symm.dvd⟩

/-- Different monic irreducible polynomials do not divide each other. -/
lemma IsFactorisation.eq_of_dvd (h : IsFactorisation F p e) {i j : Fin r} (hd : p i ∣ p j) :
    i = j :=
  h.injective (eq_of_monic_of_associated (h.monic i) (h.monic j)
    ((h.irreducible i).associated_of_dvd (h.irreducible j) hd))

/-- The ideal `M_i` of `R`. -/
noncomputable def ideal (ψ : E[X] →ₐ[K] R) (q : E[X]) : Ideal R := (Ideal.span {q}).map ψ.toRingHom

variable (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.toRingHom = Ideal.span {F})

include hψ hker

/-- The ideals of `R` correspond to the ideals that contain `F`. -/
lemma comap_ideal {q : E[X]} (hq : q ∣ F) :
    (ideal ψ q).comap ψ.toRingHom = Ideal.span {q} := by
  rw [ideal, Ideal.comap_map_of_surjective _ hψ]
  change _ ⊔ RingHom.ker ψ.toRingHom = _
  rw [hker, sup_eq_left, Ideal.span_singleton_le_span_singleton]
  exact hq

/-- **Step 2.** `i ↦ M_i` is a bijection from the factors to the maximal ideals of `R`. -/
lemma maximal_ideals (h : IsFactorisation F p e) :
    (∀ i, (ideal ψ (p i)).IsMaximal) ∧ (Function.Injective fun i => ideal ψ (p i)) ∧
      ∀ M : Ideal R, M.IsMaximal → ∃ i, ideal ψ (p i) = M := by
  have hd : ∀ i, p i ∣ F := fun i => (dvd_pow_self _ (h.pos i).ne').trans (h.dvd i)
  have hmax : ∀ i, (Ideal.span {p i}).IsMaximal := fun i =>
    PrincipalIdealRing.isMaximal_of_irreducible (h.irreducible i)
  have hM : ∀ i, (ideal ψ (p i)).IsMaximal := by
    intro i
    have := hmax i
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective ψ.toRingHom hψ (hmax i)).resolve_left ?_
    intro ht
    have h1 := comap_ideal hψ hker (hd i)
    rw [ideal, ht, Ideal.comap_top] at h1
    exact (hmax i).ne_top h1.symm
  refine ⟨hM, ?_, ?_⟩
  · intro i j hij
    have h1 := comap_ideal hψ hker (hd i)
    have hij' : ideal ψ (p i) = ideal ψ (p j) := hij
    rw [hij', comap_ideal hψ hker (hd j)] at h1
    exact h.eq_of_dvd (Ideal.span_singleton_le_span_singleton.1 h1.le)
  · intro M hMM
    -- the ideal of `E[X]` that belongs to `M` has one generator `q`, a divisor of `F`
    have hP : (M.comap ψ.toRingHom).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hψ
    obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (M.comap ψ.toRingHom)).principal
    have hq' : M.comap ψ.toRingHom = Ideal.span {q} := hq
    have hqF : q ∣ F := by
      rw [← Ideal.span_singleton_le_span_singleton, ← hq', ← hker]
      exact Ideal.comap_mono bot_le
    have hF0 : F ≠ 0 := by
      rw [h.prod_eq]
      exact (monic_prod_of_monic _ _ fun i _ => (h.monic i).pow _).ne_zero
    have hq0 : q ≠ 0 := fun h0 => hF0 (zero_dvd_iff.1 (h0 ▸ hqF))
    have hqi : Irreducible q := by
      have hp : (Ideal.span {q}).IsPrime := hq' ▸ hP.isPrime
      exact ((Ideal.span_singleton_prime hq0).1 hp).irreducible
    obtain ⟨i, hi⟩ := h.exists_dvd hqi hqF
    refine ⟨i, ((hM i).eq_of_le hMM.ne_top ?_)⟩
    rw [← Ideal.map_comap_of_surjective _ hψ M, hq']
    refine Ideal.map_mono (Ideal.span_singleton_le_span_singleton.2 ?_)
    exact ((h.irreducible i).associated_of_dvd hqi hi).symm.dvd

omit hker in
/-- If the ideal `I` of `R` belongs to the ideal `(q)` of `E[X]`, then `R/I` is `E[X]/(q)`, of
dimension `deg q` over `E` and `[E : K] deg q` over `K`. -/
lemma finrank_quotient {I : Ideal R} {q : E[X]} (hI : I.comap ψ.toRingHom = Ideal.span {q}) :
    Module.finrank K (R ⧸ I) = Module.finrank K E * q.natDegree := by
  have e1 : (E[X] ⧸ Ideal.span {q}) ≃ₐ[K] R ⧸ I :=
    (Ideal.quotientEquivAlgOfEq K (by
      rw [← hI]
      ext x
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ K I).comp ψ)
      ((Ideal.Quotient.mkₐ_surjective K I).comp hψ))
  rw [← e1.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank K E (E[X] ⧸ Ideal.span {q}),
    finrank_quotient_span_eq_natDegree]

omit hψ hker in
/-- The greatest common divisor of `p i ^ N` and `F` is `p i ^ e i`, if `N` is at least `e i`. -/
lemma span_pow_sup (h : IsFactorisation F p e) (i : Fin r) {N : ℕ} (hN : e i ≤ N) :
    Ideal.span {p i ^ N} ⊔ Ideal.span {F} = Ideal.span {p i ^ e i} := by
  apply le_antisymm
  · rw [sup_le_iff, Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
    exact ⟨pow_dvd_pow _ hN, h.dvd i⟩
  · obtain ⟨u, v, huv⟩ : IsCoprime (p i ^ (N - e i))
        (∏ j ∈ Finset.univ.erase i, p j ^ e j) := by
      refine IsCoprime.prod_right fun j hj => IsCoprime.pow ?_
      refine (h.irreducible i).coprime_iff_not_dvd.2 fun hd => ?_
      exact (Finset.ne_of_mem_erase hj) (h.eq_of_dvd hd).symm
    have hF : F = p i ^ e i * ∏ j ∈ Finset.univ.erase i, p j ^ e j := by
      rw [h.prod_eq, Finset.mul_prod_erase _ (fun j => p j ^ e j) (Finset.mem_univ i)]
    have hp : p i ^ N = p i ^ e i * p i ^ (N - e i) := by rw [← pow_add, Nat.add_sub_cancel' hN]
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_sup]
    refine ⟨u, v * F, Ideal.mem_span_singleton.2 (dvd_mul_left _ _), ?_⟩
    rw [hp, hF]
    linear_combination p i ^ e i * huv

/-- **Step 4 for one reading.** The dimension of `R / M_i ^ N` over `K`. -/
lemma finrank_pow (h : IsFactorisation F p e) (i : Fin r) {N : ℕ} (hN : e i ≤ N) :
    Module.finrank K (R ⧸ ideal ψ (p i) ^ N)
      = Module.finrank K E * (e i * (p i).natDegree) := by
  rw [← natDegree_pow]
  apply finrank_quotient hψ
  rw [ideal, ← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.comap_map_of_surjective _ hψ,
    ← span_pow_sup h i hN, ← hker]
  rfl

end Reading

/-! ### The theorem -/

/-- Steps 2 to 4: two readings of one ring `R`, over `E` and over `E'`. -/
lemma two_readings {K E E' R : Type*} [Field K] [Field E] [Algebra K E] [Field E'] [Algebra K E']
    [CommRing R] [Algebra K R] {ψ : E[X] →ₐ[K] R} {ψ' : E'[X] →ₐ[K] R} {F : E[X]} {F' : E'[X]}
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.toRingHom = Ideal.span {F})
    (hψ' : Function.Surjective ψ') (hker' : RingHom.ker ψ'.toRingHom = Ideal.span {F'})
    (hE : 0 < Module.finrank K E)
    {r s : ℕ} {p : Fin r → E[X]} {e : Fin r → ℕ} {q : Fin s → E'[X]} {d : Fin s → ℕ}
    (hp : IsFactorisation F p e) (hq : IsFactorisation F' q d) :
    ∃ σ : Fin r ≃ Fin s, ∀ i,
      Module.finrank K E * (p i).natDegree = Module.finrank K E' * (q (σ i)).natDegree ∧
        e i = d (σ i) := by
  obtain ⟨hM, hinj, hsurj⟩ := maximal_ideals hψ hker hp
  obtain ⟨hM', hinj', hsurj'⟩ := maximal_ideals hψ' hker' hq
  -- number the factors so that they give the same maximal ideal
  choose σ hσ using fun i => hsurj' _ (hM i)
  choose τ hτ using fun j => hsurj _ (hM' j)
  refine ⟨⟨σ, τ, fun i => hinj ((hτ _).trans (hσ i)), fun j => hinj' ((hσ _).trans (hτ j))⟩, ?_⟩
  intro i
  change _ = Module.finrank K E' * (q (σ i)).natDegree ∧ e i = d (σ i)
  -- Step 3
  have h3 : Module.finrank K E * (p i).natDegree
      = Module.finrank K E' * (q (σ i)).natDegree := by
    rw [← finrank_quotient hψ (comap_ideal hψ hker
        ((dvd_pow_self _ (hp.pos i).ne').trans (hp.dvd i))),
      ← finrank_quotient hψ' (comap_ideal hψ' hker'
        ((dvd_pow_self _ (hq.pos (σ i)).ne').trans (hq.dvd (σ i)))), hσ i]
  refine ⟨h3, ?_⟩
  -- Step 4
  have h4 := finrank_pow hψ hker hp i (le_max_left (e i) (d (σ i)))
  rw [← hσ i, finrank_pow hψ' hker' hq (σ i) (le_max_right (e i) (d (σ i)))] at h4
  have hpos : 0 < Module.finrank K E * (p i).natDegree :=
    Nat.mul_pos hE (hp.irreducible i).natDegree_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc e i * (Module.finrank K E * (p i).natDegree)
      = Module.finrank K E * (e i * (p i).natDegree) := by ring
    _ = d (σ i) * (Module.finrank K E' * (q (σ i)).natDegree) := by rw [← h4]; ring
    _ = d (σ i) * (Module.finrank K E * (p i).natDegree) := by rw [h3]

lemma finrank_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L] {f : K[X]} {a : L}
    (hf : f.Monic) (hfi : Irreducible f) (ha : aeval a f = 0) :
    Module.finrank K K⟮a⟯ = f.natDegree := by
  rw [adjoin.finrank (isIntegral_root hf ha), minpoly_eq hf hfi ha]

/-- An equivalence of `R` with a quotient, read as a surjection that divides by `F`. -/
lemma surjection_of_equiv {K E R : Type*} [Field K] [Field E] [Algebra K E] [CommRing R]
    [Algebra K R] {F : E[X]} (ε : R ≃ₐ[K] E[X] ⧸ Ideal.span {F}) :
    ∃ ψ : E[X] →ₐ[K] R, Function.Surjective ψ ∧ RingHom.ker ψ.toRingHom = Ideal.span {F} := by
  refine ⟨ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K _),
    ε.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective K _), ?_⟩
  ext x
  rw [RingHom.mem_ker]
  change ε.symm (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ ε.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Every monic polynomial over a field has a factorisation as in the statement. -/
theorem exists_factorisation {E : Type*} [Field E] {F : E[X]} (hF : F.Monic) :
    ∃ (r : ℕ) (p : Fin r → E[X]) (e : Fin r → ℕ), IsFactorisation F p e := by
  classical
  let S := (UniqueFactorizationMonoid.normalizedFactors F)
  let ε := S.toFinset.equivFin
  have hS : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq =>
    ⟨by
      have h1 := UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have h0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
      rw [← h1]
      exact Polynomial.monic_normalize h0,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq⟩
  refine ⟨_, fun i => (ε.symm i : E[X]), fun i => S.count (ε.symm i : E[X]), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (hS _ (Multiset.mem_toFinset.1 (ε.symm i).2)).1
  · exact fun i => (hS _ (Multiset.mem_toFinset.1 (ε.symm i).2)).2
  · exact Subtype.val_injective.comp ε.symm.injective
  · exact fun i => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (ε.symm i).2)
  · rw [ε.symm.prod_comp (fun x : S.toFinset => (x : E[X]) ^ S.count (x : E[X])),
      Finset.prod_coe_sort S.toFinset (fun x => x ^ S.count x), ← Finset.prod_multiset_count]
    refine eq_of_monic_of_associated hF ?_
      (UniqueFactorizationMonoid.prod_normalizedFactors hF.ne_zero).symm
    have h1 := monic_multiset_prod_of_monic S id (fun q hq => (hS q hq).1)
    rwa [Multiset.map_id] at h1

/-- **`fld.adjoin.reciprocity.proof`.** Let `f, g ∈ K[X]` be monic and irreducible, of degrees `m`
and `n`, with roots `a` and `b` in extensions `L` and `L'` of `K`. Let `g = ∏ gᵢ ^ eᵢ` over `K(a)` and
`f = ∏ fⱼ ^ dⱼ` over `K(b)` be the factorisations into powers of different monic irreducible
polynomials, with `r` and `s` factors. Then `r = s`; the factors can be numbered so that
`m deg gᵢ = n deg fᵢ` and `eᵢ = dᵢ`; every `deg gᵢ` is divisible by `n / gcd(m, n)`; and `g` stays
irreducible over `K(a)` if `m` and `n` are coprime. -/
theorem reciprocity {K L L' : Type*} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']
    {f g : K[X]} (hf : f.Monic) (hfi : Irreducible f) (hg : g.Monic) (hgi : Irreducible g)
    {a : L} (ha : aeval a f = 0) {b : L'} (hb : aeval b g = 0)
    {r s : ℕ} {p : Fin r → K⟮a⟯[X]} {e : Fin r → ℕ} {q : Fin s → K⟮b⟯[X]} {d : Fin s → ℕ}
    (hp : IsFactorisation (g.map (algebraMap K K⟮a⟯)) p e)
    (hq : IsFactorisation (f.map (algebraMap K K⟮b⟯)) q d) :
    (r = s ∧ ∃ σ : Fin r ≃ Fin s, ∀ i,
      f.natDegree * (p i).natDegree = g.natDegree * (q (σ i)).natDegree ∧ e i = d (σ i)) ∧
    (∀ i, g.natDegree / Nat.gcd f.natDegree g.natDegree ∣ (p i).natDegree) ∧
    (Nat.Coprime f.natDegree g.natDegree → Irreducible (g.map (algebraMap K K⟮a⟯))) := by
  -- Step 1
  obtain ⟨ψ, hψ, hker⟩ := surjection_of_equiv (R := TwoRoots f g) (equivFirst hf hfi ha g)
  obtain ⟨ψ', hψ', hker'⟩ :=
    surjection_of_equiv (R := TwoRoots f g) ((equivSwap f g).trans (equivFirst hg hgi hb f))
  -- Steps 2 to 4
  have hσ := two_readings hψ hker hψ' hker'
    (by rw [finrank_adjoin hf hfi ha]; exact hfi.natDegree_pos) hp hq
  rw [finrank_adjoin hf hfi ha, finrank_adjoin hg hgi hb] at hσ
  -- Step 5
  have h5 : ∀ i, g.natDegree / Nat.gcd f.natDegree g.natDegree ∣ (p i).natDegree := by
    intro i
    obtain ⟨σ, h⟩ := hσ
    have hn : g.natDegree ∣ f.natDegree * (p i).natDegree := ⟨_, (h i).1⟩
    have hgcd : 0 < Nat.gcd f.natDegree g.natDegree := Nat.gcd_pos_of_pos_left _ hfi.natDegree_pos
    have hdiv : g.natDegree / Nat.gcd f.natDegree g.natDegree
        ∣ f.natDegree / Nat.gcd f.natDegree g.natDegree * (p i).natDegree := by
      refine Nat.dvd_of_mul_dvd_mul_left hgcd ?_
      rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact (Nat.coprime_div_gcd_div_gcd hgcd).symm.dvd_of_dvd_mul_left hdiv
  refine ⟨⟨by simpa using Fintype.card_congr hσ.choose, hσ⟩, h5, ?_⟩
  intro hco
  -- a factor of `g` has a degree divisible by `n`, so it is `g`
  have hgm : (g.map (algebraMap K K⟮a⟯)).Monic := hg.map _
  have hdeg : (g.map (algebraMap K K⟮a⟯)).natDegree = g.natDegree := hg.natDegree_map _
  have hne : g.map (algebraMap K K⟮a⟯) ≠ 1 := by
    intro h1
    rw [h1, natDegree_one] at hdeg
    exact hgi.natDegree_pos.ne hdeg
  have hr : Nonempty (Fin r) := by
    by_contra hr
    rw [not_nonempty_iff] at hr
    exact hne (by rw [hp.prod_eq, Finset.univ_eq_empty, Finset.prod_empty])
  obtain ⟨i⟩ := hr
  have hi := h5 i
  rw [hco, Nat.div_one] at hi
  have hd : p i ∣ g.map (algebraMap K K⟮a⟯) := (dvd_pow_self _ (hp.pos i).ne').trans (hp.dvd i)
  have hpi : p i = g.map (algebraMap K K⟮a⟯) :=
    eq_of_monic_of_dvd_of_natDegree_le (hp.monic i) hgm hd
      (hdeg ▸ Nat.le_of_dvd (hp.irreducible i).natDegree_pos hi) |>.symm
  exact hpi ▸ hp.irreducible i

end Arche.Lessons.Next.N3Adjoin.Reciprocity
