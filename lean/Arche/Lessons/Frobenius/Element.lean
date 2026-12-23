import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic

/-!
# The Frobenius element of a prime

`L` is a finite Galois extension of `ℚ`, `𝓞 L` its ring of integers, `Gal(L/ℚ)` its group.
A prime `p` below the prime ideal `Q` is unramified when the inertia group
`Q.inertia Gal(L/ℚ)`, the group of all `σ` with `σ x - x ∈ Q` for all `x`, is trivial.
Mathlib's predicate `IsArithFrobAt ℤ σ Q` says `σ x - x ^ p ∈ Q` for all `x : 𝓞 L`
(`frob_iff`).
-/

namespace Arche.Lessons.Frobenius.Element

open NumberField Ideal Module
open scoped Pointwise

variable {L : Type*} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime]

lemma act_sub (τ : Gal(L/ℚ)) (x y : 𝓞 L) : τ • (x - y) = τ • x - τ • y :=
  map_sub (MulSemiringAction.toRingHom _ (𝓞 L) τ) x y

omit [NumberField L] in
/-- A prime ideal that contains `p` lies over `(p)`. -/
lemma liesOver (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Q.LiesOver (span {(p : ℤ)}) := by
  refine ⟨?_⟩
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  refine hm.eq_of_le (IsPrime.under ℤ Q).ne_top ?_
  rw [span_singleton_le_iff_mem, under_def, mem_comap]
  simpa using hQ

omit [NumberField L] in
lemma card_base (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  have := liesOver Q hQ
  rw [← over_def Q (span {(p : ℤ)}), Int.card_ideal_quot]

/-- The predicate of Mathlib is the property of the statement. -/
lemma frob_iff (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) (σ : Gal(L/ℚ)) :
    IsArithFrobAt ℤ σ Q ↔ ∀ x : 𝓞 L, σ • x - x ^ p ∈ Q := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [card_base Q hQ]
  rfl

lemma maximal (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) : Q.IsMaximal := by
  refine IsPrime.isMaximal inferInstance ?_
  rintro rfl
  exact hp.out.ne_zero (by simpa using hQ)

/-- There is a prime ideal above `p`. -/
lemma exists_prime (L : Type*) [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime] :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ (p : 𝓞 L) ∈ Q := by
  have : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, h, o⟩ := (inferInstance : Nonempty (primesOver (span {(p : ℤ)}) (𝓞 L)))
  refine ⟨Q, h, ?_⟩
  have := o.over ▸ mem_span_singleton_self (p : ℤ)
  rw [under_def, mem_comap] at this
  simpa using this

/-- The primes above `p` are the `τ Q`. -/
lemma transitive [IsGalois ℚ L] (Q Q' : Ideal (𝓞 L)) [Q.IsPrime] [Q'.IsPrime]
    (hQ : (p : 𝓞 L) ∈ Q) (hQ' : (p : 𝓞 L) ∈ Q') : ∃ τ : Gal(L/ℚ), τ • Q = Q' := by
  have := liesOver Q hQ
  have := liesOver Q' hQ'
  exact exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) Q Q' Gal(L/ℚ)

attribute [local instance] Ideal.Quotient.field in
/-- Step 1. The decomposition group is a copy of the group of the residue field, which the
`p`-th power map generates; pull this generator back. -/
theorem partA [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (hI : Q.inertia Gal(L/ℚ) = ⊥) :
    (∃! σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q) ∧
    ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
      orderOf σ = Q.inertiaDeg ℤ ∧ Nat.card (𝓞 L ⧸ Q) = p ^ orderOf σ ∧
      Subgroup.zpowers σ = MulAction.stabilizer Gal(L/ℚ) Q := by
  have := liesOver Q hQ
  have max := maximal Q hQ
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let P : Ideal ℤ := span {(p : ℤ)}
  have cP : Nat.card (ℤ ⧸ P) = p := Int.card_ideal_quot p
  have : Finite (ℤ ⧸ P) := Nat.finite_of_card_ne_zero (by rw [cP]; exact hp.out.ne_zero)
  have : Fintype (ℤ ⧸ P) := Fintype.ofFinite _
  have qb : Q ≠ ⊥ := by rintro rfl; exact hp.out.ne_zero (by simpa using hQ)
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient qb
  let D := MulAction.stabilizer Gal(L/ℚ) Q
  let r : D →* Gal((𝓞 L ⧸ Q)/(ℤ ⧸ P)) := Quotient.stabilizerHom Q P Gal(L/ℚ)
  have inj : Function.Injective r := by
    rw [← MonoidHom.ker_eq_bot_iff, Quotient.ker_stabilizerHom, eq_bot_iff]
    intro σ hσ
    have h : (σ : Gal(L/ℚ)) ∈ Q.inertia Gal(L/ℚ) := coe_mem_inertia.mpr hσ
    rw [hI, Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (Subtype.ext h)
  have surj : Function.Surjective r := Quotient.stabilizerHom_surjective Gal(L/ℚ) P Q
  let F : Gal((𝓞 L ⧸ Q)/(ℤ ⧸ P)) := FiniteField.frobeniusAlgEquivOfAlgebraic _ _
  -- an element of the decomposition group has the property exactly if it belongs to `F`
  have key (σ : D) : IsArithFrobAt ℤ (σ : Gal(L/ℚ)) Q ↔ r σ = F := by
    rw [frob_iff Q hQ, AlgEquiv.ext_iff, (Ideal.Quotient.mk_surjective (I := Q)).forall]
    refine forall_congr' fun x => ?_
    rw [Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      ← Nat.card_eq_fintype_card, cP]
    change _ ↔ Ideal.Quotient.mk Q (σ • x) = Ideal.Quotient.mk Q x ^ p
    rw [← map_pow, Ideal.Quotient.eq]
    rfl
  have mem (σ : Gal(L/ℚ)) (h : IsArithFrobAt ℤ σ Q) : σ ∈ D := h.mem_stabilizer
  obtain ⟨σ, hσ⟩ := surj F
  refine ⟨⟨σ, (key σ).mpr hσ, fun σ' h => ?_⟩, fun τ h => ?_⟩
  · exact congrArg Subtype.val (inj (((key ⟨σ', mem σ' h⟩).mp h).trans hσ.symm))
  · have e := (key ⟨τ, mem τ h⟩).mp h
    have ord : orderOf τ = finrank (ℤ ⧸ P) (𝓞 L ⧸ Q) := by
      rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ P) (𝓞 L ⧸ Q)]
      change _ = orderOf F
      rw [← e, orderOf_injective r inj, Subgroup.orderOf_mk]
    refine ⟨?_, ?_, ?_⟩
    · rw [ord, inertiaDeg_eq_of_isMaximal P Q]
    · rw [ord, ← cP]
      exact Module.natCard_eq_pow_finrank
    · refine le_antisymm (Subgroup.zpowers_le.mpr (mem τ h)) fun ρ hρ => ?_
      obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
        (ℤ ⧸ P) (𝓞 L ⧸ Q)).2 (r ⟨ρ, hρ⟩)
      have : (⟨τ, mem τ h⟩ : D) ^ (n : ℕ) = ⟨ρ, hρ⟩ := inj (by rw [map_pow, e]; exact hn)
      exact ⟨(n : ℕ), by simpa using congrArg Subtype.val this⟩

/-- Step 2. Conjugation: `τ σ τ⁻¹ x - x ^ p = τ (σ (τ⁻¹ x) - (τ⁻¹ x) ^ p)`. -/
theorem conj (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) {σ : Gal(L/ℚ)}
    (h : IsArithFrobAt ℤ σ Q) (τ : Gal(L/ℚ)) :
    (p : 𝓞 L) ∈ τ • Q ∧ IsArithFrobAt ℤ (τ * σ * τ⁻¹) (τ • Q) := by
  have hQ' : (p : 𝓞 L) ∈ τ • Q := by
    have := smul_mem_pointwise_smul τ (p : 𝓞 L) Q hQ
    rwa [show τ • (p : 𝓞 L) = p from map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ) p] at this
  refine ⟨hQ', (frob_iff _ hQ' _).mpr fun x => ?_⟩
  have e : (τ * σ * τ⁻¹) • x - x ^ p = τ • (σ • (τ⁻¹ • x) - (τ⁻¹ • x) ^ p) := by
    rw [act_sub, smul_pow', smul_inv_smul, mul_smul, mul_smul]
  rw [e]
  exact smul_mem_pointwise_smul τ _ Q ((frob_iff Q hQ σ).mp h _)

/-- The inertia groups of conjugate primes are conjugate, so all are trivial at once. -/
lemma inertia_smul (Q : Ideal (𝓞 L)) (hI : Q.inertia Gal(L/ℚ) = ⊥) (τ : Gal(L/ℚ)) :
    (τ • Q).inertia Gal(L/ℚ) = ⊥ := by
  rw [eq_bot_iff]
  intro ρ hρ
  have : τ⁻¹ * ρ * τ ∈ Q.inertia Gal(L/ℚ) := by
    intro x
    have h := hρ (τ • x)
    change ρ • τ • x - τ • x ∈ τ • Q at h
    rw [mem_pointwise_smul_iff_inv_smul_mem, act_sub, inv_smul_smul] at h
    change (τ⁻¹ * ρ * τ) • x - x ∈ Q
    rwa [mul_smul, mul_smul]
  rw [hI, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot]
  calc ρ = τ * (τ⁻¹ * ρ * τ) * τ⁻¹ := by group
    _ = 1 := by rw [this]; group

/-- The order of the inertia group is the exponent `e` of `Q` ([ring.valuations.galois]). -/
lemma card_inertia [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Nat.card (Q.inertia Gal(L/ℚ)) = Q.ramificationIdx ℤ := by
  have := liesOver Q hQ
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : Finite (ℤ ⧸ span {(p : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [Int.card_ideal_quot]; exact hp.out.ne_zero)
  rw [card_inertia_eq_ramificationIdxIn (span {(p : ℤ)}) Q,
    ramificationIdxIn_eq_ramificationIdx (span {(p : ℤ)}) Q Gal(L/ℚ)]

/-- The decomposition group has `e f` elements. -/
lemma card_decomposition [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Nat.card (MulAction.stabilizer Gal(L/ℚ) Q) = Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
  have := liesOver Q hQ
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : Finite (ℤ ⧸ span {(p : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [Int.card_ideal_quot]; exact hp.out.ne_zero)
  rw [card_stabilizer_eq_card_inertia_mul_finrank (span {(p : ℤ)}) Q, card_inertia Q hQ]

/-- `n = g e f`. -/
lemma efg [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    ((span {(p : ℤ)}).primesOver (𝓞 L)).ncard * (Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
      = finrank ℚ L := by
  have := liesOver Q hQ
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  rw [← ramificationIdxIn_eq_ramificationIdx (span {(p : ℤ)}) Q Gal(L/ℚ),
    ← inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) Q Gal(L/ℚ),
    ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 L) Gal(L/ℚ),
    IsGalois.card_aut_eq_finrank]

section restriction
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K L]

/-- Step 3. If the exponent is `1` in `L`, then it is `1` in the subfield. -/
theorem unramified_below [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (hI : Q.inertia Gal(L/ℚ) = ⊥) : (Q.under (𝓞 K)).inertia Gal(K/ℚ) = ⊥ := by
  have hQ' : (p : 𝓞 K) ∈ Q.under (𝓞 K) := by
    rw [under_def, mem_comap]; simpa using hQ
  have h := card_inertia Q hQ
  rw [hI, Subgroup.card_bot, ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q] at h
  apply Subgroup.eq_bot_of_card_eq
  rw [card_inertia _ hQ']
  exact Nat.eq_one_of_mul_eq_one_right h.symm

/-- Step 3. The Frobenius element restricts to the Frobenius element. -/
theorem restrict (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    {σ : Gal(L/ℚ)} (h : IsArithFrobAt ℤ σ Q) :
    (p : 𝓞 K) ∈ Q.under (𝓞 K) ∧ IsArithFrobAt ℤ (σ.restrictNormal K) (Q.under (𝓞 K)) := by
  have hQ' : (p : 𝓞 K) ∈ Q.under (𝓞 K) := by
    rw [under_def, mem_comap]; simpa using hQ
  refine ⟨hQ', (frob_iff _ hQ' _).mpr fun x => ?_⟩
  rw [under_def, mem_comap]
  convert (frob_iff Q hQ σ).mp h (algebraMap (𝓞 K) (𝓞 L) x) using 1
  rw [map_sub, map_pow]
  congr 1
  apply RingOfIntegers.ext
  exact σ.restrictNormal_commutes K x

end restriction

/-- Step 4. As `e = 1`, the number of primes above `p` is `n / f`. -/
theorem partD [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (hI : Q.inertia Gal(L/ℚ) = ⊥) {σ : Gal(L/ℚ)} (h : IsArithFrobAt ℤ σ Q) :
    (∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧ (∀ P ∈ T, P.IsPrime) ∧
      span {(p : 𝓞 L)} = ∏ P ∈ T, P) ↔ σ = 1 := by
  classical
  have hm : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have p0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using hp.out.ne_zero
  have e (P : Ideal (𝓞 L)) [P.IsPrime] (hP : (p : 𝓞 L) ∈ P) : P.ramificationIdx ℤ = 1 := by
    obtain ⟨τ, rfl⟩ := transitive Q P hQ hP
    rw [← card_inertia _ hP, inertia_smul Q hI, Subgroup.card_bot]
  have count := efg Q hQ
  rw [e Q hQ, one_mul, ← ((partA Q hQ hI).2 σ h).1] at count
  have fin : ((span {(p : ℤ)}).primesOver (𝓞 L)).Finite := IsDedekindDomain.primesOver_finite _ _
  rw [← orderOf_eq_one_iff]
  constructor
  · rintro ⟨T, card, prime, prod⟩
    have sub : (T : Set (Ideal (𝓞 L))) ⊆ (span {(p : ℤ)}).primesOver (𝓞 L) := by
      intro P hP
      have := prime P hP
      refine ⟨this, liesOver P ?_⟩
      have : span {(p : 𝓞 L)} ≤ P := by
        rw [prod]; exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hP)
      exact this (mem_span_singleton_self _)
    have le := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, card] at le
    have pos : 0 < finrank ℚ L := finrank_pos
    have o : 0 < orderOf σ := orderOf_pos σ
    nlinarith
  · intro o
    rw [o, mul_one] at count
    refine ⟨fin.toFinset, by rw [← Set.ncard_eq_toFinset_card _ fin, count],
      fun P hP => ((Set.Finite.mem_toFinset fin).mp hP).1, ?_⟩
    have fac := map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) (p := span {(p : ℤ)}) p0
    rw [map_span, Set.image_singleton, map_natCast] at fac
    rw [fac]
    refine Finset.prod_congr (by ext; simp) fun P hP => ?_
    have hP := (Set.Finite.mem_toFinset fin).mp hP
    have := hP.1
    have pP : (p : 𝓞 L) ∈ P := by
      have := hP.2.over ▸ mem_span_singleton_self (p : ℤ)
      rw [under_def, mem_comap] at this
      simpa using this
    rw [e P pP, pow_one]

/-- nt.frobenius.element.proof. Parts (a) to (d) for a prime ideal `Q` that contains `p` and has a
trivial inertia group. In (c), `K` is any number field, Galois over `ℚ`, with an embedding in `L`. -/
theorem frobeniusElement [IsGalois ℚ L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (hI : Q.inertia Gal(L/ℚ) = ⊥) :
    -- (a) existence, uniqueness, order and the decomposition group
    ((∃! σ : Gal(L/ℚ), ∀ x : 𝓞 L, σ • x - x ^ p ∈ Q) ∧
      ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
        orderOf σ = Q.inertiaDeg ℤ ∧ Nat.card (𝓞 L ⧸ Q) = p ^ orderOf σ ∧
        Subgroup.zpowers σ = MulAction.stabilizer Gal(L/ℚ) Q) ∧
    -- (b) conjugation, all primes above `p`, and the abelian case
    ((∀ σ τ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
        (τ • Q).inertia Gal(L/ℚ) = ⊥ ∧ IsArithFrobAt ℤ (τ * σ * τ⁻¹) (τ • Q)) ∧
      (∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime], (p : 𝓞 L) ∈ Q' → ∃ τ : Gal(L/ℚ), τ • Q = Q') ∧
      (∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q → ∀ ρ : Gal(L/ℚ), IsConj σ ρ ↔
        ∃ Q' : Ideal (𝓞 L), Q'.IsPrime ∧ (p : 𝓞 L) ∈ Q' ∧ IsArithFrobAt ℤ ρ Q') ∧
      ((∀ a b : Gal(L/ℚ), a * b = b * a) → ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
        ∀ (Q' : Ideal (𝓞 L)) [Q'.IsPrime], (p : 𝓞 L) ∈ Q' → IsArithFrobAt ℤ σ Q')) ∧
    -- (c) restriction
    (∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K L],
      (Q.under (𝓞 K)).inertia Gal(K/ℚ) = ⊥ ∧ ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
        IsArithFrobAt ℤ (σ.restrictNormal K) (Q.under (𝓞 K))) ∧
    -- (d) complete splitting
    (∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q →
      ((∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧ (∀ P ∈ T, P.IsPrime) ∧
        span {(p : 𝓞 L)} = ∏ P ∈ T, P) ↔ σ = 1)) := by
  refine ⟨?_, ⟨fun σ τ h => ⟨inertia_smul Q hI τ, (conj Q hQ h τ).2⟩,
    fun Q' _ hQ' => transitive Q Q' hQ hQ', fun σ h ρ => ⟨fun c => ?_, ?_⟩,
    fun ab σ h Q' _ hQ' => ?_⟩, fun K _ _ _ _ => ⟨unramified_below Q hQ hI,
      fun σ h => (restrict Q hQ h).2⟩, fun σ h => partD Q hQ hI h⟩
  · simpa only [frob_iff Q hQ] using partA Q hQ hI
  · obtain ⟨τ, rfl⟩ := isConj_iff.mp c
    exact ⟨τ • Q, inferInstance, conj Q hQ h τ⟩
  · rintro ⟨Q', _, hQ', h'⟩
    obtain ⟨τ, rfl⟩ := transitive Q Q' hQ hQ'
    have := (partA (τ • Q) hQ' (inertia_smul Q hI τ)).1.unique h' (conj Q hQ h τ).2
    exact isConj_iff.mpr ⟨τ, this.symm⟩
  · obtain ⟨τ, rfl⟩ := transitive Q Q' hQ hQ'
    have := (conj Q hQ h τ).2
    rwa [ab τ σ, mul_inv_cancel_right] at this

end Arche.Lessons.Frobenius.Element
