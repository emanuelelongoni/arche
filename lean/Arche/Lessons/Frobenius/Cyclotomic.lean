import Arche.Lessons.Frobenius.Element
import Arche.Lessons.Frobenius.Shared
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# How primes split in cyclotomic fields

`L` is a number field that is a cyclotomic extension `{n}` of `ℚ`, that is, `L = ℚ(ζ)` for a
primitive `n`-th root of unity `ζ`. The last theorem specialises to `ζ = exp (2πi/n)` in `ℂ`.
-/

namespace Arche.Lessons.Frobenius.Cyclotomic

open NumberField Ideal Module Polynomial IntermediateField
open scoped Pointwise
open Arche.Lessons.Frobenius

variable {L : Type*} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime] {n : ℕ} [NeZero n]

omit [NumberField L] in
lemma pow_eq_iff {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n) {a b : ℕ} :
    ζ ^ a = ζ ^ b ↔ a ≡ b [MOD n] := by
  rw [(hζ.isOfFinOrder (NeZero.ne n)).pow_inj_mod, ← hζ.eq_orderOf]
  rfl

/-- An element of the group is known when its value at `ζ` is known. -/
lemma ext_zeta [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n)
    {σ τ : Gal(L/ℚ)} (h : σ • ζ = τ • ζ) : σ = τ := by
  have hz : IsPrimitiveRoot (ζ : L) n := hζ.map_of_injective RingOfIntegers.coe_injective
  have : σ.toAlgHom = τ.toAlgHom := by
    apply (IsPrimitiveRoot.powerBasis ℚ hz).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    exact congrArg (algebraMap (𝓞 L) L) h
  exact AlgEquiv.coe_toAlgHom_injective this

/-- Each element of the group is some `σ_b`. -/
lemma exists_pow [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n)
    (σ : Gal(L/ℚ)) : ∃ b : ℕ, b.Coprime n ∧ σ • ζ = ζ ^ b :=
  ⟨_, ZMod.val_coe_unit_coprime _,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L σ hζ.pow_eq_one⟩

/-- For every residue `a` prime to `n` there is `σ_a`. -/
lemma exists_sigma [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n)
    {a : ℕ} (ha : a.Coprime n) : ∃ σ : Gal(L/ℚ), σ • ζ = ζ ^ a := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod n L
  refine ⟨e.symm (ZMod.unitOfCoprime a ha), ?_⟩
  rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L _ hζ.pow_eq_one]
  change ζ ^ (e (e.symm _) : ZMod n).val = _
  rw [MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact (pow_eq_iff hζ).mpr (Nat.mod_modEq a n)

omit [NumberField L] [NeZero n] in
/-- Step 1. For `p ∤ n` the `n`-th roots of unity have different images modulo `Q`. -/
lemma different (hn : ¬ p ∣ n) (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : (p : 𝓞 L) ∈ Q)
    {u v : 𝓞 L} (hu : u ^ n = 1) (hv : v ^ n = 1) (h : u - v ∈ Q) : u = v := by
  let := Ideal.Quotient.field Q
  have hn' : ((n : ℕ) : 𝓞 L ⧸ Q) ≠ 0 := by
    intro h0
    have cop : IsCoprime (n : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn).symm
    obtain ⟨a, b, hab⟩ := cop
    have p0 : ((p : ℕ) : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ
    have := congrArg (Int.cast : ℤ → 𝓞 L ⧸ Q) hab
    push_cast at this
    rw [h0, p0] at this
    simp at this
  refine Shared.roots_stay_different (Ideal.Quotient.mk Q) (P := X ^ n - C 1) ?_
    (by simp [hu]) (by simp [hv]) (Ideal.Quotient.eq.mpr h)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one]
  exact separable_X_pow_sub_C 1 hn' one_ne_zero

/-- Step 1. For `p ∤ n` the prime `p` is unramified, and the Frobenius element is `σ_p`. -/
theorem partA [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n)
    (hn : ¬ p ∣ n) (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Q.inertia Gal(L/ℚ) = ⊥ ∧
    ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q ↔ σ • ζ = ζ ^ p := by
  have := Element.maximal Q hQ
  have root (b : ℕ) : (ζ ^ b) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have unr : Q.inertia Gal(L/ℚ) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    obtain ⟨b, -, hb⟩ := exists_pow hζ σ
    have h : σ • ζ - ζ ∈ Q := hσ ζ
    rw [hb] at h
    have h := different hn Q hQ (root b) hζ.pow_eq_one h
    exact Subgroup.mem_bot.mpr (ext_zeta hζ (by rw [hb, h, one_smul]))
  have fro (σ : Gal(L/ℚ)) (h : IsArithFrobAt ℤ σ Q) : σ • ζ = ζ ^ p := by
    obtain ⟨b, -, hb⟩ := exists_pow hζ σ
    have h := (Element.frob_iff Q hQ σ).mp h ζ
    rw [hb] at h ⊢
    exact different hn Q hQ (root b) (root p) h
  refine ⟨unr, fun σ => ⟨fro σ, fun h => ?_⟩⟩
  obtain ⟨τ, hτ, -⟩ := (Element.partA Q hQ unr).1
  rwa [ext_zeta hζ (h.trans (fro τ hτ).symm)]

/-- Step 1. `σ_p = 1` exactly for `p ≡ 1` modulo `n`. -/
theorem split_iff [IsCyclotomicExtension {n} ℚ L] (hn : ¬ p ∣ n) :
    (∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧ (∀ P ∈ T, P.IsPrime) ∧
      span {(p : 𝓞 L)} = ∏ P ∈ T, P) ↔ p ≡ 1 [MOD n] := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ n :=
    ⟨_, (IsCyclotomicExtension.zeta_spec n ℚ L).toInteger_isPrimitiveRoot⟩
  obtain ⟨Q, _, hQ⟩ := Element.exists_prime L p
  obtain ⟨unr, fro⟩ := partA hζ hn Q hQ
  obtain ⟨σ, hσ, -⟩ := (Element.partA Q hQ unr).1
  rw [Element.partD Q hQ unr hσ]
  have h := (fro σ).mp hσ
  rw [← pow_eq_iff hζ, pow_one, ← h]
  exact ⟨fun e => by rw [e, one_smul], fun e => ext_zeta hζ (by rw [e, one_smul])⟩

/-- Step 2. In the field of the `p ^ k`-th roots of unity the exponent is at least `φ(p ^ k)`,
since `(p) = (1 - ζ) ^ φ(p ^ k)`. -/
theorem prime_power {k : ℕ} (hk : k ≠ 0) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ (p ^ k))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    span {(p : 𝓞 L)} = span {1 - ζ} ^ (p ^ k).totient ∧
      (p ^ k).totient ≤ Q.ramificationIdx ℤ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  -- the product of all `1 - ζ ^ b` is `Φ(1) = p`
  have prod : ∏ z ∈ primitiveRoots (p ^ k) (𝓞 L), (1 - z) = (p : 𝓞 L) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at h
    simpa using h.symm
  -- `1 - ζ ^ b` and `1 - ζ` divide each other
  have unit (z) (hz : z ∈ primitiveRoots (p ^ k) (𝓞 L)) : span {1 - z} = span {1 - ζ} := by
    have hz := (mem_primitiveRoots (NeZero.pos _)).mp hz
    have dv {u v : 𝓞 L} (hu : IsPrimitiveRoot u (p ^ k)) (hv : IsPrimitiveRoot v (p ^ k)) :
        1 - u ∣ 1 - v := by
      obtain ⟨b, -, rfl⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
      exact ⟨∑ i ∈ Finset.range b, u ^ i, (mul_neg_geom_sum u b).symm⟩
    exact le_antisymm (span_singleton_le_span_singleton.mpr (dv hζ hz))
      (span_singleton_le_span_singleton.mpr (dv hz hζ))
  have fac : span {(p : 𝓞 L)} = span {1 - ζ} ^ (p ^ k).totient := by
    rw [← prod, ← prod_span_singleton, Finset.prod_congr rfl unit, Finset.prod_const,
      hζ.card_primitiveRoots]
  refine ⟨fac, ?_⟩
  have mem : 1 - ζ ∈ Q := by
    have : span {1 - ζ} ^ (p ^ k).totient ≤ Q := by
      rw [← fac, span_singleton_le_iff_mem]; exact hQ
    exact (span_singleton_le_iff_mem _).mp (IsPrime.le_of_pow_le this)
  have := Element.liesOver Q hQ
  have hmap : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 L)) = span {(p : 𝓞 L)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  have p0 : span {(p : 𝓞 L)} ≠ ⊥ := by simpa using hp.out.ne_zero
  have max := Element.maximal Q hQ
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity (span {(p : ℤ)}) Q (by rwa [hmap]), hmap]
  refine FiniteMultiplicity.le_multiplicity_of_pow_dvd
    (FiniteMultiplicity.of_not_isUnit (fun u => max.ne_top (isUnit_iff.mp u)) p0) ?_
  rw [fac]
  exact pow_dvd_pow_of_dvd (dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr mem)) _

/-- Step 3. `L` contains `L₂ = ℚ(ζ ^ (p ^ k))`. The inertia group is the group of `L` over `L₂`,
and the decomposition group is the preimage of that of `Q ∩ L₂`. -/
theorem partB [IsCyclotomicExtension {n} ℚ L] {k m : ℕ} (hnm : n = p ^ k * m) (hm : ¬ p ∣ m)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q) :
    Q.ramificationIdx ℤ = (p ^ k).totient ∧ Q.inertiaDeg ℤ = orderOf (p : ZMod m) ∧
    ((span {(p : ℤ)}).primesOver (𝓞 L)).ncard * orderOf (p : ZMod m) = m.totient := by
  have gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have n0 : n ≠ 0 := NeZero.ne n
  have : NeZero m := ⟨by rintro rfl; simp at hnm; exact n0 hnm⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hz : IsPrimitiveRoot (IsCyclotomicExtension.zeta n ℚ L) n :=
    IsCyclotomicExtension.zeta_spec n ℚ L
  set z := IsCyclotomicExtension.zeta n ℚ L
  have h1 : IsPrimitiveRoot (z ^ m) (p ^ k) := hz.pow (NeZero.pos n) (by rw [hnm, mul_comm])
  have h2 : IsPrimitiveRoot (z ^ (p ^ k)) m := hz.pow (NeZero.pos n) hnm
  let L₂ : IntermediateField ℚ L := ℚ⟮z ^ (p ^ k)⟯
  have c2 : IsCyclotomicExtension {m} ℚ L₂ := h2.intermediateField_adjoin_isCyclotomicExtension ℚ
  have g2 : IsGalois ℚ L₂ := IsCyclotomicExtension.isGalois {m} ℚ L₂
  let G := Gal(L/ℚ)
  let r : G →* Gal(L₂/ℚ) := AlgEquiv.restrictNormalHom L₂
  have rsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have cop : (p ^ k).Coprime m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  have deg : finrank ℚ L = (p ^ k).totient * m.totient := by
    rw [IsCyclotomicExtension.Rat.finrank n L, hnm, Nat.totient_mul cop]
  have deg2 : finrank ℚ L₂ = m.totient := IsCyclotomicExtension.Rat.finrank m L₂
  have mpos : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
  have kerCard : Nat.card r.ker = (p ^ k).totient := by
    have h := Subgroup.card_mul_index r.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr rsurj, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, deg, deg2] at h
    exact Nat.eq_of_mul_eq_mul_right mpos h
  -- the second step, applied to `L₁ = ℚ(ζ ^ m)`; the root of unity is already in `L`
  have low : (p ^ k).totient ≤ Q.ramificationIdx ℤ := by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using Nat.one_le_iff_ne_zero.mpr (ramificationIdx_pos ℤ Q).ne'
    · let L₁ : IntermediateField ℚ L := ℚ⟮z ^ m⟯
      have c1 : IsCyclotomicExtension {p ^ k} ℚ L₁ :=
        h1.intermediateField_adjoin_isCyclotomicExtension ℚ
      have h := (IsCyclotomicExtension.zeta_spec (p ^ k) ℚ L₁).toInteger_isPrimitiveRoot
      have hQ1 : (p : 𝓞 L₁) ∈ Q.under (𝓞 L₁) := by
        rw [under_def, Ideal.mem_comap]; simpa using hQ
      exact (prime_power hk h (Q.under (𝓞 L₁)) hQ1).2.trans
        (ramificationIdx_below_le (R := ℤ) (Q.under (𝓞 L₁)) Q)
  -- the inertia group acts trivially on `L₂`
  have hQ2 : (p : 𝓞 L₂) ∈ Q.under (𝓞 L₂) := by
    rw [under_def, Ideal.mem_comap]; simpa using hQ
  have z2 := (IsCyclotomicExtension.zeta_spec m ℚ L₂).toInteger_isPrimitiveRoot
  obtain ⟨unr2, fro2⟩ := partA z2 hm (Q.under (𝓞 L₂)) hQ2
  have act (σ : G) (x : 𝓞 L₂) : algebraMap (𝓞 L₂) (𝓞 L) (r σ • x) = σ • algebraMap _ (𝓞 L) x := by
    apply RingOfIntegers.ext
    exact σ.restrictNormal_commutes L₂ x
  have le : Q.inertia G ≤ r.ker := by
    intro σ hσ
    have : r σ ∈ (Q.under (𝓞 L₂)).inertia Gal(L₂/ℚ) := by
      intro x
      change r σ • x - x ∈ Q.under (𝓞 L₂)
      rw [under_def, Ideal.mem_comap, map_sub, act]
      exact hσ _
    rwa [unr2, Subgroup.mem_bot] at this
  have cardI := Element.card_inertia Q hQ
  have eI : Q.inertia G = r.ker :=
    Subgroup.eq_of_le_of_card_ge le (by rw [kerCard, cardI]; exact low)
  have e : Q.ramificationIdx ℤ = (p ^ k).totient := by rw [← cardI, eI, kerCard]
  -- `D` is the preimage of the decomposition group of `Q ∩ L₂`
  have eD : MulAction.stabilizer G Q =
      (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂))).comap r := by
    have key (σ : G) : (σ • Q).under (𝓞 L₂) = r σ • Q.under (𝓞 L₂) := by
      ext x
      rw [under_def, Ideal.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
        mem_pointwise_smul_iff_inv_smul_mem, under_def, Ideal.mem_comap, ← map_inv, act]
    ext σ
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← key]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    -- the primes above `Q ∩ L₂` are permuted transitively by `Gal(L/L₂) = I ⊆ D`
    have o1 : Q.LiesOver (Q.under (𝓞 L₂)) := ⟨rfl⟩
    have o2 : (σ • Q).LiesOver (Q.under (𝓞 L₂)) := ⟨h.symm⟩
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 L₂)) Q (σ • Q) Gal(L/L₂)
    let τ' : G := τ.restrictScalars ℚ
    have hτ' : τ' ∈ r.ker := by
      rw [IntermediateField.restrictNormalHom_ker]
      exact fun x => τ.commutes x
    rw [← eI] at hτ'
    have h1 : τ' • Q = Q := inertia_le_stabilizer Q hτ'
    rw [← hτ]
    exact h1
  have g : ((span {(p : ℤ)}).primesOver (𝓞 L)).ncard * Q.inertiaDeg ℤ = m.totient := by
    have h := Element.efg Q hQ
    rw [e, deg] at h
    refine Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos (p ^ k))) ?_
    rw [← h]; ring
  -- `f = |D / I|` is the order of the Frobenius element of `L₂`
  have f : Q.inertiaDeg ℤ = orderOf (p : ZMod m) := by
    obtain ⟨φ, hφ, -⟩ := (Element.partA _ hQ2 unr2).1
    have gen := ((Element.partA _ hQ2 unr2).2 φ hφ).2.2
    -- the order of `Fr_p` is the order of `p` modulo `m`
    have pz := (fro2 φ).mp hφ
    have it (j : ℕ) : φ ^ j • (IsCyclotomicExtension.zeta_spec m ℚ L₂).toInteger =
        (IsCyclotomicExtension.zeta_spec m ℚ L₂).toInteger ^ p ^ j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, mul_smul, pz, smul_pow', ih, ← pow_mul, ← pow_succ]
    have ord : orderOf φ = orderOf (p : ZMod m) := by
      rw [orderOf_eq_orderOf_iff]
      intro j
      have h1 : φ ^ j = 1 ↔ p ^ j ≡ 1 [MOD m] := by
        rw [← pow_eq_iff z2, pow_one, ← it]
        exact ⟨fun e => by rw [e, one_smul], fun e => ext_zeta z2 (by rw [e, one_smul])⟩
      rw [h1, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rfl
    -- `|D| = |I| |D₂|`, and `|D| = e f`
    have a1 := Subgroup.card_mul_index (MulAction.stabilizer G Q)
    have a2 := Subgroup.card_mul_index (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂)))
    have a3 : (MulAction.stabilizer G Q).index =
        (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂))).index := by
      rw [eD, Subgroup.index_comap_of_surjective _ rsurj]
    rw [← gen, Nat.card_zpowers, gen, IsGalois.card_aut_eq_finrank, deg2] at a2
    rw [Element.card_decomposition Q hQ, IsGalois.card_aut_eq_finrank, deg, a3, e, ← a2] at a1
    have ipos : 0 < (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂))).index :=
      Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at a2; exact mpos.ne a2)
    have a4 : (p ^ k).totient * (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂))).index *
        Q.inertiaDeg ℤ = (p ^ k).totient *
          (MulAction.stabilizer Gal(L₂/ℚ) (Q.under (𝓞 L₂))).index * orderOf φ := by
      linear_combination a1
    rw [← ord]
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.totient_pos.mpr (NeZero.pos (p ^ k))) ipos) a4
  exact ⟨e, f, f ▸ g⟩

/-- nt.frobenius.cyclotomic.proof. `L = ℚ(ζ)` for a primitive `n`-th root of unity `ζ`. For every
`a` prime to `n` there is exactly one `σ_a`; the parts (a) and (b) for the primes `p`. -/
theorem splitting (L : Type*) [Field L] [NumberField L] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n) (p : ℕ) [Fact p.Prime] :
    (∀ a : ℕ, a.Coprime n → ∃! σ : Gal(L/ℚ), σ • ζ = ζ ^ a) ∧
    -- (a)
    (¬ p ∣ n → (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], (p : 𝓞 L) ∈ Q →
        Q.inertia Gal(L/ℚ) = ⊥ ∧ ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q ↔ σ • ζ = ζ ^ p) ∧
      ((∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧ (∀ P ∈ T, P.IsPrime) ∧
        span {(p : 𝓞 L)} = ∏ P ∈ T, P) ↔ p ≡ 1 [MOD n])) ∧
    -- (b)
    (∀ k m : ℕ, n = p ^ k * m → ¬ p ∣ m → ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], (p : 𝓞 L) ∈ Q →
      Q.ramificationIdx ℤ = (p ^ k).totient ∧ Q.inertiaDeg ℤ = orderOf (p : ZMod m) ∧
      ((span {(p : ℤ)}).primesOver (𝓞 L)).ncard = m.totient / orderOf (p : ZMod m)) := by
  refine ⟨fun a ha => ?_, fun hn => ⟨fun Q _ hQ => partA hζ hn Q hQ, split_iff hn⟩,
    fun k m hnm hm Q _ hQ => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_sigma hζ ha
    exact ⟨σ, hσ, fun τ hτ => ext_zeta hζ (hτ.trans hσ.symm)⟩
  · obtain ⟨e, f, g⟩ := partB hnm hm Q hQ
    have : 0 < orderOf (p : ZMod m) := f ▸ Q.inertiaDeg_pos ℤ
    exact ⟨e, f, by rw [← g, Nat.mul_div_cancel _ this]⟩

/-- The field `ℚ(exp (2πi/n))` in `ℂ` is a case of the theorem. -/
theorem complex (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯ ∧
      NumberField ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯ := by
  have h := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ
  exact ⟨h, IsCyclotomicExtension.numberField {n} ℚ _⟩

end Arche.Lessons.Frobenius.Cyclotomic
